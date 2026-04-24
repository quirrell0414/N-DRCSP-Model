/*********************************************
 * OPL 22.1.0.0 Model
 * Author: 20617
 * Creation Date: 2025年11月21日 at 下午2:06:35
 *********************************************/
/*****************************************************************************
 * OPL Model for Networked Cloud Manufacturing
 *****************************************************************************/

// ===========================================================================
// 1. Data Definition
// ===========================================================================
int NbJobs = ...;
int NbNodes = ...;

range Jobs = 1..NbJobs;
range Nodes = 1..NbNodes;

tuple Operation {
  int id;       
  int jobId;    
  int opIdx;    
  float vol;    
  float rate;   
  float minRel; 
}
{Operation} Ops = ...;

tuple Machine { int id; int nodeId; }
tuple Worker { int id; int nodeId; }
{Machine} Machines = ...;
{Worker} Workers = ...;

tuple Link {
  int src;
  int dst;
  float tau;       
  float delta;     
  float bandwidth; 
  float risk;      
}
{Link} Links = ...;

tuple Processing {
  int opId;
  int nodeId;
  int machId;
  int workId;
  float time;
  float quality;
}
{Processing} ProcessData = ...;

float DueDate[Jobs] = ...;
float Weight[Jobs] = ...;
float Alpha = ...;
float BigM = 10000;
//float Epsilon = ...; // The allowable upper limit of f2

// ===========================================================================
// 2. Pre-processing Sets
// ===========================================================================

// Legitimate allocation set: 
// A combination is deemed a legitimate allocation if and only if it exists within the scope of ProcessData.
tuple ValidAssignment { int opId; int machId; int workId; int nodeId; }
{ValidAssignment} ValidAssigns = { <p.opId, p.machId, p.workId, p.nodeId> | p in ProcessData };

// Auxiliary Calculation: Maximum Process Index for Each Workpiece
int MaxOpIdx[j in Jobs] = max(o in Ops : o.jobId == j) o.opIdx;

// Flow of work process
tuple FlowPair { Operation curr; Operation next; }
{FlowPair} OpPairs = { <o, next> | o in Ops, next in Ops : 
                       o.jobId == next.jobId && next.opIdx == o.opIdx + 1 };

// The final process
tuple JobLastOp { int jobId; Operation op; }
{JobLastOp} LastOps = { <j, o> | j in Jobs, o in Ops : 
                        o.jobId == j && 
                        o.opIdx == MaxOpIdx[j] };

// ===========================================================================
// 3. Decision Variables
// ===========================================================================
dvar boolean U[Ops][Nodes];
dvar boolean X[Ops][Machines][Workers];
dvar boolean F[Ops][Nodes][Nodes]; 

// Sequential variables (for C9/C10 mutual exclusion)
dvar boolean Y[Ops][Ops]; // Machine Order
dvar boolean Z[Ops][Ops]; // Worker Order

dvar float+ s[Ops]; 
dvar float+ c[Ops];  
dvar float+ k[Ops]; 
dvar float+ T[Jobs]; 

// ===========================================================================
// 4. Objective
// ===========================================================================
// f1: total weighted tardiness
dexpr float TotalLateness = sum(j in Jobs) Weight[j] * T[j];

// f2: network load risk
dexpr float TotalRisk = sum(p in OpPairs, l in Links) 
                        (F[p.curr][l.src][l.dst] * l.risk);

dexpr float TotalLoad = sum(l in Links) (
    (sum(p in OpPairs) (F[p.curr][l.src][l.dst] * p.next.vol)) / l.bandwidth
);

dexpr float Resilience = (Alpha * TotalRisk + (1-Alpha) * TotalLoad);

//minimize TotalLateness + (Alpha * TotalRisk + (1-Alpha) * TotalLoad);	
//minimize TotalLateness;
//minimize TotalLateness + 0 * Resilience;
//minimize Resilience + 0 * TotalLateness;
minimize staticLex(Resilience,TotalLateness);
//minimize staticLex(TotalLateness,Resilience);

// ===========================================================================
// 5. Constraints
// ===========================================================================
subject to {
  // =========================================================================
  // Epsilon Constraint: The resilience target must be superior (i.e., smaller than) Epsilon.
//  // =========================================================================
//  ctEpsilon:
//      Resilience <= Epsilon;

  // =========================================================================
  // (C0) Legitimacy Constraint 
  // Prohibiting the assignment of processes to resource combinations that have not been defined with processing data
  // =========================================================================
  forall(o in Ops, m in Machines, w in Workers) {
     if (<o.id, m.id, w.id, m.nodeId> not in ValidAssigns) {
        X[o][m][w] == 0;
     } 
  }

  // (C1) Unique Node Assignment
  forall(o in Ops) {
    sum(n in Nodes) U[o][n] == 1;
  }
  
  // (C2) Resource Allocation Uniqueness
  forall(o in Ops) {
    sum(m in Machines, w in Workers : m.nodeId == w.nodeId) 
      X[o][m][w] == 1;
  }

  // (C3) Interaction between Nodes and Resources
  forall(o in Ops, n in Nodes) {
    sum(m in Machines, w in Workers : m.nodeId == n && w.nodeId == n) 
      X[o][m][w] == U[o][n];
  }

  // (C5, C6, C7) Core flow constraint
  forall(p in OpPairs) {
    forall(src in Nodes, dst in Nodes) {
       F[p.curr][src][dst] >= U[p.curr][src] + U[p.next][dst] - 1;
       F[p.curr][src][dst] <= U[p.curr][src];
       F[p.curr][src][dst] <= U[p.next][dst];
    }
    k[p.next] == sum(l in Links : l.src != l.dst) 
        (F[p.curr][l.src][l.dst] * (p.next.vol / p.next.rate + l.delta));
    s[p.next] >= c[p.curr] + sum(l in Links) (F[p.curr][l.src][l.dst] * l.tau) + k[p.next];
  }

  // Boundary Conditions
  forall(o in Ops : o.opIdx == 1) {
     k[o] == 0;
     s[o] >= 0; 
  }
  forall(last in LastOps) {
     forall(n1 in Nodes, n2 in Nodes) F[last.op][n1][n2] == 0;
  }

  // (C8) Definition of Completion Time
  forall(o in Ops) {
    c[o] == s[o] + sum(pr in ProcessData : pr.opId == o.id) 
          (X[o][<pr.machId, pr.nodeId>][<pr.workId, pr.nodeId>] * pr.time);
  }

  // =========================================================================
  // (C9) Machine Conflict
  // =========================================================================
  forall(o1 in Ops, o2 in Ops : o1.id < o2.id) {
     forall(n in Nodes) {
       forall(m in Machines : m.nodeId == n) {
         forall(w1 in Workers : w1.nodeId == n, w2 in Workers : w2.nodeId == n) {
           s[o2] >= c[o1] - BigM * (1 - Y[o1][o2]) - BigM * (2 - X[o1][m][w1] - X[o2][m][w2]);
           s[o1] >= c[o2] - BigM * Y[o1][o2] - BigM * (2 - X[o1][m][w1] - X[o2][m][w2]);
         }
       }
     }
  }

  // =========================================================================
  // (C10) Worker Conflict
  // =========================================================================
  forall(o1 in Ops, o2 in Ops : o1.id < o2.id) {
     forall(n in Nodes) {
       forall(w in Workers : w.nodeId == n) {
         forall(m1 in Machines : m1.nodeId == n, m2 in Machines : m2.nodeId == n) {
           s[o2] >= c[o1] - BigM * (1 - Z[o1][o2]) - BigM * (2 - X[o1][m1][w] - X[o2][m2][w]);
           s[o1] >= c[o2] - BigM * Z[o1][o2] - BigM * (2 - X[o1][m1][w] - X[o2][m2][w]);
         }
       }
     }
  }

  // (C11) Definition of Late Submission
  forall(last in LastOps) {
    T[last.jobId] >= c[last.op] - DueDate[last.jobId];
  }
}