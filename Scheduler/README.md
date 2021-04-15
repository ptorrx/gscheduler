# SKIDS: Scheduling frameworK and locKing Interface Design Specification

AuxLib: a library of generic auxiliary functions, including functions
to manipulate environments and a Monad type class.

ArrivalData: the basic datastructures to model given input information
(including events, tasks, clusters, resources, etc.), and functions to
manipulate them.

DataStruct: the basic datastructures to model the information used by
the scheduler (the _info records associated with jobs, etc.).

DataLib: functions to manipulate scheduler data.

State: system model (including policy parameters), scheduler state and
model frame.

SchedAuxLib: library of auxiliary functions used in scheduler actions.

SchedLib: library of scheduler actions, defined by their functional
specification.

FuncSpec: the main functions in the functional specification of the
scheduler (i.e. the generic scheduling algorithm, which we can also
call the scheduling engine).

FuncSpecAlt: alternative versions of the scheduling engine.

FuncSpecTop: top level functions for the scheduling engine, and
examples of scheduling routines.

Traces: time slices and scheduler traces (arrival sequences and
schedules, independently of Prosa).

Soundness: the specification of scheduler correctness (independent of
Prosa).

ProofSoundAux1: proofs about properties of the schedulign engine,
needed for soundness.

ProofSound: top-level proof of correctness.

ProsaInter: the interface with Prosa.


### Introduction.

   SKIDS is a functional specification of a generic scheduler (also, a
   functional scheduling framework) allowing for multicore
   architectures parametrized with policies. The specification is
   based on the functional definition of a scheduling routine which
   stores and maintains mutable information, relying on a notion of
   state which essentially consists of context-like
   datastructures. Priorities are derived from the stored information,
   depending on the policy parameters.

## Parameters.

   The model is based on definitions of tasks, core clusters, and
   resources, and it has five main parameters:

   1) architecture (defined by two partitioning of the cores: one
   between clusters, the other one between affinities).

   2) scheduler activation model (e.g. either quantum based or event
   based).

   3) scheduling policy (inclusive of optional task policy, and job
   policy defaulting to FIFO).

   4) locking protocol.

   5) load balancing policies.

   Additionally, in connection with the locking protocol, it is
   possible to choose between different scheduling algorithms (the
   default one is in FuncSpec.v, the four alternative ones are in
   FuncSpecAlt.v. Finally, depending on the instantiations, it is
   possible to rely on different templates for the scheduling
   routine. Two templates are included in FuncSpecTop.v.

## Generality.

   The model provides a parametrized scheduling algorithm together
   with a library of scheduling management actions that can be
   sequenced and composed together to implement a specific scheduler,
   consistently with an instantiation of the model parameters.

## Correctness.

   We have formalized a notion of correctness, with respect to which
   the scheduler should be verified. This notion is generic (i.e. it
   should hold for any policy), and it basically boils down to
   ensuring that the engine schedules the top-priority jobs
   (regardless of how the priorities have been determined, and
   therefore of which policies have been used).


### Modelling aspects

## Activation model.

   The specification is neutral with respect to the activation model,
   which may be either event-based or quantum-based. Traces are made
   of temporal slices corresponding to the intervals between scheduler
   activations. Jobs and lock event may arrive at any time during the
   interval, but they are handled only at activation time. Each
   scheduler activation is assumed to be instantaneous.

## Clusters.

   Clusters define a flat partition over the cores. Each cluster is
   statically associated with the set of tasks (i.e. those that can be
   scheduled on its cores). Each cluster can be further partitioned by
   affinities. Clusters and affinities are treated differently by the
   scheduling algorithm. Clusters enforce partitioned scheduling (the
   jobs in a cluster are scheduled independetly of those in other
   clusters), whereas affinities constrain execution in the context of
   global scheduling (this can be convenient, e.g. to constrain a job
   to run on certain cores, while use of global resources makes
   partitioned scheduling impractical).

## Clustered, partitioned and global scheduling.

   The generic algorithm is designed to support clustered scheduling,
   and so global and partitioned scheduling as special cases. In
   general, scheduling is partitioned between the clusters and global
   within each. Notice that there may be two distinct ways to think of
   partitioning, depending on the management of global resources. Here
   global scheduling is implemented by first iterating over jobs
   (starting from the higher priority ones). Partitioned scheduling is
   implemented by first iterating over clusters (jobs being partioned
   between them). In presence of job partitioning and global resources
   a choice needs to be made: either we try to assign the resource to
   the job that has the highest global priority; in that case, what we
   really need is a constrained variant of global scheduling (shallow
   partitioning); we rely on affinities (as opposed to clusters) to
   express this form of paritioning. Alternatively, we can assign
   resources on a different basis, e.g. either by relying on temporal
   order, or on the introduction of a priority on clusters (deep
   partitioning). Both models are supported. Notice that in practice,
   also shallow partitioning might be managed in terms of some form of
   partitioned scheduling, but here we are dealing with a functional
   specification, therefore we do not worry about efficiency.

## Scheduling algorithms.

   We order cores according to the priority of the jobs that are
   running on them, and we use this ordering to ensure lower priority
   jobs are preempted first, in order to avoid excess context
   switching. In presence of locks and of a locking protocol, it is
   possible to either carry out the lock assignment before the core
   assignment in two separate batches, or to do so point-wise for each
   job. Crucially, if we go for the point-wise approach, job need to
   be scheduled according to their base priorities. With the batch
   approach, it is also possible to schedule jobs according to their
   critical section mode priorities (though it is questionable whether
   that can be really useful). Also, with the batch approach one can
   choose whether to let the assignment be persistent (that is, not
   cancelled in case the job is not scheduled) or to make it
   cancellable. FuncSpec.v contains our default approach (poin-wise
   with core ordering), FuncSpecAlt.v the alternative ones.

## Policies.

   The policy parameters include: task policy, job policy, migration
   policies, locking protocol, and activation policy. Job priorities
   are given by the lexicographic (total) order of task policy
   (optional), job policy (FIFO by default), and identifier
   order. Migration policies can be useful for balancing clusters and
   cores. Locking protocols include a policy to schedule lock requests
   (usually either by job priority in the global case or by FIFO in
   the partitioned one, we also consider the possibility of an order
   on clusters), and a job priority policy (usually needed to limit
   priority inversions, e.g. either priority inheritance, usually in
   the global case, priority boosting, usually in the partitioned
   case, or making jobs non-preemptible). The activation policy may be
   quantum-based or event-based.

## Preemption.

   Each job is statically associated with a specification of
   non-preemptible slices, as sub-intervals of its cost interval. Each
   job is anyway preemptible at execution start and resumption points.
   Non-preemptible sections can be additionally introduced 1) by the
   locking protocol 2) by cooperative preemption events.

## Blocking.

   The blocking model is suspend-resume (we do not consider
   spinning). We assume that a blocked job is preemptible regardless
   of non-preemptible sections (i.e. the job is moved the blocked
   queue; in our specification this is not different from preemption,
   except for not updating the enqueing time in Round Robin).

## Lock management.

   The management of resources depends dynamically on a class of
   events (lock events) which represents lock requests and lock
   release notifications.  These events are assumed to supplement the
   job arrival sequence.  Essentially, they give information about
   executing jobs entering and leaving critical sections.  We assume
   that a lock request is issued by a job whenever it tries to access
   a critical section but has not all the required locks.  The job
   stops executing (and receiving service) as soon as it issues the
   request. The request is handled at activation time.  Depending on
   the locking protocoal, the scheduler tries to grant access either
   to higher-priority jobs (as by our default) or on a FIFO basis
   (usually preferred with partitioned scheduling). In any case, it
   will assign a lock to a job only if it can satisfy all the job
   requests (i.e. it does not assign a lock to a job that will be
   blocked anyway). When the locks are granted, the job resumes
   execution. If the locks are not granted, the job becomes blocked
   (strongly blocked) and it is preempted (as mentioned above).
   Depending on the locking protocol, jobs may execute critical
   sections in special mode: either non-preemptively, or with boosted
   priorities, or using priority inheritance.

## Consistency of lock events.

   Semantically, lock events must be checked for consistency, e.g. a
   resource can be released only after it has been locked. To help
   with that, we associate each job with a static specification of its
   possible critical sections (each specified as a subinterval of the
   cost interval, plus the locks required to access it). The
   scheduling algorithm does not make any use of the static
   information. But proofs might require a consistency assumption.


### Design aspects

## Environments.

   The stores, or environments (or contexts), are defined as
   association lists with identifiers as keys (assuming no duplicate
   entries) and the associated information (which includes immutable
   and mutable one) as values. There are five environments: tasks,
   jobs, cores, clusters and resources. The job environment contains
   all the pending jobs. The core environment says which jobs are
   running. In each cluster, tasks can be activated and deactivated
   (this is used to specify e.g. TDMA). Each resource maintains the
   queue of the requests for the corresponding lock (we actually treat
   resources and locks as the same).

## Error propagation.

   In order to make proofs easier, we need to be able to discard cases
   which are not legal. Doing it by means of axioms could be
   awkward. We use a state-error monad to propagate errors.

## Modularity.

   The specification has the character of a DSL. It is implemented as
   a collection of functions that can be combined together on demand,
   depending on the policies that we want to instantiate.

