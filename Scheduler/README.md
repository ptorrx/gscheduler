# SKIDS: Scheduling with multicore clustering and locKing Interface:
  Design Specification

AuxLib: generic library functions

DataStruct: the basic datastructures used by the scheduler

FuncSpec: the functional specification of the scheduler

Traces: the scheduler traces

Soundness: the speicification of scheduler correctness

ProsaInter: the interface with Prosa


### General idea.

   SKIDS is a functional specification of a generic multicore
   scheduler that can be parametrized with different policies. It is
   based on the declarative idea of a routine that stores and maintain
   mutable information in datastructures. The abstract model is
   neutral with respect to the activation model, which may be either
   event-based or quantum-based. Priorities are derived from the
   stored information, depending on the policy parameters.


### Modelling aspects

## Activation model.

   Traces are made of temporal slices corresponding to the intervals
   between scheduler activations. Jobs and lock event may arrive at
   any time during the interval, but they are handled only at
   activation time. Each scheduler activation is assumed to be
   instantaneous.

## Clusters.

   We allow for multicore architectures. Clusters define a flat
   partition over the cores. Each cluster is statically associated
   with the set of tasks that can be scheduled on its cores. Each
   cluster can be further partitioned (what we regards as a form of
   affinities).

## Scheduling algorithm.

   The generic algorithm is designed to support global, partitioned
   and clustered scheduling architectures. In general, scheduling is
   partitioned between the clusters and global within each. However,
   there are two distinct ways to define partitioned scheduling,
   depending on the management of global resources. Global scheduling
   is usually implemented by iterating first on jobs, starting from
   the higher priority ones. On the other hand, partitioned scheduling
   is usually implemented by iterating first on cores, or
   equivalently, by first partitioning jobs between
   cores. Nonetheless, in the presence of global resources a choice
   needs to be made: either we try to assign the resource to the job
   that has the highest global priority; in that case, partitioned
   scheduling can be declaratively implemented as a constrained
   variant of global scheduling (shallow partitioning); we rely on
   affinities to generalize this form of scheduling. Alternatively, a
   priority on clusters can be introduced (deep partitioning). Both
   models are supported. Notice that in practice, also shallow
   partitioned scheduling might be implemented quite differently from
   global scheduling, but here we are dealing with a functional
   specification, therefore we do not worry about efficiency.

## Policies.

   The policy parameters include: task policy, job policy, cluster
   policy, architecture policy, migration policy. Job priorities are
   given by the lexicographic (total) order of task policy (optional),
   job policy (FIFO by default), and identifier order. The difference
   between deep partioned scheduling and global scheduling is not
   determined by policies but by clustering. A cluster policy is
   needed in deep partitioned scheduling with global
   resources. Migration policies can be useful for balancing clusters.
   Locking protocols to avoid priority inversions are not supported
   yet.

## Preemption.

   Each job is statically associated with a specification of its
   non-preemptible sections, as sub-intervals of its cost
   interval. Each job is preemptible at execution start and
   (obviously) at resumption points. Our blocking model is the
   suspend-resume one (we do not consider spinning). We assume that a
   blocked job is preemptible regardless of non-preemptible sections
   (we might say that this is not proper preemption, rather moving the
   job to the blocked queue; but in our specification there is no
   difference, except for not updating the enqueing time in the case
   of Round Robin).

## Locking protocols.

   The management of resources depends dynamically on a class of
   events (lock events) which represents lock requests and lock
   release notifications. These events are assumed to supplement the
   job arrival sequence. Essentially, they give information about
   executing jobs entering and leaving critical sections. We assume
   that a lock request is issued by a job whenever it tries to access
   a critical section but has not all the required locks. The job
   stops executing (and receiving service) as soon as it issues the
   request. The request is handled at activation time. The scheduler
   tries to grant access to higher-priority jobs, but will assign a
   lock to a job only if it can satisfy all the job requests (i.e. it
   will not assign a lock to a job that will be blocked anyway). When
   the locks are granted, the job resumes execution. If the locks are
   not granted, the job becomes blocked and it is preempted (as
   mentioned above).

## Consistency of lock events.

   Of course, there is the problem of ensuring that lock events are
   consistent, e.g. that a resource can be released only after it has
   been locked. For this reason, we associate each job with a static
   specification of its possible critical sections (again, each
   specified as a subinterval of the cost interval, plus the locks
   required to access it). Crucially, the scheduling algorithm does
   not make any use of the static information. But proofs might
   require a consistency assumption.


### Design aspects

## Environments.

   The stores, or environments, are defined as association lists with
   identifiers as keys (assuming no duplicate entries) and the
   associated information (which includes immutable and mutable one)
   as values. There are five environments: tasks, jobs, cores,
   clusters and resources. The job environment contains all the
   pending jobs. The core environment says which jobs are running. In
   each cluster, tasks can be activated and deactivated (useful for
   TDMA). Each resource maintains the queue of the requests for the
   corresponding lock (we actually treat resources and locks as the
   same).

## Error propagation.

   In order to make proofs easier, we need to be able to discard cases
   which are not legal. Doing it by means of axioms could be
   awkward. We use a state-error monad to propagate errors.

## Modularity.

   The specification has the character of a DSL. It is implemented as
   a collection of functions that can be combined together on demand,
   depending on the policies that we want to instantiate.

