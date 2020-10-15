Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Definition time : Type := nat.
Definition instant : Type := time.
Definition duration : Type := time.

Definition Core : Type := nat.
Definition Res_id : Type := nat.
Definition Job_id : Type := nat.
Definition Task_id : Type := nat.

(** TASKS, JOBS, RESOURCES *)

Record Resource : Type := {
  res_id : Res_id ;
  local : option Core ; (* if none, global *)
  }.

Record Locking (r: Resource) : Type := {
  lock_owner : Job_id ;
  owner_core : Core ;
  locking_start : instant ; (* locking start time *)
  max_locking : duration ; (* max cost of the critical section *)
  }.

Record Resource_info : Type := {
  resource : Resource ;
  locking : option (Locking resource) ; 
  blocking : list (Job_id * Core * instant) ; (* incl. blocking start time *) 
  }.

Record Task : Type := {
  task_id : Task_id ;
  period : duration ;         (* minimum inter-arrival time *) 
  task_core : nat ;
  task_deadline : option duration ; 
  task_cost : option duration ;   (* worst case execution time, if given *)
  slice : option duration ;  (* None: non-preemtible task
                                Some: smallest non-preemptible slice *)
  task_priority : nat ; 
  }.

(* Definition lock := task_type. *)

(* job as temporal event and task activation *)
Record Event : Type := EV {
  job_id : Job_id ;
  arrival : instant ;
  task_ref : Task_id ;                         
  }.

(* job as event extended with mutable data *)
Record Job : Type := JD {
  event : Event ;
  job_core : Core ;         (* core the job is assigned to *)
  job_deadline : option nat ; 
  job_cost : option nat ;    
  job_budget : option duration ; (* running time before self-suspension 
                                after release, if assigned *)
  job_priority : option nat ; 
  basic_jitter : duration ;
  }.

(* task activation request as job and associated task *)
Record TAct : Type := TA {                        
  jobA : Job ;
  taskA : Task ;
  }.

(** INTERRUPTS AND ARRIVAL SEQUENCES *)

(* interrupts: QI (quantum intr.) starts the scheduler; 
   Boolean parameter says whether the interrupt is maskable *)
Inductive IntrT : bool -> Type := QI : IntrT false
              | CSI (c: Core) (j: option TAct) : IntrT false
              | JTI: forall m (j: TAct), IntrT m
              | ATI: forall m (i: Job_id) (a: TAct -> list TAct), IntrT m
              | DI: forall m (r: Resource), IntrT m
              | IPI: forall m (c: Core) (ls: list (IntrT false)), IntrT m.   

Record Intr := IT {
                   intr_id : nat ;
                   masked : bool ;
                   intr_type : IntrT masked ;
                   isr_cost : duration ;
                   }.

(* Prosa-style arrival sequence *)
Definition Arrival_seq : Type := time -> list Intr.

(** TASK STATES *)

Variant TaskState := SchedTsk | UnschedTsk.

(** JOB STATES *)
(* Incoming is only for Job, all the others for Job_info *)

Variant Enq := RE | CE.

Variant Arrived := DELAYED | PRESENT | UNMASKED.

Variant Active : Enq -> Type :=
  | READY : Active RE
  | RESUMING : Active RE
  | WAITING : Active RE
  | YIELDING : Active CE
  | SWITCH : Active CE.

Variant Running := NORMAL | NONPREEMPT | INHERITING | BOOSTED.

Variant Blocked : Enq -> Type :=
  | SPINNING : Blocked CE
  | SUSPENDING : Blocked CE
  | PREEMPTED : Blocked RE.                                                

Variant Ended := COMPLETED | ABORTED.

Variant JobState := ARRIVED (x: Arrived)
                  | ACTIVE (y: Enq) (x: Active y)
                  | RUNNING (x: Running)
                  | BLOCKED (y: Enq) (x: Blocked y)
                  | ENDED (x: Ended).

Import ListNotations.

(* active-queue job states (ACTIVE and BLOCKED) *)
Definition REnqueuedL : list JobState := [ACTIVE RE READY;
                                         ACTIVE RE RESUMING; 
                                         ACTIVE RE WAITING;
                                         BLOCKED RE PREEMPTED].

(* currently executing-queue job states (RUNNING, BLOCKED and ENDED) *)
Definition CEnqueuedL : list JobState := [RUNNING NORMAL; RUNNING NONPREEMPT;
                                         RUNNING INHERITING; RUNNING BOOSTED;
                                         BLOCKED CE SPINNING;
                                         ACTIVE CE SWITCH; 
                                         ACTIVE CE YIELDING; 
                                         BLOCKED CE SUSPENDING;
                                         ENDED COMPLETED; ENDED ABORTED].


(* 
Variant Evn := A | I.

Definition SchedAction := [ARRIVED DELAYED; ARRIVED PRESENT; ACTIVE READY; 
                ACTIVE SWITCH; RUNNING _; BLOCKED PREEMPTED].

Definition IntAction := [ARRIVED UNMASKED; ACTIVE YIELDING; BLOCKED SPINNING;
              ENDED COMPLETED].

Definition ExtAction := [ACTIVE WAITING; ACTIVE RESUMING; 
              BLOCKED SUSPENDING; ENDED ABORTED].

(* ---------------------------------------------------------- *)

Definition Jitter := [ACTIVE CE YIELDING; BLOCKED CE SUSPENDING; 
                      ACTIVE CE SWITCH; ENDED COMPLETED; ENDED ABORTED]
*)
(*
signals

Arrived j | Locked r | Unlocked r | Yield j | Abort j 

scheduler actions

Start | Handle s | Add j | Delay j | Schedule (I/N) j | Preempt j | 
Suspend (A/B) j |  Resume j | Cancel j | Reorder (A/C) | Reschedule | 
Migrate j c | End  

*)

(** MODEL *)

Variable CurrentTime : instant.

Record Model : Type := {
  cores : set Core ;
  tasks : set Task ;
  resources : set Resource ;
  }. 

(** JOB INFO *)

(* jobs extended with dynamic and scheduluing info.
   'priority' will be set according to the policy.
    FP: priority = task_priority, present_arrival
    RM: priority = period taskI, present_arrival
    DM: priority = task_deadline taskI, present_arrival
    TDMA: priority = task_state, present_arrival 
    FIFO: priority = none, present_arrival
    RR: priority = none, last_enqueued 
    EDF: priority = none, abs_deadline  
    LLF: priority = none, laxity 
 *)

(*
From mathcomp Require Import ssreflect ssrbool eqtype ssrnat seq fintype bigop.

  Variable ProcessorState: Type.
  
  Definition arrival_sequence := time -> seq Job.
  
  Definition schedule := time -> ProcessorState.

  Definition TimedJobRel := time -> Job -> Job -> Prop.
  Variable job_priority_rel : TimedJobRel.

  Definition ModelRel := arrival_sequence -> schedule -> Prop.
  Variable ScheduleRespectJobPrior : ModelRel. 
*)

Record Job_info : Type := JI {
(** INHERITED INFO *)
  task : Task ;
  job : Job ;
  
  (* inherited from task and job records *)  
  core : nat ;                            
  deadline : instant ; (* relative, either task- or job-related *)
  cost : nat ;         (* either task- or job-related *)
  budget : nat ;       (* either job_budget or slice *)

  (* incoming arrival time, inherited from the arrival sequence *)
  incoming_arrival := arrival (event job) ; 

(** SCHEDULE INFO: computer by the schedule manager *)
  (* scheduling policy: task and job priority, either statically
     inherited or dynamically set by the scheduler *)
  priority_info : nat * nat ; 
  
(** PTM: PERSISTENT TIME INFO: computed by the time manager at 
       each scheduling quantum (main scheduling routine, MSR) *)
  SC_time : instant ; (* the schedulig cycle start time *)

(** DTM: DYNAMIC TIME INFO: computed by the time manager throughout
           a quantum (short scheduling routine, SSR) *)
  SE_time : instant ; (* last time unit for the scheduler time manager *)  

(** TIME FRAME INFO: PTM or DTM, by the time manager *)   
  (* the current frame is a start cycle one iff SC_time >= SE_time *) 
  cycle_start_frame : bool := match (compare SC_time SE_time) with
                        | Lt => false
                        | _ => true end ;

   (* frame current time *)
   CurTime : instant := max SC_time SE_time ;
  
(** ARRIVAL INFO (PTM/DTM), by the arrival manager *)  
  (* should historically agree with job_state *)
  arrived_job_state : option Arrived ;
   
  (* job becomes ARRIVED.
         (PTM) PRESENT and DELAYED: arrival sync. with main scheduling cycle 
         (DTM) UNMASKED: incoming arrival + event jitter *) 
  sync_arrival : instant := match arrived_job_state with
    | None => 0   (* dummy: until the job isn't ARRIVED, no job_info *)
    | Some UNMASKED => min SC_time (incoming_arrival + basic_jitter job)
    | Some _ => SC_time end ;    

  abs_deadline : nat := sync_arrival + deadline ;
  jitter := sync_arrival - incoming_arrival ; (* quantum or event related *)

(** SHAPE INFO (PTM): computed by the shape manager *)
  (* job PRESENT for the scheduler *)
  present_arrival : option instant := match arrived_job_state with
         | None => None
         | Some DELAYED => None
         | Some _ => Some sync_arrival end ;    

  (* 0 if the job hasn't been delayed *)
  shape_delay : duration := match present_arrival with
                   | Some n => n - sync_arrival
                   | None => 0 end;

(** TASK/JOB GENERAL STATE INFO (PTM/DTM), by the job manager *)  
  (* current task and job state, according to scheduler *)  
  task_state : TaskState ;   (* PTM *)
  job_state : JobState ;     (* PTM/DTM *)
  task_state_trace : list task_state ;
  job_state_trace : list job_state ;
  
(** SERVICE INFO (PTM/DTM): computed by the service manager *)
  (* computation of the received service *)
  receiving_service : bool := match job_state with
                              | RUNNING _ => true
                              | _ => false end ;                   
  last_running_start : instant ; (* PTM/DTM *)
  rec_service : duration ;       (* PTM/DTM *)

  (* priority for LLF, computed at MSR (PTM); in general PTM/DTM *)
  due_service := cost - rec_service ;
  latency := abs_deadline - CurTime ;
  laxity := latency - due_service ;
  
(** BUDGET INFO (PTM/DTM): computed by the budget manager *)
  (* last release time, if any (PTM/DTM) *)
  released : option instant := match job_state with
                        | RUNNING _ => Some last_running_start
                        | _ => None end ;                 

  (* computation of the remaining budget (PTM/DTM) *)
  rem_budget : nat := match released with
                      | Some n => n + budget - CurTime 
                      | None => 0 end ;

(** ENQUEUING INFO (PTM/DTM): computed by the queue manager *)
  active_enqueued : bool := match job_state with
                            | ACTIVE RE _ => true
                            | BLOCKED RE _ => true                   
                            | _ => false end ;                   
  last_renqueuing_start : instant ; (* PTM/DTM *)
  
  (* priority for RR, last ready-enqueuing time, if any (PTM/DTM) *)
  last_requeued : option instant := match job_state with
                        | ACTIVE RE _ => Some last_renqueuing_start
                        | BLOCKED RE _ => Some last_renqueuing_start 
                        | _ => None end ;                 
  
(** BLOCKING INFO (PTM/DTM): computed by the lock-manager *)
  blocked : bool := match job_state with
                    | BLOCKED _ _ => true
                    | _ => false end ;                   
  last_blocked_time : instant ; (* PTM/DTM *) 

  blocking_resource : option Resource_info ;

  (* determined by the locking policy: whether suspension is needed or
     waiting suffices, with the last blocking *)
  suspension : option bool ; 

  (* held (reentrant) locks, if known *)  
  held_locks : option (list (Resource * nat)) ;

  (* resources needed for next budget execution, if known *)  
  next_needed_resources : option (list Resource) ;                       
  }.

(*****************************************************************)

Definition eq_dec A : forall n m : A, {n = m} + {n <> m}.
Admitted.

Definition in_set A : A -> set A -> bool := set_mem (eq_dec A).
Definition ins {B} A n : Prop := in_set B n A = true.

Definition h_queues (C: set Core) (T: set Task) : Type := 
  forall n: nat, ins C n -> forall m: Task, ins T m ->
             sig (@Forall Job_info (fun x => task x = m
                  /\ core x = n)).

Definition h_shape (C: set Core) (T: set Task) : Type := 
  forall n: nat, ins C n -> forall m: Task, ins T m ->
             sig (fun x => task x = m
                  /\ core x = n).

Definition h_map {A: Type} (P: set A) (B: Type) : Type :=
  forall n: A, ins P n -> B.

(***************************************************************)

(** SCHEDULER STATE *)

Record SchedCycle : Type := SC {
  active : bool ;  (* true during the scheduling cycle; 
                      false otherwise *)
  cycle_start : option instant ;  (* last cycle start *)
  cycle_cost : option duration ;  (* max cycle duration *)
}.

Record SchedState (M : Model) : Type := SST {
  sched_act : SchedCycle ; (* true during the scheduling cycle; 
                           false otherwise *)
  masked_arrivals : list Intr ; (* arrivals between two cycles *)

  unmasked_arrivals : list Intr ; (* arrivals that need immediate service *)

  shape : h_shape (cores M) (tasks M) ; (* used to enforce minimum 
                                         inter-arrival times *)

  delayed_jobs : list Job_info ; (* delayed to next cycle (by the shaper) *)
  
  present_jobs : list Job_info ; (* active jobs at cycle start *)
    
  ready_queues : h_queues (cores M) (tasks M) ; (* ready etc. *)
  
  currently_executing : h_map (cores M) Job ; (* currently running etc. *) 
  
  held_resources : h_map (resources M) Job ;  (* locked resources *)
 }. 

(***************************************************************)

Lemma h_queues_nil (C: set nat) (T: set Task) : h_queues C T.
  unfold h_queues.
  intros.
  eexists nil.
  eauto.
Defined.

(*
Variant JobState := ARRIVED | DELAYED | PRESENT
                    | READY | RUNNING 
                    | PREEMPTING | SPINNING | SUSPENDING 
                    | BLOCKED | RESUMING | NEEDY 
                    | ENDED | ABORTED.
*)
(*
Import ListNotations.

(* not yet on the r-queues:
   ARRIVED: just arrived ;
   DELAYED: arrived, but delayed by the shaper ;
   PRESENT: arrived for the scheduler (scheduling cycle start) 
*) 
Definition PreEnqueuingStates := [ARRIVED; DELAYED; PRESENT].

(* on the r-queues:
   BLOCKED: it has been blocked while running 
   NEEDY: it has not been blocked, but some resources it needs to run
          are locked 
   RESUMED: it has been unblocked, but still waits for the scheduler 
            to wake up
   READY: ready to execute if scheduled
*)
Definition EnqueuingStates := [BLOCKED; NEEDY; RESUMING; READY].

(* active on the currently executing list: 
   SPINNING: busy-waiting (spinning) for a resource 
   RUNNING: receiving service
   SUSPENDING: waiting for the scheduler to preempt it 
               as it is blocked
   PREEMPTING: waiting for the scheduler to preempt it 
               without being blocked
*)
Definition ActiveStates := [SPINNING; RUNNING; SUSPENDING; PREEMPTING].

(* no more active, on the executing list *)
(* ENDED: need no more service, waiting for the scheduler to delete it
   ABORTED: will receive no more service, 
            waiting for the scheduler to delete it 
*)
Definition PostActiveStates := [ENDED; ABORTED].
*)

(*  
  block_queues : h_queues (cores M) (tasks M) ; 
  unblock_queues : h_queues (cores M) (tasks M) ;
*) (* just unblocked, 
     before rescheduling, which may take place by merging either with 
     internal_queue or ready_queue *)
(*
  ready_job : option time := match blocked with
                             | Some _ => None
                             | None => match release with
                                       | Some _ => None
                                       | None =>
                                         match (r_queuing, unblocking) with
                                         | (Some m, Some n) => Some (max m n)
                                         | (Some m, None) => Some m
                                         | (None, _) => None
                                         end end end ;
  
  (* last spinning start time, if waiting *)
  waiting : option (instant * Resource) := match suspension with
                              | None => None
                              | Some true => None
                              | Some false => blocked
                              end ;
  
  (* last waking time, if running (first waking is release) *)
  waking : option instant := match released with
                             | None => None
                             | Some _ => match blocked with
                                       | None => None  
                                       | Some true => None
                                       | Some false => unblocking
                                       end end ;


  waking : option instant := match blocked with
                             | Some _ => None
                             | None => match suspension with
                                       | None => None  
                                       | Some true => None
                                       | Some false => unblocking
                                       end end ;
  }.
*)

(*
Inductive Intr := QI (t: duration)
                | CSI (t: duration) (c: Core) (j: option Job)
                | JTI (m: bool) (t: duration) (j: Job)
                | ATI (m: bool) (t: duration) (i: Job_id)
                      (a: Job -> list Job)
                | DI (m: bool) (t: duration) (r: Resource)
                | IPI (m: bool) (t: duration) (c: Core) (i: option Job).   
*)  
(*
Definition job_array {A: Type} (P: set A) : Type :=
  h_array P (option Job_info).
*)

(*
Lemma job_queue_nil {A: Type} (P: set A) : job_array P.
  unfold job_array.
  unfold h_array.
  intros.
  exact None.
Defined.
*)

(*  arrival_queue := {| event := j; release := None ;
                      service := cost (task j) ;
                      job_priority := None ;
                      core := core_orig j |} :: arrival_queue M s ;
*)

(*********************************************************************)

Variable M : Model.

(* job is in the h_queues *)
Definition inQ (ls: h_queues (cores M) (tasks M)) (j: job_data) : bool.
Admitted.

(* updates ready_queues, adding a job, checking block and unblock queues *)  
Definition add_ready_job (j: job_data)
           (rq bq uq: h_queues (cores M) (tasks M))
           : h_queues (cores M) (tasks M).
Admitted.

(* updates block queue, in presence of a blocking event *)
Definition block_event_update (j: job) (l: lock) 
           (bq: h_queues (cores M) (tasks M)) :
                    h_queues (cores M) (tasks M).
Admitted.

(* updates block queue and unblock queue, in presence of a unblocking
   event *)
Definition unblock_event_update (l: lock) 
           (bq: h_queues (cores M) (tasks M)) (uq: h_queues (cores M) (tasks M)) : 
  h_queues (cores M) (tasks M) *
  h_queues (cores M) (tasks M).
Admitted.

(* updates ready_queues, canceling a job *)  
Definition cancel_ready_job (j: job_data)
           (rq: h_queues (cores M) (tasks M))
           : h_queues (cores M) (tasks M).
Admitted.

(* updates block_queues, canceling a job *)  
Definition cancel_blocked_job (j: job_data)
           (bq: h_queues (cores M) (locks M))
           : h_queues (cores M) (tasks M).
Admitted.

(* updates unblock_queues, canceling a job *)  
Definition cancel_unblocked_job (j: job_data)
           (rq: h_queues (cores M) (tasks M))
           : h_queues (cores M) (tasks M).
Admitted.

(*****************************************************)

(* filter scheduling_queue by the start_queue, put the leftover back in
  arrival_queue *)
Definition filter_arrival_queue (aq: list job) 
           (sa: job_array (tasks M)) : (list job * list job_data).
Admitted.

Definition start_sched :
  SchedState M -> time -> time -> SchedState M := fun s t d => match s with     
  | SST _ sa aq iq sh rj rq bq uq => match sa.(active) with
     | true => s
     | false => let (aq', iq') := filter_arrival_queue aq sh in 
                let sa' := SAC true (Some t) (Some d) in
                SST M sa' aq' iq' sh rj rq bq uq
     end
  end.                                     

Definition update_arrival_queue :
  SchedState M -> job -> SchedState M := fun s j => match s with
  | SST _ sa aq iq sh rj rq bq uq => let aq' := j :: aq in
     SST M sa aq' iq sh rj rq bq uq end.

Definition update_block_event :
  SchedState M -> job -> lock -> SchedState M := fun s j l => match s with
  | SST _ sa aq iq sh rj rq bq uq => let bq' := block_event_update j l bq in
     SST M sa aq iq sh rj rq bq' uq end.
   
Definition update_unblock_event :
  SchedState M -> lock -> SchedState M := fun s l => match s with
  | SST _ sa aq iq sh rj rq bq uq =>
     let (bq', uq') := unblock_event_update l bq uq in
     SST M sa aq iq sh rj rq bq' uq' end.
   

(******************************************************)

Variable SPolicy : Type.

(* assigns priorities and preemption times to the internal queue,
   based on a scheduling policy and a preemption one *) 
Definition assign_priorities (S: SPolicy) (iq: list job_data) :
  list job_data.
Admitted.

(* updates the running jobs, removing them from the ready queues,
   depending on a policy *)
Definition schedule_jobs (S: SPolicy) (iq: list job_data)
           (aj: job_array (cores M))
           (rq: h_queues (cores M) (tasks M)) :
  job_array (cores M) * h_queues (cores M) (tasks M).
Admitted.

(**************************************************************)

(* TODO (the actual DSL): MORE TO ADD ...

    SYNTAX: scheduling steps, corresponding to atomic instructions
    carried out by the scheduler, external instructions (interrupts)
    processed by the scheduler, and recursive programming constructs
    (for sequencing and parallelizing). In general, each instruction
    comes with a timer value and an arriving job (which may an actual
    job or an interrupt).  *)
Inductive Exp : Type :=
                      (* external instructions *)
                      | StartSCycle (j: job) (t: time)
                      | NewJobI (j: job) (t: time)
                      | BlockI (j: job) (l: lock) (t: time)              
                      | UnblockI (l: lock) (t: time)              
                      | EndI (j: job) (t: time)              
                      | CancelI (j: job) (t: time)              
                      (* internal instructions *)
                      | Preempt (j: job_data)  
                      | Sched (c: nat) (j: job_data) (t: time)
                      (* language constructs *)        
                      | Seq (i1 i2: Exp)
                      | Multi (f: h_array (cores M) Exp).

Definition ExpS := list Exp.

Variable SchedStart : task_type -> Prop.

Variable BlockIV : job -> lock -> task_type.

Variable UnblockIV : lock -> task_type.

Variable CancelIV EndIV : task_type.
(* Parameter TimerAx : ins (intrps M) Timer. *)

(* SMALL STEP SEMANTICS *)
Inductive SchedStep :
  forall (s1 s2: SchedState M) (es1 es2: ExpS), Prop :=
| NewSCycle_rule : forall s1 s2 es j t, 
    s2 = start_sched s1 t (cost (task j)) -> 
    SchedStep s1 s2 (StartSCycle j t :: es) es
| NewJobI_rule : forall s1 s2 es j t,
    s2 = update_arrival_queue s1 j ->
    SchedStep s1 s2 (NewJobI j t :: es) es 
| BlockI_rule : forall s1 s2 es j l t,
    s2 = update_block_event s1 j l ->
    SchedStep s1 s2 (BlockI j l t :: es) es 
| UnblockI_rule : forall s1 s2 es l t,
    s2 = update_unblock_event s1 l ->
    SchedStep s1 s2 (UnblockI l t :: es) es. 


(* TODO: all the other cases *)

(* Reflexive-transitive closure *)
Inductive SchedTrans :  
  forall (s1 s2: SchedState M) (es1 es2: ExpS), Prop :=
| ST_refl : forall s es, SchedTrans s s es es 
| ST_trans : forall s0 s1 s2 es0 es1 es2,
                       SchedStep s0 s1 es0 es1 ->
                       SchedTrans s1 s2 es1 es2 ->
                       SchedTrans s0 s2 es0 es2.

(* Labelled transition system: notion of step, e0 is the policy *)
Variant OuterStep (e0: Exp) : forall
    (s1 s2: SchedState M) (t: time) (e: option job), Prop :=
    | NoEvent : forall s1 s2 t es1 es2,
        SchedTrans s1 s2 es1 es2 -> 
        OuterStep e0 s1 s2 t None
    | NewSCycle : forall s1 s2 t j es1 es2,
        SchedStart (task j) ->
        SchedTrans s1 s2 (StartSCycle j t :: e0 :: es1) es2 ->           
        OuterStep e0 s1 s2 t (Some j)        
    | NewJob : forall s1 s2 t j es,
        ins (tasks M) (task j) ->
        SchedTrans s1 s2 (NewJobI j t :: es) es -> 
        OuterStep e0 s1 s2 t (Some j) 
    | Block : forall s1 s2 t j j' l es,
        task j = BlockIV j' l ->
        SchedTrans s1 s2 (BlockI j' l t :: es) es -> 
        OuterStep e0 s1 s2 t (Some j) 
    | Unblock : forall s1 s2 t j l es,
        task j = UnblockIV l ->
        SchedTrans s1 s2 (UnblockI l t :: es) es -> 
        OuterStep e0 s1 s2 t (Some j)
    | EndJob : forall s1 s2 t j es,
        task j = EndIV ->
        SchedTrans s1 s2 (EndI j t :: es) es -> 
        OuterStep e0 s1 s2 t (Some j)
    | CancelJob : forall s1 s2 t j es,
        task j = CancelIV ->
        SchedTrans s1 s2 (CancelI j t :: es) es -> 
        OuterStep e0 s1 s2 t (Some j).

(* initial scheduler state *)
Definition InitSchedState := {|
  sched_act := SAC false None None ;

  arrival_queue := nil ;
  internal_queue := nil ; 
  
  shape_array := job_queue_nil (tasks M) ;
  running_jobs := job_queue_nil (cores M) ;

  ready_queues := h_queues_nil (cores M) (tasks M) ;
  block_queues := h_queues_nil (cores M) (tasks M) ;  
  unblock_queues := h_queues_nil (cores M) (tasks M) ;  
 |}. 

(* the scheduler state at time t, starting from the initial state, given 
   the Prosa-style arrival sequence (monocore, here) *)
Inductive OuterRun (e: Exp) (aa: arrival_seq) :
  time -> SchedState M -> Prop :=
| ZeroStep : OuterRun e aa 0 InitSchedState
| NextStep : forall n s1 s2, OuterRun e aa n s1 ->
                       let j := aa n in       
                       OuterStep e s1 s2 n j ->
                       OuterRun e aa (S n) s2.


(*
Inductive SchedOuterStep : forall
    (s1 s2: SchedState M) (es: ExpS) (t: time) (e: option job), Prop :=
    | NoEvent : forall s1 s2 t es,
        SchedInnerStep s1 s2 es -> 
        SchedOuterStep s1 s2 es t None
    | NewJob : forall s1 s2 t j es,
        ins (tasks M) (task j) ->
        SchedInnerStep s1 s2 (NewJobI j t :: es) -> 
        SchedOuterStep s1 s2 es t (Some j) 
    | TimerInt : forall s1 s2 t j es,
        ins (intrps M) (task j) ->
        SchedInnerStep s1 s2 (StartSCycle t :: es) ->           
        SchedOuterStep s1 s2 es t (Some j)        
    | Block : forall s1 s2 t j es,
        ins (intrps M) (task j) ->
        SchedInnerStep s1 s2 (BlockI j t :: es) -> 
        SchedOuterStep s1 s2 es t (Some j) 
    | Unblock : forall s1 s2 t j es,
        ins (intrps M) (task j) ->
        SchedInnerStep s1 s2 (UnblockI j t :: es) -> 
        SchedOuterStep s1 s2 es t (Some j)
    | ECancel : forall s1 s2 t j es,
        ins (intrps M) (task j) ->
        SchedInnerStep s1 s2 (CancelI j t :: es) -> 
        SchedOuterStep s1 s2 es t (Some j).
*)

(*        let s3 := update_arrival_queue s1 j in  
        SchedOuterStep s1 s3 es t (Some j).*)
(*        let s3 := start_sched s1 in 
        SchedInnerStep s3 s2 ->           
        SchedOuterStep s1 s2 t (Some j) *)

(*
Definition SchedInnerStep (s1 s2: SchedState M) : Prop.
Admitted.

Inductive SchedOuterStep : forall
    (s1 s2: SchedState M) (t: time) (e: option job), Prop :=
    | NoEvent : forall s1 s2 t,
        SchedInnerStep s1 s2 -> 
        SchedOuterStep s1 s2 t None
    | NewJob : forall s1 s2 t j,
        ins (tasks M) (task j) ->
        SchedInnerStep s1 s2 -> 
        let s3 := update_arrival_queue s1 j in 
        SchedOuterStep s1 s3 t (Some j)
    | TimerInt : forall s1 s2 t j,
        ins (intrps M) (task j) ->
        let s3 := start_sched s1 in 
        SchedInnerStep s3 s2 ->           
        SchedOuterStep s1 s2 t (Some j)
    | Block : forall s1 s2 t j,
        ins (intrps M) (task j) ->
        SchedOuterStep s1 s2 t (Some j)
    | Unblock : forall s1 s2 t j,
        ins (intrps M) (task j) ->
        SchedOuterStep s1 s2 t (Some j)
    | ECancel : forall s1 s2 t j,
        ins (intrps M) (task j) ->
        SchedOuterStep s1 s2 t (Some j).
*)                       


(**********************************************************************)
