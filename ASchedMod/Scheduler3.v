Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Definition time : Type := nat.
Definition instant : Type := time.
Definition duration : Type := time.

Record task_type : Type := {
  task_id : nat ;
  task_priority : nat ; 
  period : duration ;
  rel_deadline : duration ;
  cost : duration ;   (* worst case execution time *)
  slice : option duration ;  (* None: non-preemtible task
                                Some: smallest non-preemptible slice *)
  }.

Definition lock := task_type.

Record job : Type := {
  id : nat ;
  task : task_type ;
  arrival : instant ;
  core_orig : nat ;  (* core the job arrives on *)
  }.

(* Prosa-style arrival sequence *)
Definition arrival_seq : Type := time -> option job.

(* job extended with mutable info *)
Record job_data : Type := JD {
  event : job ;
  re_arrival : option instant ; (* None: no re-arrival yet,
                                   Some: either unblocked or
                                         restarted *)
  release : option instant ;  (* None: not yet released
                                 Some: last release *)
  service : duration ;  (* service still needed *)
  job_priority : option nat ; (* None: fixed task priority *)
  blocked : list lock ;  (* missing locks, if any *)
  core : nat ;         (* core the job is assigned to *) 
  }.

Definition eq_dec A : forall n m : A, {n = m} + {n <> m}.
Admitted.

Definition in_set A : A -> set A -> bool := set_mem (eq_dec A).
Definition ins {B} A n : Prop := in_set B n A = true.

Definition h_queues (C: set nat) (T: set task_type) : Type := 
  forall n: nat, ins C n -> forall m: task_type, ins T m ->
    sig (@Forall job_data (fun x => task (event x) = m /\ core x = n)).

Definition h_array {A: Type} (P: set A) (B: Type) : Type :=
  forall n: A, ins P n -> B.

Definition job_array {A: Type} (P: set A) : Type :=
  h_array P (option job_data).

Record Model : Type := {
  cores : set nat ;
  tasks : set task_type ;
  intrps : set task_type ;
  locks : set task_type ;
  }. 

(***************************************************************)

Record SchedAct : Type := SAC {
  active : bool ;  (* true during the scheduling cycle; 
                      false otherwise *)
  cycle_start : option time ;
  cycle_max_duration : option time ;
}.

Record SchedState (M : Model) : Type := SST {
  sched_act : SchedAct ; (* true during the scheduling cycle; 
                           false otherwise *)
  arrival_queue : list job ; (* arrivals between two cycles *)
  internal_queue : list job_data ; (* filtered arrival queue *)
  
  shape_array : job_array (tasks M) ; (* used to enforce minimum 
                                         inter-arrival times *)
  running_jobs : job_array (cores M) ; (* currently running *) 

  ready_queues : h_queues (cores M) (tasks M) ; 
  block_queues : h_queues (cores M) (tasks M) ; 
  unblock_queues : h_queues (cores M) (tasks M) ; (* just unblocked, 
     before rescheduling, which may take place by merging either with 
     internal_queue or ready_queue *)
}.

(***************************************************************)

Lemma h_queues_nil (C: set nat) (T: set task_type) : h_queues C T.
  unfold h_queues.
  intros.
  eexists nil.
  eauto.
Defined.

Lemma job_queue_nil {A: Type} (P: set A) : job_array P.
  unfold job_array.
  unfold h_array.
  intros.
  exact None.
Defined.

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
  SchedState M -> time -> time -> SchedState M :=
  fun s t d => match s with           
               | SST _ sa aq iq sh rj rq bq uq => match sa.(active) with
                                                  | true => s
                                                  | false =>             
                                                     let (aq', iq') := filter_arrival_queue aq sh in 
                                                     let sa' := SAC true (Some t) (Some d) in
                                                     SST M sa' aq' iq' sh rj rq bq uq
                                                  end
               end.                                     

Definition update_arrival_queue :
  SchedState M -> job -> SchedState M :=
  fun s j => match s with
             | SST _ sa aq iq sh rj rq bq uq => let aq' := j :: aq in
                                                SST M sa aq' iq sh rj rq bq uq end.

Definition update_block_event :
  SchedState M -> job -> lock -> SchedState M :=
  fun s j l => match s with
             | SST _ sa aq iq sh rj rq bq uq => let bq' := block_event_update j l bq in
                                                SST M sa aq iq sh rj rq bq' uq end.
   
Definition update_unblock_event :
  SchedState M -> lock -> SchedState M :=
  fun s l => match s with
             | SST _ sa aq iq sh rj rq bq uq => let (bq', uq') := unblock_event_update l bq uq in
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
