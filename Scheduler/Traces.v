Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Require Import AuxLib.
Require Import ArrivalData.
Require Import DataStruct.
Require Import DataLib.
Require Import State.
Require Import SchedAuxLib.
Require Import SchedLib.
Require Import FuncSpec.

Import ListNotations.

Definition Arrival_Manager (P: JPSpec) (arvs: arvs_type) (acts: acts_type)
           (t: time) : SM0 :=
  (TM_update_time t)
    >> (AM_add_new_jobs P arvs)
    >> (AM_add_preempt_secs acts).

Definition Lock_Manager (larvs: larvs_type) : SM0 :=
  (LM_add_lock_reqs larvs)
  >> (LM_release_locks larvs).

Definition TDMA_Manager : SM0 :=  
  AM_update_task_rem_budget
  >> AM_switch_act_tasks.

Definition RR_Manager (JP: JPSpec) (cs: list core_id) : SM0 :=  
  (QM_update_rem_budget cs)
  >> (QM_preempt_out_of_budget JP cs).

Definition SchedStateUpdate
           (P: TPSpec) (JP: JPSpec) (LP: LockProtocol)
           (cs: list core_id) (rs: list res_id) (t: time) 
           (arvs: arvs_type) (larvs: larvs_type) (acts: acts_type) : SM0 :=
  (Arrival_Manager JP arvs acts t)
  >> (Lock_Manager larvs)
  >> TDMA_Manager
  >> (RR_Manager JP cs)
  >> (QM_update_service cs)
  >> (QM_preempt_completed cs)
  >> QM_delete_completed
  >> (QM_update_job_priorities JP)
  >> LM_update_lock_info
  >> (LM_lock_prot_update LP) 
  >> (SM_gen_schedule P LP)
  >> TM_update_activation_time.


(**********************************************************************)

(* Prosa-style arrival sequence (enhanced with locking events) *)
Definition Arrival_seq : Type := time -> list Event.

(*** Partitioning the event in the arrival sequence *)

(* discriminate over an event: either a job arrival, an activation
   event, or a lock event *)
Definition discr_event (l: Event)
                       (xs: list (job_id * Job) * list LEvent * list AEvent) :
  list (job_id * Job) * list LEvent * list AEvent :=
  match xs with
  | (xs1, xs2, xs3) =>    
    match l with
    | AE t ae => (xs1, xs2, ae :: xs3)             
    | JA t c i j => ((i, J3 t c j) :: xs1, xs2, xs3)
    | LE t le => (xs1, le :: xs2, xs3) end end.                

(* partition the list of the incoming events *)
Definition part_events (ls: list Event) :
  list (job_id * Job) * list LEvent * list AEvent :=
  fold_right discr_event (nil, nil, nil) ls.

(* partition the events arriving at a given time *)
Definition timed_event_partition (arv: Arrival_seq) (t: time) :
  arv_type * larv_type * act_type :=
  let pp := part_events (arv t) in
  match pp with
  | (pp1, pp2, pp3) =>   
    ((t, pp1), (t, pp2), (t, pp3)) end.


(*** INTERFACE *)

(* job arrivals at time t *)
Definition jobs_in (arv: Arrival_seq) (t: time) : arv_type :=
  fst (fst (timed_event_partition arv t)).

(* incoming lock events at time t *)
Definition res_int_in  (arv: Arrival_seq) (t: time) : larv_type :=
  snd (fst (timed_event_partition arv t)).

Definition act_in  (arv: Arrival_seq) (t: time) : act_type :=
  snd (timed_event_partition arv t).


(******** Traces ***************************************************)

Definition ModelFrameUpdate (M: Model) (F: ModelFrame) :
         RS1 ModelFrame :=
  match M with | MM le te re ar ac sp lp mp =>
                    let rs := map fst re
                    in match F with
                       | MF (MD x1 x2 x3 x4) sst =>
                         let t := x1 + 1
(*                         in let ks := core_env x6               *) 
(*                         in let nt := model_activation_pol M ks x5 t  *)
                         in let nscs := SchedStateUpdate
                                          (task_pol sp) (job_pol sp)
                                          lp (arch_core_list ar)
                                          rs t x2 x3 x4 sst
                         in match nscs with
                            | OK _ _ _ scs => OK1 (MF (MD t nil nil nil) scs) 
                            | _ => Error _ _ None
                            end end end.

(*
Definition ModelFrameUpdate (M: Model) (F: ModelFrame) :
         RS1 ModelFrame :=
  match M with | MM le te re ar ac sp lp mp =>
                    let rs := map fst re
                    in match F with
                       | MF x1 x2 x3 x4 x5 x6 =>
                         let t := x1 + 1
                         in let ks := core_env x6                
                         in let nt := model_activation_pol M ks x5 t 
                         in let nscs := SchedStateUpdate
                                          (task_pol sp) (job_pol sp)
                                          lp (arch_core_list ar)
                                          rs t x3 x4 x5 x6
                         in match nscs with
                            | OK _ _ _ scs => OK1 (MF t nt nil nil x5 scs) 
                            | _ => Error _ _ None
                            end end end.
*)

(* jobs arrived at t are queued at t+1.  Each slice starts (and ends)
   with a scheduler activation. The start state of a slice
   coincides with the end state of the previous slice (or with the
   initial state). The end state of the slice is 'completed' by
   updating the scheduler and emptying the arrival queues. Notice that
   if the slice starts at t0 and ends at time t+1, the scheduler
   activated at t+1 adds all the jobs arrived in the closed interval
   [t0, t]. *)
Inductive BuildSlice (arv: Arrival_seq) :
  forall (n: duration) (mf1 mf2: ModelFrame), Type :=
| StartState : forall t mf, t = ModelTime mf ->
                             is_start_frame mf = true -> 
                            BuildSlice arv 0 mf mf
| InnerState : forall n t ls1 ls2 ls3 mf mf1 mf2,
    t = ModelTime mf1 ->
    is_start_frame mf1 = false ->
    ls1 = jobs_in arv t ->
    ls2 = res_int_in arv t ->
    ls3 = act_in arv t ->
    mf2 = MF (t + 1) (NextAct mf1) (job_arrivals mf1 ++ [ls1])
             (res_int_arrivals mf1 ++ [ls2])
             (act_arrivals mf1 ++ [ls3]) (sched_state mf1) ->
    BuildSlice arv n mf mf1 ->
   BuildSlice arv (n + 1) mf mf2.

Variant CompleteSlice (M: Model) (arv: Arrival_seq) :
  forall (s0: ModelFrame) (s2: RS1 ModelFrame), Prop :=
  | Build : forall n (mf1 mf2: ModelFrame) (rf3: RS1 ModelFrame),
    BuildSlice arv n mf1 mf2 ->
    rf3 = ModelFrameUpdate M mf2 ->
    is_start_frame mf2 = true ->
    CompleteSlice M arv mf1 rf3.

Definition slice_end_time_aux (x: RS1 ModelFrame) : time :=
  match x with
  | OK _ _ _ y => ModelTime y
  | _ => 0 end.                        

Definition slice_lock_trace_aux (x: RS1 ModelFrame) : larvs_type :=
  match x with
  | OK _ _ _ y => res_int_arrivals y
  | _ => nil end.
  
Record Slice (M: Model) (arv: Arrival_seq) : Type :=
  SL { slice_start : ModelFrame ;
       slice_end : RS1 ModelFrame ;
       slice : CompleteSlice M arv slice_start slice_end ;

       slice_ok : bool := match slice_end with
                          | OK _ _ _ _ => true
                          | _ => false end ;                
       slice_start_time : time := ModelTime slice_start ;
       slice_end_time : time := slice_end_time_aux slice_end ;
       slice_job_trace : arvs_type := job_arrivals slice_start ;
       slice_lock_trace : larvs_type :=
         slice_lock_trace_aux slice_end ;
       slice_sched_state : SchedState := sched_state slice_start ;
       slice_end_sched_state : RS1 SchedState :=
         match slice_end with
         | OK _ _ _ s => OK1 (sched_state s)
         | _ => Error1 end ;
      }.

Inductive SliceSeq0 (M: Model) (arv: Arrival_seq) :
  list (Slice M arv) -> Prop :=
| SliceSeqNil0 : forall sl, SliceSeq0 M arv [sl]
| SliceSeqCons0 : forall sl1 sl2 sls0 sls1 sls2 s,
    SliceSeq0 M arv sls1 ->
    sls1 = sls0 ++ [sl1] ->
    sls2 = sls1 ++ [sl2] ->
    OK1 s = slice_end M arv sl1 ->
    s = slice_start M arv sl2 ->
    SliceSeq0 M arv sls2.

(** Initialisation ****************************************************)

Definition init_Task_info (tsk: Task) : Task_info :=
  TKI tsk nil (fun _ => None) (fun _ => None).

Definition init_Core_info (f: core_id -> cluster_id) (c: core_id) :
  Core_info := CFI (f c) 1 (TJI None None) 0.

Definition init_Res_info (r: Resource) : Res_info := RFI r None nil.

Definition init_Cluster_info (c: Cluster) : Cluster_info :=
  CLS c nil None. 

Definition InitSchedState (M: Model) : SchedState :=
  {| job_env := nil ;
     task_env := mapE init_Task_info (model_task_env M) ;
     core_env := map (fun x =>
         (x, init_Core_info (model_core2cluster M) x)) (model_core_list M) ;
     res_env := mapE init_Res_info (model_resource_env M) ;
     cluster_env := mapE init_Cluster_info (model_cluster_env M) ;
     SchedTime := 0 ;
     LastSlice := 0 ;
     model := M ; |}.

Definition GenInitModelFrame (M: Model) (sst: SchedState) :
  ModelFrame :=
  let tm := SchedTime sst
  in {| ModelTime := tm ;
        NextAct := tm ;
        job_arrivals := nil ;
        res_int_arrivals := nil ;
        act_arrivals := nil ;
        sched_state := MODEL_init_task_policy (InitSchedState M) ; |}.

Definition InitModelFrame (M: Model) : ModelFrame :=
  GenInitModelFrame M (InitSchedState M).

Definition InitBuildSlice (M: Model) (arv: Arrival_seq) :
  BuildSlice arv 0 (InitModelFrame M) (InitModelFrame M) :=
  let mf := InitModelFrame M
  in let sst := sched_state mf
  in StartState arv (ModelTime mf) mf eq_refl eq_refl.

Definition InitCompleteSlice (M: Model) (arv: Arrival_seq) :
  CompleteSlice M arv (InitModelFrame M)
                (ModelFrameUpdate M (InitModelFrame M)) :=
  let mf := InitModelFrame M
  in let mf1 := ModelFrameUpdate M mf
  in Build M arv 0 mf mf mf1 (InitBuildSlice M arv) eq_refl eq_refl.      

Definition InitSlice (M: Model) (arv: Arrival_seq) :
  Slice M arv := {|
    slice_start := InitModelFrame M ;
    slice_end := ModelFrameUpdate M (InitModelFrame M) ;
    slice := InitCompleteSlice M arv ; |}.


(************************************************************************)

Inductive SliceSeq (M: Model) (arv: Arrival_seq) :
  list (Slice M arv) -> Prop :=
| SliceSeqNil : SliceSeq M arv [InitSlice M arv]
| SliceSeqCons : forall sl1 sl2 sls0 sls1 sls2 s,
    SliceSeq M arv sls1 ->
    sls1 = sls0 ++ [sl1] -> sls2 = sls1 ++ [sl2] ->
    OK1 s = slice_end M arv sl1 ->
    s = slice_start M arv sl2 ->
    SliceSeq M arv sls2.

(************************************************************************)

Definition ModelTime_aux (x: RS1 ModelFrame) : time :=
  match x with
  | OK _ _ _ y => ModelTime y
  | _ => 0
  end.         

Fixpoint end_seq_time (M: Model) (arv: Arrival_seq)
         (sls: list (Slice M arv)) : time :=
  match sls with
  | nil => 0
  | [x] => ModelTime_aux (slice_end M arv x)
  | _ :: xs => end_seq_time M arv xs end.


(*
(* the scheduler is activated at time t *)
Definition QI_in : Arrival_seq -> time -> Prop :=
  fun arv t => In (QI t) (arv t).
*)
(*
(* the scheduler is not activated at time t *)
Definition no_QI_in : Arrival_seq -> time -> Prop :=
  fun arv t => not (QI_in arv t).
*)

(*
Lemma QI_in_simpl (M: Model) (arv: Arrival_seq) :
  QI_in arv 0 -> QI_in arv (ModelTime (InitModelFrame M)).
  simpl; auto.  Qed.
*)
