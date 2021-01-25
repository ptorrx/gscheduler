Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Require Import AuxLib.
Require Import DataStruct.
Require Import FuncSpec.

Import ListNotations.


(*** Partitioning the event in the arrival sequence *)

(* discriminate over an event: either a job arrival (this is also the
   case for QI), or a lock event *)
Definition discr_event (l: Event)
                       (xs: list (job_id * Job) * list LEvent) :
  list (job_id * Job) * list LEvent :=
  match l with
  | QI _ => xs  
  | JA t c i j => ((i, J3 t c j) :: (fst xs), snd xs)
  | LE t le => (fst xs, (le :: (snd xs))) end.                

(* partition the list of the incoming events *)
Definition part_events (ls: list Event) :
  list (job_id * Job) * list LEvent :=
  fold_right discr_event (nil, nil) ls.

(* partition the events arriving at a given time *)
Definition timed_event_partition (arv: Arrival_seq) (t: time) :
  arv_type * larv_type :=
  let pp := part_events (arv t) in
  ((t, fst pp), (t, snd pp)).


(*** INTERFACE *)

(* job arrivals at time t *)
Definition jobs_in (arv: Arrival_seq) (t: time) : arv_type :=
  fst (timed_event_partition arv t).

(* incoming lock events at time t *)
Definition res_int_in  (arv: Arrival_seq) (t: time) : larv_type :=
  snd (timed_event_partition arv t).

(* the scheduler is activated at time t *)
Definition QI_in : Arrival_seq -> time -> Prop :=
  fun arv t => In (QI t) (arv t).

(* the scheduler is not activated at time t *)
Definition no_QI_in : Arrival_seq -> time -> Prop :=
  fun arv t => not (QI_in arv t).



(******** Traces ***************************************************)
(*
Definition SchedStateUpdate 
           (P: TPSpec) (JP: JPSpec) (A: ArchPol) (C: ClusterPol)
           (cs: list core_id) (rs: list res_id) (t: time) 
           (arvs: arvs_type) (larvs: larvs_type) :
  SchedState -> SchedState := 
Seq
  (Seq 
       (Seq (AM_main_seq JP arvs larvs t)
            AM_TDMA_main_seq)
       (Seq (QM_update_service cs)
            (Seq (Seq (QM_update_rem_budget cs)
                      (QM_preempt_and_update_enq JP cs))
                 (Seq (Seq QM_update_task_priorities  (* not needed *) 
                           (QM_update_job_priorities JP))
                      (SM_gen_schedule P A C))))) 
       (Seq (QM_preempt_blocked_and_completed cs)
            (QM_delete_completed_jobs)).   
*)

(* TODO: preempt blocked, preempt and delete completed, eliminate
pre-preemption, fix problem with designated_core *)

(* SchedState -> SchedState := Seq (Seq (Seq (AM_main_seq JP arvs
 larvs t) AM_TDMA_main_seq) (QM_update_task_priorities)) (* not needed
 *) (* (QM_update_rem_budget cs))) *) (Seq (* Seq (Seq
 (LM_add_lock_reqs larvs) *) (QM_update_service cs) (*
 LM_delete_relings rs larvs) *) (* (Seq (LM_delete_relings rs larvs)
 (LM_main cs rs))) *) (Seq (QM_update_job_priorities JP)
 (SM_gen_schedule P A)).  *)

Definition ModelFrameUpdate (M: Model) (F: ModelFrame) :
         RS1 ModelFrame :=
  match M with | MM tp jp m1p m2p ap cp cs le te re f =>
                    let rs := map fst re
                    in match F with
                       | MF x1 x2 x3 x4 =>
                         let t := x1 + 1
                         in let nscs := SchedStateUpdate
                                          tp jp ap cp cs rs t x2 x3 x4
                         in match nscs with
                            | OK _ _ _ scs => OK1 (MF t nil nil scs) 
                            | _ => Error _ _ None
                            end end end.

(* jobs arrived at t are queued at t+1.  Each slice starts (and ends)
   with a scheduler activation event. The start state of a slice
   coincides with the end state of the previous slice (or with the
   initial state). The end state of the slice is 'completed' by
   updating the scheduler and emptying the arrival queues. Notice that
   if the slice starts at t0 and ends at time t+1, the scheduler
   activated at t+1 adds all the jobs arrived in the closed interval
   [t0, t]. *)
Inductive BuildSlice (arv: Arrival_seq) :
  forall (n: duration) (mf1 mf2: ModelFrame), Type :=
| StartState : forall t mf, t = ModelTime mf ->
                            QI_in arv t ->
                            BuildSlice arv 0 mf mf
| InnerState : forall n t ls1 ls2 mf mf1 mf2,
    t = ModelTime mf1 ->
    no_QI_in arv t ->
    ls1 = jobs_in arv t ->
    ls2 = res_int_in arv t ->
    mf2 = MF (t + 1) (job_arrivals mf1 ++ [ls1])
             (res_int_arrivals mf1 ++ [ls2]) (sched_state mf1) ->
    BuildSlice arv n mf mf1 ->
   BuildSlice arv (n + 1) mf mf2.

(*
Inductive BuildSlice (arv: Arrival_seq) :
  forall (n: duration) (mf1 mf2: ModelFrame), Prop :=
| StartState : forall t mf, t = ModelTime mf ->
                            QI_in arv t ->
                            BuildSlice arv 0 mf mf
| InnerState : forall n t ls1 ls2 mf mf1 mf2,
    t = ModelTime mf1 ->
    no_QI_in arv t ->
    ls1 = jobs_in arv t ->
    ls2 = res_int_in arv t ->
    mf2 = MF (t + 1) (job_arrivals mf1 ++ [ls1])
             (res_int_arrivals mf1 ++ [ls2]) (sched_state mf1) ->
    BuildSlice arv n mf mf1 ->
   BuildSlice arv (n + 1) mf mf2.
*)

Variant CompleteSlice (M: Model) (arv: Arrival_seq) :
  forall (s0: ModelFrame) (s2: RS1 ModelFrame), Prop :=
  | Build : forall n (mf1 mf2: ModelFrame) (rf3: RS1 ModelFrame),
    BuildSlice arv n mf1 mf2 ->
    rf3 = ModelFrameUpdate M mf2 ->
    (* rf3 = OK1 mf3 -> *)
    QI_in arv (ModelTime mf2) ->
    CompleteSlice M arv mf1 rf3.
(*
  | ErrorSlice : forall n (mf1 mf2: ModelFrame) (rf3: RS1 ModelFrame),
    BuildSlice arv n mf1 mf2 ->
    rf3 = ModelFrameUpdate M mf2 ->
    rf3 = Error _ _ None ->
    QI_in arv (ModelTime mf2) -> 
    CompleteSlice M arv mf1 rf3.  
*)
(*
Definition m3 (M: Model) (arv: Arrival_seq) 
  (s0 s2: ModelFrame) := RS1 (CompleteSlice M arv s0 s2).
*)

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
       slice_sched_state : SchedState := sched_state slice_start 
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

(** Initialisation
****************************************************)

Definition init_Task_info (tsk: Task) : Task_info :=
  TKI tsk nil (fun _ => None) (fun _ => None).

Definition init_Core_info (f: core_id -> cluster_id) (c: core_id) :
  Core_info := CFI (f c) 1 (TJI None None) 0.

Definition init_Res_info (r: Resource) : Res_info := RFI r None.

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
        job_arrivals := nil ;
        res_int_arrivals := nil ;
        sched_state := MODEL_init_task_policy (InitSchedState M) ; |}.

Definition InitModelFrame (M: Model) : ModelFrame :=
  GenInitModelFrame M (InitSchedState M).

Definition InitBuildSlice (M: Model) (arv: Arrival_seq)
           (p: QI_in arv (ModelTime (InitModelFrame M))) :
  BuildSlice arv 0 (InitModelFrame M) (InitModelFrame M) :=
  let mf := InitModelFrame M
  in let sst := sched_state mf
  in StartState arv (ModelTime mf) mf eq_refl p.

Definition InitCompleteSlice (M: Model) (arv: Arrival_seq)
           (p: QI_in arv (ModelTime (InitModelFrame M))) :
  CompleteSlice M arv (InitModelFrame M)
                (ModelFrameUpdate M (InitModelFrame M)) :=
  let mf := InitModelFrame M
  in let mf1 := ModelFrameUpdate M mf
  in Build M arv 0 mf mf mf1 (InitBuildSlice M arv p) eq_refl p.             

(*
Definition InitCompleteSlice (M: Model) (arv: Arrival_seq)
           (p: QI_in arv (ModelTime (InitModelFrame M))) :
  RS1 (CompleteSlice M arv (InitModelFrame M)
                (ModelFrameUpdate M (InitModelFrame M))) :=
  let mf := InitModelFrame M
  in let mf1 := ModelFrameUpdate M mf
     in match mf1 with
     | OK _ _ _ mf3 =>     
       Build M arv 0 mf mf mf3 (InitBuildSlice M arv p) eq_refl p
     | _ => Error _ _ None
     end.             
*)

Definition InitSlice (M: Model) (arv: Arrival_seq)
           (p: QI_in arv (ModelTime (InitModelFrame M))) :
  Slice M arv := {|
    slice_start := InitModelFrame M ;
    slice_end := ModelFrameUpdate M (InitModelFrame M) ;
    slice := InitCompleteSlice M arv p ; |}.

Lemma QI_in_simpl (M: Model) (arv: Arrival_seq) :
  QI_in arv 0 -> QI_in arv (ModelTime (InitModelFrame M)).
  simpl; auto.  Qed.


(************************************************************************)

Inductive SliceSeq (M: Model) (arv: Arrival_seq)
          (p: QI_in arv (ModelTime (InitModelFrame M))) :
  list (Slice M arv) -> Prop :=
| SliceSeqNil : SliceSeq M arv p [InitSlice M arv p]
| SliceSeqCons : forall sl1 sl2 sls0 sls1 sls2 s,
    SliceSeq M arv p sls1 ->
    sls1 = sls0 ++ [sl1] -> sls2 = sls1 ++ [sl2] ->
    OK1 s = slice_end M arv sl1 ->
    s = slice_start M arv sl2 ->
    SliceSeq M arv p sls2.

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
