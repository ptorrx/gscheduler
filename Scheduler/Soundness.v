Require Import Nat.
Require Import ListSet. 
Require Import PeanoNat.
Require Import List.

Require Import AuxLib.
Require Import ArrivalData.
Require Import DataStruct.
Require Import DataLib.
Require Import State.
Require Import SchedAuxLib.
Require Import SchedLib.
Require Import FuncSpec.
Require Import Traces.

Import ListNotations.

(** State properties *)

Definition is_blocked (sst: SchedState) (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env sst) j = Some x ->
                      blocked x = true.

Definition is_not_blocked (sst: SchedState) (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env sst) j = Some x ->
                      blocked x = false.

Definition is_preemptible (sst: SchedState) (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env sst) j = Some x ->
  forall c: Core_info, ci_job c = Some j ->                     
                      not_non_preemptible x = true \/
                      just_scheduled c = true.

Definition is_preemptible_gen (sst: SchedState) (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env sst) j = Some x ->
  forall c: Core_info, ci_job c = Some j ->                     
                      preemptible x = true \/
                      just_scheduled c = true.

Definition is_a_core (sst: SchedState) (c: core_id) : Prop :=
  inList (mcores sst) c = true.

Definition is_a_cluster (sst: SchedState) (l: cluster_id) : Prop :=
  inList (mclusters sst) l = true.

Definition is_a_core_in_cluster (sst: SchedState)
           (c: core_id) (l: cluster_id) : Prop :=
  inList (mcores sst) c = true 
  /\ mcore2cluster sst c = l.

Definition is_assigned_to_cluster (sst: SchedState)
           (j: job_id) (l: cluster_id) : Prop :=
  exists jj: Job_info, findE (job_env sst) j = Some jj
                       /\ designated_cluster jj = l.  

Definition is_executing_on_core (sst: SchedState)
           (j: job_id) (c: core_id) : Prop :=
  currently_executing sst c = Some j.

Definition is_idle (sst: SchedState) (c: core_id) : Prop :=
  currently_executing sst c = None.

Definition is_executing (sst: SchedState) (j: job_id) : Prop := 
  executing (cluster_env sst) (core_env sst) j = true.

Definition is_pending (sst: SchedState) (j: job_id) : Prop :=
  exists jj: Job_info,
    findE (job_env sst) j = Some jj /\ pending jj = true.

Definition is_not_task_blocked_on_core (sst: SchedState)
           (j: job_id) (c: core_id) : Prop :=
            job_not_task_blocked_on_core (core_env sst)
                                         (cluster_env sst)
                                         (job_env sst) c j = true.

Definition is_task_blocked_on_core (sst: SchedState)
           (j: job_id) (c: core_id) : Prop :=
            job_task_blocked_on_core (core_env sst)
                                     (cluster_env sst)
                                     (job_env sst) c j = true.

Definition is_nominally_runnable_on_core (M: Model) (sst: SchedState)
           (j: job_id) (c: core_id) : Prop :=
  can_run_on (cluster_env sst) (full_env sst) j c = true.                                        
Definition is_runnable_on_core (M: Model) (sst: SchedState)
           (j: job_id) (c: core_id) : Prop :=
  is_nominally_runnable_on_core M sst j c 
  /\ is_not_task_blocked_on_core sst j c.                                                        
Definition is_runnable_in_cluster (M: Model) (sst: SchedState)
           (j: job_id) (l: cluster_id) : Prop :=  
  exists c1: core_id, is_a_core_in_cluster sst c1 l
                      /\ is_runnable_on_core M sst j c1.


(**********************************************************************)

(** Scheduler correctness *)

(* Scheduler trace, associating an arrival sequence and a sequence of
slices *)
Definition SchedTrace (M: Model) (arv: Arrival_seq)
           (sls: list (Slice M arv)) : Prop :=
  SliceSeq M arv sls.

(* In the scheduler state sst, j1 has higher priority than j2. j1 and
   j2 are actually identifiers, and they are associated to
   (incomplete) jobs in the job environment of sst. The scheduling
   policy is specified in the model M. *)
Definition HrPrior (M: Model) (sst: SchedState) (c: cluster_id)
           (j1 j2: job_id) : Prop :=
  let fenv := full_env sst in
  let m1 := findE fenv j1 in
  let m2 := findE fenv j2 in
  forall (fi1 fi2: FInfo), (m1 = Some fi1) -> (m2 = Some fi2) ->
              DPrior_HEqB (model_task_pol M) c (j1, fi1) (j2, fi2) = true.
  
(* At the end of the scheduling cycle, every scheduled job is pending,
   runnable w.r.t to the cluster it is scheduled on, it is neither
   blocked nor task-blocked *)
Definition SchedState_safe (M: Model) (sst: SchedState) : Prop :=
  forall c: core_id, is_a_core sst c ->
  forall j: job_id, is_executing_on_core sst j c ->
            is_pending sst j     
            /\ is_runnable_on_core M sst j c  
            /\ is_not_blocked sst j.

(* The scheduler cycle-end state is correct from the point of view of
   scheduling: each scheduled job, if preemptible, has higher priority
   than all the ready jobs which are runnable in the same cluster and
   are not running. This is expressed in a contraposed form: if a job
   is ready and runnable in the cluster, it is not blocked, and it has
   higher priority than the given, preemptible one, then it is
   executing.  Notice that by our definitions every job is instantly
   preemptible at the start of its execution. *)
Definition SchedState_correct (M: Model) (sst: SchedState) : Prop :=
  forall l: cluster_id, is_a_cluster sst l ->
  forall c: core_id, is_a_core_in_cluster sst c l ->                       
  forall j1: job_id, is_executing_on_core sst j1 c ->
             is_preemptible sst j1 ->          
    forall j2: job_id,
      is_runnable_in_cluster M sst j2 l ->          
      is_not_blocked sst j2 ->
      HrPrior M sst l j2 j1 ->
      is_executing sst j2.

(* Weak work conservation property, that needs to hold for the
   cycle-end state: if no job is scheduled on a core (i.e. the core is
   idle), then all the jobs that are nominally runnable on that core
   must be blocked, or task_blocked. *)
Definition SchedState_wconserv (M: Model) (sst: SchedState) : Prop :=
  forall c: core_id, is_a_core sst c ->
                     is_idle sst c ->
  forall j: job_id, is_pending sst j -> 
                    is_nominally_runnable_on_core M sst j c ->
                    is_blocked sst j 
                    \/ is_task_blocked_on_core sst c j 
                    \/ is_executing sst j.

(* The correctness statement for the scheduler: every scheduler state
   in the trace is correct and weakly work conserving. This definition
   should be provable as a theorem. Since the cycle-end state of the
   scheduler is preserved through the slice, it suffices to consider
   each cycle-end state. On the other hand, during the scheduling
   process, the state might well break the invariant. *)
Definition Correctness (M: Model) (arv: Arrival_seq)
           (sls: list (Slice M arv))
           (p: SchedTrace M arv sls) : Prop :=
  forall sl: Slice M arv, In sl sls ->
                          let sst := slice_sched_state M arv sl in
                          SchedState_correct M sst 
                          /\ SchedState_wconserv M sst 
                          /\ SchedState_safe M sst.


(* we assume the scheduler is activated at time 0 *)
(* Parameter QI_start : forall arv: Arrival_seq, QI_in arv 0.  *)
(*
Definition QI_asm (M: Model) (arv: Arrival_seq) :
  QI_in arv (ModelTime (InitModelFrame M)) :=
  QI_in_simpl M arv (QI_start arv).
*)

(*
Definition SchedState_correct1 (M: Model) (sst: SchedState) : Prop :=
  forall l: cluster_id, is_a_cluster sst l ->
  forall c: core_id, is_a_core_in_cluster sst c l ->                       
  forall j1: job_id,
             is_pending sst j1 ->           
             is_executing_on_core sst j1 c -> 
             is_preemptible sst j1 ->          
      forall j2: job_id,
      is_pending sst j2 ->         
      is_runnable_in_cluster M sst j2 l ->          
      is_not_blocked sst j2 ->
      HrPrior M sst l j2 j1 ->
      is_executing sst j2.

Lemma BuildSlicePreserve (arv: Arrival_seq)
        (n: duration) (mf1 mf2: ModelFrame) :
      BuildSlice arv n mf1 mf2 ->
      sched_state mf1 = sched_state mf2.
  intros.
  induction X; auto.
  rewrite e4; simpl.
  auto.
Qed.  

Lemma StateUpdatePreserve (M: Model) (arv: Arrival_seq)
        (sl: Slice M arv) :
    SchedState_correct1 M (sched_state (slice_start M arv sl)) ->
    forall mf,
      slice_end M arv sl = OK1 mf ->
      SchedState_correct1 M (sched_state mf).
  intros.
  unfold slice_end in H0.
  destruct sl; simpl.
  destruct slice.
  simpl in *.
  destruct rf3.
  2: { inversion H0. }
  inversion H0; subst.
  simpl in *.
  
  unfold ModelFrameUpdate in e.
  destruct M; simpl.
Admitted.  
 
Lemma Correct1 (M: Model) (arv: Arrival_seq)
           (sls: list (Slice M arv))
           (p: SchedTrace M arv sls) :
  forall sl: Slice M arv, In sl sls ->
                          let sst := slice_sched_state M arv sl in
                          SchedState_correct1 M sst.
  unfold SchedTrace in p.
  induction p.
  
(* base case *)
  intros.
  simpl in H.
  destruct H; try intuition; subst.

  unfold slice_sched_state in sst.
  unfold InitSlice in *.
  simpl in sst.
  
  unfold SchedState_correct1.
  
  intros.
  unfold is_pending in H1.
  destruct H1 as [jj1 H1].
  destruct H1 as [H01 H02].
  simpl in H01.
  inversion H01.

  (* step case *)
  
  intros.

  rewrite H0 in H3; simpl.
  eapply in_app_or in H3.
  destruct H3.

  specialize (IHp sl H3).
  auto.

  simpl in H3.
  destruct H3; intuition.
  subst.
  
  unfold SchedState_correct1.
  intros.
  specialize (IHp sl1).

  assert (In sl1 (sls0 ++ [sl1])) as K.
  { intuition. }
  
  specialize (IHp K).
  


  
  destruct sl; simpl.
  destruct sl1; simpl.
  simpl in *.
  unfold Traces.slice_sched_state in sst.
  simpl in sst.
  inversion slice0; subst.
  unfold ModelFrameUpdate in H.
  destruct M; simpl.
  destruct mf2; simpl.

  unfold SchedState_correct1.
  intros.
  simpl in *.
  
Admitted.
  

(*  
  specialize (IHp sl1).
  assert (In sl1 sls1) as K.
  rewrite H.
  intuition.
  specialize (IHp K).
  subst sst.
  exact IHp.
  
  
  unfold is_a_core_in_cluster in H1.
  unfold is_a_core in H0.
  destruct H1.
  specialize (H0 H1 j1).
  unfold is_executing_on_core in H0.
  unfold currently_executing in H0.

  unfold is_runnable_in_cluster in H4.
  
  
  unfold is_executing.
  unfold executing.
  unfold executing_jobs.
  simpl.

  unfold map_init_core_info.
  unfold init_core_info.
  unfold mapE2.
  unfold mapP.
  

  unfold InitSlice in *.
  unfold InitModelFrame in *.
  unfold GenInitModelFrame in *.
  simpl in *.

  unfold map_init_core_info in *.
  
  unfold SchedState_correct.
  intros.
  unfold is_executing.
  unfold executing.
  unfold executing_jobs.
  
  
  intros.
  unfold InitSlice in *.
  unfold slice_sched_state in sst.
  unfold InitModelFrame in *.
  unfold GenInitModelFrame in *.
  rewrite 
  
  Focus 2.
  


Variable inListS : forall {M: Model} {arv: Arrival_seq},
    list (Slice M arv) -> Slice M arv -> Prop.

Variable slice_SchedState : forall {M: Model} {arv: Arrival_seq},
    Slice M arv -> SchedState.
  
Lemma xxx (M: Model) (arv: Arrival_seq) (sls: list (Slice M arv)) :
  SchedTrace M arv sls -> 
  forall sl, inListS sls sl ->
             forall st, st = slice_SchedState sl ->
                  SchedState_correct M st.       
             
Lemma SlicePreserveSchedState (M: Model) (arv: Arrival_seq)
           (sl: Slice M arv) :
  let sst1 := slice_sched_state M arv sl in
  let ost2 := slice_end_sched_state M arv sl in
  OK1 sst1 = ost2.
Admitted.
*)
*)
