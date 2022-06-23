Require Import Nat.
Require Import ListSet. 
Require Import PeanoNat.
Require Import List.

Require Import utils_BaseAux4.
Require Import utils_EnvAux4.
Require Import utils_Compare4.
Require Import input_ArrivalData4.
Require Import model_DataStruct4.
Require Import model_Policies4.
Require Import lib_DataLib4.
Require Import lib_SchedAuxLib4.
Require Import lang_SchedLib4.
Require Import lang_FuncSpec4.
Require Import output_Traces4.

Import ListNotations.

(** State properties *)

Definition is_running {M: Model} (sst: @State M) (j: job_id) : Prop :=
  InList (on_core_jobs (ST_cenv sst)) j = true.

Definition is_running_on_core {M: Model} (sst: @State M)
           (j: job_id) (c: core_id) : Prop :=
  job_which_core (ST_cenv sst) j = Some c. 

Definition is_not_preemptible {M: Model} (sst: @State M) (j: job_id) :
  Prop := match sst with
  | SST tenv cenv jenv lenv renv tm =>  
      non_preemptible M tm renv tenv jenv j = Some true end.

Definition has_gteq_priority {M: Model} (sst: @State M) (j1 j2: job_id) :
  Prop :=
  GenPriorBRelW_P M (integrated_priority M)
                  (ST_tenv sst) (ST_jenv sst) (ST_renv sst) j1 j2 = true.

Definition needs_res {M: Model} (sst: @State M) (j: job_id) (r: res_id) :
  Prop := job_requires_res (RE_reqs sst) j r = true.
                   
Definition has_res {M: Model} (sst: @State M) (j: job_id) (r: res_id) :
  Prop := job_holds_res (RE_locks sst) j r = true.

Definition has_res_since {M: Model} (sst: @State M)
           (j: job_id) (r: res_id) (t: time) :
  Prop := job_holds_res_since (RE_locks sst) j r = Some t.

Definition is_blocked_by {M: Model} (sst: @State M) (j1 j2: job_id) : Prop :=
  exists r: res_id, needs_res sst j1 r /\ has_res sst j2 r.

Definition has_been_blocked_by {M: Model} (sst: @State M)
           (j1 j2: job_id) : Prop :=
  exists (r: res_id) (t: time),
    needs_res sst j1 r /\ has_res_since sst j2 r t /\ t < TM_time sst.


(* PROBLEM: too many dependencies, all due to affinity  *)
Definition can_run_on_core {M: Model} (sst: @State M)
           (j: job_id) (c: core_id) : Prop :=
  match sst with
  | SST tenv cenv jenv lenv renv tm =>  
    let cs := tagged_job_TargetCores_P M tm jenv renv tenv lenv cenv j
    in InList cs c = true end.                                   

(*** Main state-level specification ***)
Definition StateSoundness (M: Model) (sst: @State M) (j: job_id) : Prop :=
  let t := TM_time sst
  in not (is_running sst j) ->
     (forall c: core_id, can_run_on_core sst j c ->
         exists j': job_id,                
                        (is_running_on_core sst j' c) /\
                        (has_gteq_priority sst j' j \/
                         is_not_preemptible sst j'))
     \/ exists j': job_id, is_blocked_by sst j j' /\
                           (has_gteq_priority sst j' j \/
                            has_been_blocked_by sst j j'). 
                          
Definition SoundState (M: Model) (sst: @State M) :
  Prop :=
  forall j: job_id, In j (present_jobs sst) ->
                    StateSoundness M sst j.

(*** Main update-state specification (no known preconditions...) ***)
Definition QM_apply_scheduling_OK (M: Model) (sst: @State M) :
  Prop :=
  forall sst1, OK _ sst1 = QM_apply_scheduling M sst ->
               SoundState M sst1.

Definition SchedStateUpdate_OK (MM: Model) (MD: ModelData) (t: time)  
           (sst: @State MM) : Prop :=
  forall sst1, OK _ sst1 = SchedStateUpdate MM MD t sst ->
               SoundState MM sst1.

Definition consecutive_states_agree_on_present_items {MM}
  (sst0 sst1: @State MM) (md: ModelData) : Prop.
Admitted.

Definition SoundStep (MM: Model) (MD: ModelData) (t: time)  
           (sst: @State MM) : Prop :=
  forall sst1, OK _ sst1 = SchedStateUpdate MM MD t sst ->
               consecutive_states_agree_on_present_items sst sst1 MD.

(*** Main scheduler specification ***)
Definition Scheduler_pointwise_OK (MM: Model)
                                  (arv: Arrival_seq) (t: time) : Prop :=
  forall mfr, OK _ mfr = Scheduler MM arv t ->
               SoundState MM (snd mfr).
  
Definition Scheduler_stepwise_OK (MM: Model)
                                 (arv: Arrival_seq) (t: time) : Prop :=
  forall mfr, OK _ mfr = Scheduler MM arv t ->
               SoundStep MM (fst mfr) t (snd mfr).

Definition Scheduler_OK (MM: Model)
                        (arv: Arrival_seq) (t: time) : Prop := 
     Scheduler_pointwise_OK MM arv t /\
     Scheduler_stepwise_OK MM arv t.  
  
  
(**********************************************************************)

(*
Definition is_blocked (M: Model) (sst: SchedState M) (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env M sst) j = Some x ->
                      blocked x = true.

Definition is_not_blocked (M: Model) (sst: SchedState M)
           (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env M sst) j = Some x ->
                      blocked x = false.

Definition is_strongly_blocked (M: Model) (sst: SchedState M)
           (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env M sst) j = Some x ->
                      strongly_blocked (res_env M sst) x = true.

Definition is_not_strongly_blocked (M: Model) (sst: SchedState M)
           (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env M sst) j = Some x ->
                      strongly_blocked (res_env M sst) x = false.

Definition is_preemptible (M: Model) (sst: SchedState M)
           (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env M sst) j = Some x ->
  forall c: Core_info, ci_job c = Some j ->                     
                      not_non_preemptible x = true \/
                      just_scheduled c = true.

Definition is_preemptible_gen (M: Model) (sst: SchedState M)
           (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env M sst) j = Some x ->
  forall c: Core_info, ci_job c = Some j ->                     
                      defacto_preemptible x = true \/
                      just_scheduled c = true.

Definition is_a_core (M: Model) (c: core_id) : Prop :=
  inList (model_cores M) c = true.

Definition is_a_cluster (M: Model) 
           (l: cluster_id) : Prop :=
  inList (model_clusters M) l = true.

Definition is_a_core_in_cluster (M: Model) 
           (c: core_id) (l: cluster_id) : Prop :=
  inList (model_cores M) c = true 
  /\ model_core2cluster M c = l.

Definition is_assigned_to_cluster (M: Model) (sst: SchedState M)
           (j: job_id) (l: cluster_id) : Prop :=
  exists jj: Job_info, findE (job_env M sst) j = Some jj
                       /\ designated_cluster jj = l.  

Definition is_executing_on_core (M: Model) (sst: SchedState M)
           (j: job_id) (c: core_id) : Prop :=
  currently_executing M sst c = Some j.

Definition is_idle (M: Model) (sst: SchedState M)
           (c: core_id) : Prop :=
  currently_executing M sst c = None.

Definition is_executing (M: Model) (sst: SchedState M)
           (j: job_id) : Prop := 
  executing (cluster_env M sst) (core_env M sst) j = true.

Definition is_pending (M: Model) (sst: SchedState M)
           (j: job_id) : Prop :=
  exists jj: Job_info,
    findE (job_env M sst) j = Some jj /\ pending jj = true.

Definition is_not_task_blocked_on_core (M: Model) (sst: SchedState M)
           (j: job_id) (c: core_id) : Prop :=
            job_not_task_blocked_on_core (core_env M sst)
                                         (cluster_env M sst)
                                         (job_env M sst) c j = true.

Definition is_task_blocked_on_core (M: Model) (sst: SchedState M)
           (j: job_id) (c: core_id) : Prop :=
            job_task_blocked_on_core (core_env M sst)
                                     (cluster_env M sst)
                                     (job_env M sst) c j = true.

Definition is_nominally_runnable_on_core (M: Model) (sst: SchedState M)
           (j: job_id) (c: core_id) : Prop :=
  can_run_on (cluster_env M sst) (full_env M sst) j c = true.                                        
Definition is_runnable_on_core (M: Model) (sst: SchedState M)
           (j: job_id) (c: core_id) : Prop :=
  is_nominally_runnable_on_core M sst j c 
  /\ is_not_task_blocked_on_core M sst j c.                                                        
Definition is_runnable_in_cluster (M: Model) (sst: SchedState M)
           (j: job_id) (l: cluster_id) : Prop :=  
  exists c1: core_id, is_a_core_in_cluster M c1 l
                      /\ is_runnable_on_core M sst j c1.

Definition is_just_scheduled (M: Model) (sst: SchedState M)
           (c: core_id) : Prop :=
(*  is_executing_on_core M sst j c /\ *)
  exists ci, Some ci = findE (core_env M sst) c /\
             just_scheduled ci = true.



Definition Slice (M: Model) (arv: Arrival_seq) : Type :=
  SliceP SchedStateUpdate M arv.

Definition SliceTrace (M: Model) (arv: Arrival_seq) :
  list (Slice M arv) -> Prop :=
  SliceTraceP SchedStateUpdate MODEL_init_task_policy M arv.


(**********************************************************************)

(** Scheduler correctness *)

(* In the scheduler state sst, j1 has higher priority than j2. j1 and
   j2 are actually identifiers, and they are associated to
   (incomplete) jobs in the job environment of sst. The scheduling
   policy is specified in the model M. *)
Definition HEqPrior (M: Model) (sst: SchedState M) (c: cluster_id)
           (j1 j2: job_id) : Prop :=
  let fenv := full_env M sst in
  let m1 := findE fenv j1 in
  let m2 := findE fenv j2 in
  forall (fi1 fi2: FInfo), (m1 = Some fi1) -> (m2 = Some fi2) ->
              base_DPrior_HEqB (model_task_pol M) c (j1, fi1) (j2, fi2) = true.
  
(* At the end of the scheduling cycle, every scheduled job is pending,
   runnable w.r.t to the cluster it is scheduled on, it is neither
   blocked nor task-blocked *)
Definition SchedState_safe (M: Model) (sst: SchedState M) : Prop :=
  forall c: core_id, is_a_core M c ->
  forall j: job_id, is_executing_on_core M sst j c ->
            is_pending M sst j     
            /\ is_runnable_on_core M sst j c  
            /\ is_not_blocked M sst j.

(* The scheduler cycle-end state is correct from the point of view of
   scheduling: each scheduled job, if preemptible, has higher priority
   than all the ready jobs which are runnable in the same cluster and
   are not running. This is expressed in a contraposed form: if a job
   is ready and runnable in the cluster, it is not blocked, and it has
   higher priority than the given, preemptible one, then it is
   executing.  Notice that by our definitions every job is instantly
   preemptible at the start of its execution. *)
Definition SchedState_correct (M: Model) (sst: SchedState M) : Prop :=
  forall l: cluster_id, is_a_cluster M l ->
  forall c: core_id, is_a_core_in_cluster M c l ->                       
  forall j1: job_id, is_executing_on_core M sst j1 c ->
             is_preemptible M sst j1 ->          
    forall j2: job_id,
      is_runnable_on_core M sst j2 c ->          
      is_not_strongly_blocked M sst j2 ->
      HEqPrior M sst l j2 j1 ->
      is_executing M sst j2.

(* Weak work conservation property, that needs to hold for the
   cycle-end state: if no job is scheduled on a core (i.e. the core is
   idle), then all the jobs that are nominally runnable on that core
   must be blocked, or task_blocked. *)
Definition SchedState_wconserv (M: Model) (sst: SchedState M) : Prop :=
  forall c: core_id, is_a_core M c ->
                     is_idle M sst c ->
  forall j: job_id, is_pending M sst j -> 
                    is_nominally_runnable_on_core M sst j c ->
                    is_strongly_blocked M sst j 
                    \/ is_task_blocked_on_core M sst c j 
                    \/ is_executing M sst j.

(* The correctness statement for the scheduler: every scheduler state
   in the trace is correct and weakly work conserving. This definition
   should be provable as a theorem. Since the cycle-end state of the
   scheduler is preserved through the slice, it suffices to consider
   each cycle-end state. On the other hand, during the scheduling
   process, the state might well break the invariant. *)
Definition Correctness (M: Model) (arv: Arrival_seq)
           (sls: list (Slice M arv))
           (p: SliceTrace M arv sls) : Prop :=
  forall sl: Slice M arv, In sl sls ->
                          let sst := slice_sched_state _ M arv sl in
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



*)

