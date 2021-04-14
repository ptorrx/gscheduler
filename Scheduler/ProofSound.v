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
Require Import Soundness.

Import ListNotations.

Definition SchedState_correct1 (M: Model) (sst: SchedState M) : Prop :=
     forall l: cluster_id, is_a_cluster M l ->
     forall c: core_id, is_a_core_in_cluster M c l ->                       
     forall j1: job_id,
                is_pending M sst j1 ->           
                is_executing_on_core M sst j1 c -> 
                is_preemptible M sst j1 ->          
        forall j2: job_id,
        is_pending M sst j2 ->         
        is_runnable_on_core M sst j2 c ->          
        is_not_strongly_blocked M sst j2 ->
        HrPrior M sst l j2 j1 ->
        is_executing M sst j2.

Definition SchedState_correct_step (M: Model)
           (sstS sstE: SchedState M) : Prop :=
     forall l: cluster_id, is_a_cluster M l ->
     forall c: core_id, is_a_core_in_cluster M c l -> 
     forall j1: job_id,
                is_preemptible M sstS j1 ->          
                is_executing_on_core M sstE j1 c -> 
        forall j2: job_id,
        is_pending M sstS j2 ->         
        is_runnable_on_core M sstS j2 c ->          
        is_not_strongly_blocked M sstS j2 ->
        HrPrior M sstS l j2 j1 ->
        is_executing M sstE j2.

(*
Definition SchedState_correct_step_cluster (M: Model)
           (sstS sstE: SchedState M) (l: cluster_id) : Prop :=
     forall c: core_id, is_a_core_in_cluster M c l -> 
     forall j1: job_id,
                is_preemptible M sstS j1 ->          
                is_executing_on_core M sstE j1 c -> 
        forall j2: job_id,
        is_pending M sstS j2 ->         
        is_runnable_on_core M sstS j2 c ->          
        is_not_strongly_blocked M sstS j2 ->
        HrPrior M sstS l j2 j1 ->
        is_executing M sstE j2.
*)

Definition SchedState_correct_step_job (M: Model)
           (sstS sstE: SchedState M) (l: cluster_id) (j1: job_id)
           (jbs: list job_id): Prop :=
     forall c: core_id, is_a_core_in_cluster M c l -> 
                is_preemptible M sstS j1 ->          
                is_executing_on_core M sstE j1 c -> 
        forall j2: job_id,
          (*   is_pending M sstS j2 ->  *)
        inList jbs j2 = true ->    
        is_runnable_on_core M sstS j2 c ->          
        is_not_strongly_blocked M sstS j2 ->
        HrPrior M sstS l j2 j1 ->
        is_executing M sstE j2.

Definition SchedState_correct_step_cluster (M: Model)
           (sstS sstE: SchedState M) (l: cluster_id)
           (jbs: list job_id) : Prop :=
     forall j1: job_id,
        SchedState_correct_step_job M sstS sstE l j1 jbs.     


Definition SchedState_correct_step_core (M: Model)
           (sstS sstE: SchedState M) (l: cluster_id) (c: core_id) : Prop :=
     forall j1: job_id,
                is_preemptible M sstS j1 ->          
                is_executing_on_core M sstE j1 c -> 
        forall j2: job_id,
        is_pending M sstS j2 ->         
        is_runnable_on_core M sstS j2 c ->          
        is_not_strongly_blocked M sstS j2 ->
        HrPrior M sstS l j2 j1 ->
        is_executing M sstE j2.


(* x7 *)
Lemma H_abs1 : forall M tenv env cenv renv lenv tm0,
    let sst0 := SST M tenv env cenv renv lenv tm0
    in SchedState_correct1 M sst0 ->
       forall tm1,
         let sst1 := SST M tenv env cenv renv lenv tm1 
         in SchedState_correct1 M sst1.
  unfold SchedState_correct1.
  unfold is_executing.
  unfold executing.
  intros.
  simpl in *.
  specialize (H l H0 c H1 j1 H2 H3 H4 j2 H5 H6 H7).
  auto.
Qed.  

Require Import FunctionalExtensionality.

Lemma Hoare_assoc (M: Model) : forall P Q (m1 m2 m3: SM0 M),
    {{{ P }}} m1 >> (m2 >> m3) {{{ Q }}} =
    {{{ P }}} m1 >> m2 >> m3 {{{ Q }}}.
  unfold HoareTriple.
  intros.
  rewrite Seq_assoc; auto.
Qed.  
  
Lemma TM_update_activation_time_H_pres (M: Model) :
  {{{ SchedState_correct1 M }}} TM_update_activation_time M
                            {{{ SchedState_correct1 M }}}.
  unfold HoareTriple. 
  intros.  
  remember (TM_update_activation_time M s) as k1.
  destruct k1.
  unfold TM_update_activation_time in Heqk1.
  destruct s; simpl in *.
  destruct time_mod; simpl in *.
  unfold Ret0 in Heqk1.
  inversion Heqk1; subst.
  eapply H_abs1; eauto.
  auto.
Qed.    

Lemma TM_update_time_H_pres (M: Model) (t: time) :
  {{{ SchedState_correct1 M }}} TM_update_time M t
                            {{{ SchedState_correct1 M }}}.
  unfold HoareTriple. 
  intros.  
  remember (TM_update_time M t s) as k1.
  destruct k1.
  unfold TM_update_time in Heqk1.
  destruct s; simpl in *.
  destruct time_mod; simpl in *.
  unfold Ret0 in Heqk1.
  inversion Heqk1; subst.
  eapply H_abs1; eauto.
  auto.
Qed.    

Parameter AlgoAx : forall M: Model, model_algorithm M = V2.

Lemma H_StateUpdatePreserve (M: Model) (MD: ModelData) (d: time) :
  {{{ SchedState_correct1 M }}}
  SchedStateUpdate M MD d
  {{{ SchedState_correct1 M }}}.
  unfold SchedStateUpdate.
  unfold Arrival_Manager.
(*  repeat (rewrite <- Hoare_assoc). *)
  
(*  rewrite Seq_assoc. *)
  eapply Hoare_seq_comp.
  
  2: { eapply TM_update_activation_time_H_pres. }

  repeat (rewrite Seq_assoc). 
  eapply Hoare_seq_comp.

  eapply TM_update_time_H_pres.

  repeat (rewrite <- Seq_assoc). 
  eapply Hoare_seq_comp.

  eapply Hoare_seq_comp.
  
Admitted.

Lemma SM_gen_schedule_Preserve M :
  forall c j1 j2, {{{ fun sst => HrPrior M sst c j1 j2 }}}  
  SM_gen_schedule M  {{{ fun sst => HrPrior M sst c j1 j2 }}}.
Admitted.
  
Lemma SM_gen_schedule_Correct M :
  forall sstS sstE, OK _ (tt, sstE) = SM_gen_schedule M sstS -> 
                               SchedState_correct_step M sstS sstE.
  unfold SM_gen_schedule.
  unfold BuildSchedule.
  remember (SortedClusters (lp_cluster_pol (model_lock_protocol M))) as fls.

  intros.
  remember sstS as sstS1.
  destruct sstS1.

  remember (fls cluster_env) as ls.
  induction ls.
  
  simpl in *.
  inversion H; subst.
  unfold SchedState_correct_step.
  intros.
  assert (~ is_a_cluster M l) as L1.
  admit.
  intuition.

  simpl in *.
  eapply IHls.
  admit.
Admitted.  

Lemma SM_gen_schedule_Correct_core M :
  forall sstS l env1 cenv1 renv1 jsL jsR,
    let TP := model_task_pol M
    in let LP := model_lock_protocol M                                 
    in let tenv := task_env M sstS
    in let env := job_env M sstS
    in let cenv := core_env M sstS
    in let renv := res_env M sstS
    in let lenv := cluster_env M sstS
    in let tm := time_mod M sstS                              
    in let t := tmm_SchedTime tm
    in let sstE := SST M tenv env1 cenv1 renv1 lenv tm
(*    in let jbs := map fst env *)                      
    in model_algorithm M = V2 ->
       is_a_cluster M l ->
       jsL ++ jsR = map fst env -> 
(*       (forall j, inList js j = true -> inList (map fst env) j = true) -> *)  
           OK _ (env1, cenv1, renv1) = buildSchedule_2 TP LP tenv lenv t l
                                                     jsR env cenv renv -> 
           SchedState_correct_step_cluster M sstS sstE l jsL.
Proof.                                           
   unfold SchedState_correct_step_cluster.
   unfold buildSchedule_2.

 buildSchedule_one TP LP tenv lenv t l i
           (buildSchedule_2 TP LP tenv lenv t l jsR) env cenv renv

   intros.
   generalize (map fst (job_env M sstS)).
   
   induction js; intros.
   
   inversion H1; subst.
   unfold is_pending in H5.
   destruct H5.
   destruct H5.
   assert ([] = job_env M sstS) as K1.
   admit.
   rewrite <- K1 in H6.
   simpl in H6.
   inversion H6.   
Admitted.



Lemma SM_gen_schedule_Correct_core M :
  forall sstS l env1 cenv1 renv1 jsL jsR,
    let TP := model_task_pol M
    in let LP := model_lock_protocol M                                 
    in let tenv := task_env M sstS
    in let env := job_env M sstS
    in let cenv := core_env M sstS
    in let renv := res_env M sstS
    in let lenv := cluster_env M sstS
    in let tm := time_mod M sstS                              
    in let t := tmm_SchedTime tm
    in let sstE := SST M tenv env1 cenv1 renv1 lenv tm
(*    in let jbs := map fst env *)                      
    in model_algorithm M = V2 ->
       is_a_cluster M l ->
       jsL ++ jsR = map fst env -> 
(*       (forall j, inList js j = true -> inList (map fst env) j = true) -> *)  
           OK _ (env1, cenv1, renv1) = buildSchedule_2 TP LP tenv lenv t l
                                                     jsR env cenv renv -> 
                          SchedState_correct_step_cluster M sstS sstE l jsL.
   unfold SchedState_correct_step_cluster.
   unfold buildSchedule_2.
   intros.
   generalize (map fst (job_env M sstS)).
   
   induction js; intros.
   
   inversion H1; subst.
   unfold is_pending in H5.
   destruct H5.
   destruct H5.
   assert ([] = job_env M sstS) as K1.
   admit.
   rewrite <- K1 in H6.
   simpl in H6.
   inversion H6.   
Admitted.


(*   
  unfold BuildScheduleC.
  rewrite AlgoAx.


  destruct sstS.
  simpl.

  
  unfold fold_leftRS.
  unfold buildSchedule_2.
Admitted.
*)  


Lemma StateUpdatePreserve_basic (M: Model)
      (sstA sstB: SchedState M) (MD: ModelData) (d: time) :
  OK1 sstB = SchedStateUpdate M MD d sstA ->
  SchedState_correct1 M sstA -> 
  SchedState_correct1 M sstB.
Proof.
  intros.
  eapply (H_StateUpdatePreserve M MD d) in H0.
  rewrite <- H in H0; simpl.
  eauto.
Qed.  

(*
  remember sstA as sst1. 
  destruct sstA as [tenv1 jenv1 cenv1 renv1 lenv1 t_mod1 mod10].
  rewrite Heqsst1 in H at 1.
  simpl in *.
  remember mod10 as mod1.
  destruct mod10 as [mod_lenv mod_tenv mod_renv march mact msch mlprot mbal].
  rewrite Heqmod1 in H at 1.
  remember md as md0.
  destruct md as [jarv larv carv].
  rewrite Heqmd0 in H.
  unfold SchedStateUpdate in H.
Admitted.
*)    

Lemma StateUpdatePreserve_main (M: Model) : forall mf1 mf2,
      OK _ mf2 = ModelFrameUpdate M mf1 ->
      SchedState_correct1 M (sched_state M mf1) ->
      SchedState_correct1 M (sched_state M mf2).
  unfold ModelFrameUpdate.
  intros mf10 mf20 H H0. 
  remember mf10 as mf1.
  destruct mf10 as [m_dt10 sch_st10 s_t1].
  remember sch_st10 as sch_st1.
  destruct sch_st10 as [tenv1 jenv1 cenv1 renv1 lenv1 t_mod1].
(*  remember M as M1.
  destruct M as [mod_lenv mod_tenv mod_renv march mact msch mlprot mbal].
*)
  remember mf20 as mf2.
  destruct mf20 as [m_dt2 sch_st20 s_t2].
  remember sch_st20 as sch_st2.
  destruct sch_st20 as [tenv2 jenv2 cenv2 renv2 lenv2 t_mod2].
   
  rewrite Heqmf1 in H.
  rewrite Heqsch_st1 in H.
  simpl in *.
(*  rewrite HeqM1 in H. *)
  rewrite Heqmf2 in H.
  rewrite Heqmf2.
  simpl in *.
  rewrite Heqmf1 in H0.
  simpl in *.

  remember m_dt10 as m_dt1.
  destruct m_dt10.

  revert dependent M.
  intro M.
  
  remember M as M1.
  destruct M as [mod_lenv mod_tenv mod_renv march mact msch mlprot mbal].
  rewrite HeqM1.
  
  intros.
  rewrite <- Heqsch_st1 in H.

  remember (SchedStateUpdate
          {|
          model_cluster_env := mod_lenv;
          model_task_env := mod_tenv;
          model_resource_env := mod_renv;
          model_arch := march;
          model_activation_pol := mact;
          model_scheduling_pol := msch;
          model_lock_protocol := mlprot;
          model_load_balancing_pol := mbal |} m_dt1 s_t1 sch_st1) as mb_sch_st.

(*  
  revert dependent M1.
  remember (SchedStateUpdate M1 m_dt1 s_t1 sch_st1) as mb_sch_st.
  subst M1.
*)
(*  remember (SchedStateUpdate m_dt1 sch_st1) as mb_sch_st. *)
  destruct mb_sch_st.
  destruct a.
  2: { inversion H. }
  inversion H.
  rewrite H4 in *.
  rewrite <- H3 in *.

  eapply StateUpdatePreserve_basic; eauto.
  unfold OK1.
  destruct u.
  exact Heqmb_sch_st.
Qed.
  
 
Lemma StateUpdatePreserve (M: Model) (arv: Arrival_seq)
        (sl: Slice M arv) :
    SchedState_correct1 M (sched_state M (slice_start M arv sl)) ->
    forall mf,
      slice_complete M arv sl = OK _ mf ->
      SchedState_correct1 M (sched_state M mf).
  intros.
  unfold slice_complete in H0.
  unfold EndSliceModelFrame in H0; simpl.

  eapply StateUpdatePreserve_main; eauto.
Qed.  


Lemma Correct1 (M: Model) (arv: Arrival_seq)
           (sls: list (Slice M arv))
           (p: SliceTrace M arv sls) :
  forall sl: Slice M arv, In sl sls ->
                          let sst := slice_sched_state M arv sl in
                          SchedState_correct1 M sst.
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

  eapply StateUpdatePreserve with (sl:=sl1).
  eapply IHp.
  intuition.
  auto.
Qed.  


(* 

  H : OK1 {| model_data := m_dt2; sched_state := sch_st2; SliceTime := s_t2 |} =
      match
        SchedStateUpdate (task_pol msch) (job_pol msch) mlprot
          (arch_core_list march) (map fst mod_renv)
          (State.SchedTime
             {|
             task_env := tenv1;
             job_env := jenv1;
             core_env := cenv1;
             res_env := renv1;
             cluster_env := lenv1;
             time_mod := t_mod1;
             model := {|
                      model_cluster_env := mod_lenv;
                      model_task_env := mod_tenv;
                      model_resource_env := mod_renv;
                      model_arch := march;
                      model_activation_pol := mact;
                      model_scheduling_pol := msch;
                      model_lock_protocol := mlprot;
                      model_load_balancing_pol := mbal |} |} +
           State.NextAct
             {|
             task_env := tenv1;
             job_env := jenv1;
             core_env := cenv1;
             res_env := renv1;
             cluster_env := lenv1;
             time_mod := t_mod1;
             model := {|
                      model_cluster_env := mod_lenv;
                      model_task_env := mod_tenv;
                      model_resource_env := mod_renv;
                      model_arch := march;
                      model_activation_pol := mact;
                      model_scheduling_pol := msch;
                      model_lock_protocol := mlprot;
                      model_load_balancing_pol := mbal |} |}) job_arrivals
          res_int_arrivals act_arrivals
          {|
          task_env := tenv1;
          job_env := jenv1;
          core_env := cenv1;
          res_env := renv1;
          cluster_env := lenv1;
          time_mod := t_mod1;
          model := {|
                   model_cluster_env := mod_lenv;
                   model_task_env := mod_tenv;
                   model_resource_env := mod_renv;
                   model_arch := march;
                   model_activation_pol := mact;
                   model_scheduling_pol := msch;
                   model_lock_protocol := mlprot;
                   model_load_balancing_pol := mbal |} |}
      with
      | OK _ _ _ scs =>
          OK1
            {|
            model_data := {|
                          job_arrivals := [];
                          res_int_arrivals := [];
                          act_arrivals := [] |};
            sched_state := scs;
            SliceTime := 0 |}
      | Error _ _ _ => Error ModelFrame unit None
      end
  H0 : SchedState_correct1 sch_st1
  ============================
  SchedState_correct1 sch_st2
  
  
  rename model into mod1.
  remember mod1 as mod2.
  destruct mod1.
  rewrite Heqmod2 in H.
  unfold SchedStateUpdate_main in H.
  simpl in *.
  rename model_data into mdt1.
  remember mdt1 as mdt2.
  destruct mdt1.
  rewrite Heqmdt2 in H; simpl.
  simpl in H.
  destruct mf2.
  simpl in *.
  rename sched_state into sch_st3.
  
  
Lemma StateUpdatePreserve_main1 (M: Model) :
 
  destruct sched_state.
  simpl in *.
  remember M as M1.
  destruct M.
  rewrite HeqM1 in H0; simpl.
  remember mf1 as mf01.
  destruct mf1.
  rewrite Heqmf01 in H; simpl.
  
  rewrite Heqsch_st1 in H; simpl.
  simpl in H.
  
  remember mf2 as mf02.
  destruct mf2.
  rewrite Heqmf02 in H.
  simpl in *.
  
Admitted.
 *)

(*
  destruct sl; simpl.
  destruct slice_start. 
  simpl in *.

    
  
  unfold ModelFrameUpdate in H0; simpl.
  unfold ModelFrameUpdate in H0; simpl.
(*  destruct rf3. *)
  2: { inversion H0. }
  inversion H0; subst.
  simpl in *.

  eapply BuildSlicePreserve in b.
  rewrite b in H.
  eapply StateUpdatePreserve_main.
  eauto.
  auto.
Qed.  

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

  eapply StateUpdatePreserve with (sl:=sl1).
  eapply IHp.
  intuition.
  auto.
Qed.  
  


Lemma BuildSlicePreserve (arv: Arrival_seq)
        (n: duration) (mf1 mf2: ModelFrame) :
      BuildSlice arv n mf1 mf2 ->
      sched_state mf1 = sched_state mf2.
  intros.
  induction X; auto.
  rewrite e4; simpl.
  auto.
Qed.  

Lemma StateUpdatePreserve_main (M: Model) : forall mf1 mf2, 
      OK1 mf2 = ModelFrameUpdate M mf1 ->
      SchedState_correct1 M (sched_state mf1) ->
      SchedState_correct1 M (sched_state mf2).
  unfold ModelFrameUpdate; simpl.
  intros.
  remember M as M1.
  destruct M.
  rewrite HeqM1 in H; simpl.
  remember mf1 as mf0.
  destruct mf1.
  rewrite Heqmf0 in H; simpl.
Admitted.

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

  eapply BuildSlicePreserve in b.
  rewrite b in H.
  eapply StateUpdatePreserve_main.
  eauto.
  auto.
Qed.  
     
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

  eapply StateUpdatePreserve with (sl:=sl1).
  eapply IHp.
  intuition.
  auto.
Qed.  
  
(*  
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
*) 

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
