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


Lemma StateUpdatePreserve_main (M: Model) : forall mf1 mf2, 
      OK1 mf2 = ModelFrameUpdate mf1 ->
      SchedState_correct1 M (sched_state mf1) ->
      SchedState_correct1 M (sched_state mf2).
  unfold ModelFrameUpdate.
  intros.
  remember M as M1.
  destruct M.
  rewrite HeqM1 in H0; simpl.
  remember mf1 as mf01.
  destruct mf1.
  rewrite Heqmf01 in H; simpl.
  
  rename sched_state into sch_st.
  remember sch_st as sch_st1.
  destruct sch_st.
  rewrite Heqsch_st1 in H; simpl.
  simpl in H.
  
  remember mf2 as mf02.
  destruct mf2.
  rewrite Heqmf02 in H.
  simpl in *.
  
Admitted.


Lemma StateUpdatePreserve (M: Model) (arv: Arrival_seq)
        (sl: Slice M arv) :
    SchedState_correct1 M (sched_state (slice_start M arv sl)) ->
    forall mf,
      slice_complete M arv sl = OK1 mf ->
      SchedState_correct1 M (sched_state mf).
  intros.
  unfold slice_complete in H0.
  unfold EndSliceModelFrame in H0; simpl.

  eapply StateUpdatePreserve_main; eauto.
Qed.  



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
