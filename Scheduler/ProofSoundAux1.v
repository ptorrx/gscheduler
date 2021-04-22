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
Require Import FuncSpecAlt.
Require Import FuncSpecTop.
Require Import Traces.
Require Import Soundness.

Import ListNotations.

Definition buildSchedule_one_W (M: Model) (l: cluster_id) (j: job_id)
           (sst: SchedState M) : RS (SchedState M) :=
  match sst with
  | SST _ tenv env cenv renv lenv tmod =>
    let t := tmm_SchedTime tmod
    in let TP := model_task_pol M
    in let LP := model_lock_protocol M              
    in Bind (buildSchedule_one TP LP tenv lenv t l j (env, cenv, renv))
            (fun x => let y := fst x
                      in Ret (SST M tenv (fst y) (snd y) (snd x) lenv tmod))
  end.        
  
Fixpoint buildSchedule_2_W (M: Model) (l: cluster_id) (js: list job_id)
         (sst: SchedState M) : RS (SchedState M) :=
  match sst with
  | SST _ tenv env cenv renv lenv tmod =>
    let t := tmm_SchedTime tmod
    in let TP := model_task_pol M 
    in let LP := model_lock_protocol M               
    in match js with
    (* no more jobs to be scheduled *)
    | nil => Ret sst
    (* next trying to schedule i *)         
    | j :: js1 => Bind (buildSchedule_one_W M l j sst)
                       (buildSchedule_2_W M l js1)
  end end.                               

(*       in buildSchedule_2 TP LP tenv lenv t l js (env, cenv, renv) end.  *)                        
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

(**********************************************)

Definition SchedState_correct_step_jobD (M: Model)
           (sstS sstE: SchedState M) (l: cluster_id)
           (jbs: list job_id) (j1: job_id) : Prop :=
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

Definition SchedState_correct_step_jobC (M: Model)
           (sst: SchedState M) (l: cluster_id)
           (jbs: list job_id) (j1: job_id) : Prop :=
     forall c: core_id, is_a_core_in_cluster M c l -> 
                is_preemptible M sst j1 ->          
                is_executing_on_core M sst j1 c -> 
        forall j2: job_id,
          (*   is_pending M sstS j2 ->  *)
        inList jbs j2 = true ->   
        is_runnable_on_core M sst j2 c ->          
        is_not_strongly_blocked M sst j2 ->
        HrPrior M sst l j2 j1 ->
        is_executing M sst j2.

Definition SchedState_correct_step_clusterC (M: Model)
           (sst: SchedState M) (l: cluster_id)
           (jbs: list job_id) : Prop :=
  forall j1: job_id,
        inList jbs j1 = true ->
        SchedState_correct_step_jobC M sst l jbs j1.     

(******************)

Lemma SM_gen_schedule_Correct_job_oneD M :
  forall sst1 sst2 l jsL j,
       model_algorithm M = V2 ->
       SchedState_correct_step_clusterC M sst1 l jsL -> 
       OK _ sst2 = buildSchedule_one_W M l j sst1 -> 
       SchedState_correct_step_jobD M sst1 sst2 l jsL j.
Admitted.

Lemma SM_gen_schedule_Correct_job_one_wkC M :
  forall sst1 sst2 l jsL j,
       model_algorithm M = V2 ->
       SchedState_correct_step_clusterC M sst1 l jsL -> 
       OK _ sst2 = buildSchedule_one_W M l j sst1 -> 
       SchedState_correct_step_clusterC M sst2 l jsL /\
       SchedState_correct_step_jobC M sst2 l jsL j.
Proof.
  unfold SchedState_correct_step_clusterC.
  unfold buildSchedule_one_W.
(*  unfold buildSchedule_one. *)
  intros.
  remember sst1 as sst1a.
  destruct sst1.
  rewrite Heqsst1a in H1.
  unfold buildSchedule_one in H1.

  remember (findE (mkFEnv task_env (fst (fst (job_env, core_env, res_env)))) j)
    as mj1.
  destruct mj1.
  2: {
        simpl in H1.
        inversion H1.
  }

  remember (locks_assign (model_task_pol M) (model_lock_protocol M) task_env
            (fst (fst (job_env, core_env, res_env)))
            (snd (job_env, core_env, res_env)) j (JInf f)
            (tmm_SchedTime time_mod)) as LA_comp.
  destruct LA_comp.
  2: {
        simpl in H1.
        inversion H1.
  }   
 
  destruct a; unfold locks_assign in HeqLA_comp; simpl in HeqLA_comp.
  2: {
     remember (update_res_envM res_env j (tmm_SchedTime time_mod)
                            (map fst (missing_locks (JInf f)))) as URS_comp.
     destruct URS_comp.
     - destruct a.
       + remember (lp_protocol_post (model_lock_protocol M)
                            (map_update_lock_info job_env r) j) as LPP_comp.
         destruct LPP_comp.
         * inversion HeqLA_comp. 
         * inversion HeqLA_comp.
       + simpl in H1.
         inversion H1; subst.
         clear H1 HeqLA_comp.
         split; intros.
         eapply H0; eauto.
       (* need to use the fact that j is lower priority than lowest in jsL *)
       admit.

     - remember (Ret (job_env, core_env, res_env)) as Out_comp.
       destruct Out_comp; simpl in H1.

       + inversion H1; subst; clear H1.
         inversion HeqLA_comp.  
       + inversion H1.          

  }
  
  1: {
     remember (update_res_envM res_env j (tmm_SchedTime time_mod)
                            (map fst (missing_locks (JInf f)))) as URS_comp.
     destruct URS_comp.
     
     - destruct a.
       + remember (lp_protocol_post (model_lock_protocol M)
                            (map_update_lock_info job_env r) j) as LPP_comp.
         destruct LPP_comp.
         * inversion HeqLA_comp; subst.
            
           remember (preempt_strongly_blocked
                 (updateE (map_update_lock_info job_env r) j j0)
                 (snd (fst (job_env, core_env, res_env))) r) as PB_comp.
           destruct PB_comp.
           simpl in H1.

           {- remember (executing cluster_env core_env j) as EX_comp.
              destruct EX_comp; simpl in H1.

              {+ inversion H1; subst.
                 split; intros.
                 {* eapply H0; eauto. }
                 {*        
       (* need to use the fact that j is lower priority than lowest in jsL *)
                    admit. }
              }
              {+ remember (base_core_assign_CO (model_task_pol M)
                                               (model_lock_protocol M)
                      task_env (updateE (map_update_lock_info job_env r) j j0)
                      cluster_env a r l j) as BC_comp.
                 destruct BC_comp; simpl in H1.
                 {* destruct a0; simpl in H1.
                    {- inversion H1; subst.
                       split; intros.
                       {+ 
                          (* hard case - j1 *)
                           admit.
                       }
                       {+ 
                          (* hard case - j *)
                           admit.
                       }
                    }   
                    {- inversion H1; subst.
                       split; intros.
                     
                       {+ eapply H0; eauto. }
                       {+ (* j is below jsL *)
                           admit.
                       }
                    }   
                 }
                 {- inversion H1. }
              }
           }

           {- remember (executing cluster_env core_env j) as EX_comp.
              destruct EX_comp; simpl in H1.

              {+ inversion H1. }
              {+ inversion H1. }
           }
         *  inversion HeqLA_comp.
       + inversion HeqLA_comp.
     - inversion HeqLA_comp.
Admitted.
       

Lemma SM_gen_schedule_Correct_job_oneC M :
  forall sst1 sst2 l jsL j,
       model_algorithm M = V2 ->
       SchedState_correct_step_clusterC M sst1 l jsL -> 
       OK _ sst2 = buildSchedule_one_W M l j sst1 -> 
       SchedState_correct_step_clusterC M sst2 l (jsL ++ [j]).
Proof.
Admitted.     
(*  unfold SchedState_correct_step_clusterC.
  unfold buildSchedule_one_W.
*)

(**********************************************)  

Lemma SM_gen_schedule_Correct_jobs M :
  model_algorithm M = V2 ->
  forall l jsR jsL sst2 sst1,
       SchedState_correct_step_clusterC M sst1 l jsL -> 
       OK _ sst2 = buildSchedule_2_W M l jsR sst1 -> 
       SchedState_correct_step_clusterC M sst2 l (jsL ++ jsR).
Proof.
  intro.
  induction jsR.
  
  unfold SchedState_correct_step_clusterC.
  intros. 
  simpl in H1.
  assert (jsL ++ [] = jsL) as K.
  { admit. }
  rewrite K in H2.
  specialize (H0 j1 H2).
  rewrite K.
  destruct sst1.  
  inversion H1; subst; auto.

  intros.
  simpl in H1.
  specialize (IHjsR (jsL ++ [a]) sst2).
  
  remember (buildSchedule_one_W M l a sst1) as BS_comp.
  destruct BS_comp.
  eapply SM_gen_schedule_Correct_job_oneC in H0; eauto.
  specialize (IHjsR a0 H0).
  simpl in H1.
  rewrite H1 in IHjsR.
  destruct sst1; simpl in *.
  specialize (IHjsR eq_refl).

  assert ((jsL ++ [a]) ++ jsR = jsL ++ a :: jsR) as K2.
  { admit. }
  rewrite K2 in IHjsR.
  auto.

  simpl in H1.
  destruct sst1; simpl in *.
  inversion H1.
Admitted.  
  
(*************************************)

Lemma SM_gen_schedule_Preserve_old M :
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



(************************************)
(************************************)

Definition SchedState_correct_step_jobA (M: Model)
           (sstS sstE: SchedState M) (l: cluster_id) (j1: job_id) : Prop :=
     forall c: core_id, is_a_core_in_cluster M c l -> 
                is_preemptible M sstS j1 ->          
                is_executing_on_core M sstE j1 c -> 
        forall j2: job_id,
          (*   is_pending M sstS j2 ->  *)
          (* inList jbs j2 = true ->  *)  
        is_runnable_on_core M sstS j2 c ->          
        is_not_strongly_blocked M sstS j2 ->
        HrPrior M sstS l j2 j1 ->
        is_executing M sstE j2.

Definition SchedState_correct_step_jobB (M: Model)
           (sst: SchedState M) (l: cluster_id) (j1: job_id) : Prop :=
     forall c: core_id, is_a_core_in_cluster M c l -> 
                is_preemptible M sst j1 ->          
                is_executing_on_core M sst j1 c -> 
        forall j2: job_id,
          (*   is_pending M sstS j2 ->  *)
          (* inList jbs j2 = true ->  *)  
        is_runnable_on_core M sst j2 c ->          
        is_not_strongly_blocked M sst j2 ->
        HrPrior M sst l j2 j1 ->
        is_executing M sst j2.

Definition SchedState_correct_step_clusterB (M: Model)
           (sst: SchedState M) (l: cluster_id)
           (jbs: list job_id) : Prop :=
  forall j1: job_id,
        inList jbs j1 = true ->
        SchedState_correct_step_jobB M sst l j1.     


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


(***************)

Lemma SM_gen_schedule_Preserve M :
  forall c j1 j2, {{{ fun sst => HrPrior M sst c j1 j2 }}}  
  SM_gen_schedule M  {{{ fun sst => HrPrior M sst c j1 j2 }}}.
Admitted.
  
Lemma SM_gen_schedule_Correct_old M :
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

Lemma SM_gen_schedule_Correct_job M :
  forall sst1 sst2 l j,
      model_algorithm M = V2 ->
       SchedState_correct_step_jobB M sst1 l j -> 
       OK _ sst2 = buildSchedule_one_W M l j sst1 -> 
       SchedState_correct_step_jobA M sst1 sst2 l j.
Proof.
  unfold SchedState_correct_step_jobA.
  unfold buildSchedule_one_W.
(*  unfold buildSchedule_one. *)
  intros.
  remember sst1 as sst1a.
  destruct sst1.
  rewrite Heqsst1a in H1.
  unfold buildSchedule_one in H1.
  
  remember (findE (mkFEnv task_env (fst (fst (job_env, core_env, res_env)))) j)
    as mj1.
  destruct mj1.
  2: {
        simpl in H1.
        inversion H1.
     }   

  remember (locks_assign (model_task_pol M) (model_lock_protocol M) task_env
            (fst (fst (job_env, core_env, res_env)))
            (snd (job_env, core_env, res_env)) j (JInf f)
            (tmm_SchedTime time_mod)) as LA_comp.
  destruct LA_comp.
  2: {
        simpl in H1.
        inversion H1.
     }   

  destruct a.
  2: {
     unfold locks_assign in HeqLA_comp.
     inversion HeqLA_comp; subst.
     remember (update_res_envM res_env j (tmm_SchedTime time_mod)
                               (map fst (missing_locks (JInf f)))) as URS_comp.
     destruct URS_comp.
     1: {
       destruct a.
       1: {
         remember (lp_protocol_post (model_lock_protocol M)
                                (map_update_lock_info job_env r) j) as LPP_comp.
         destruct LPP_comp.
         1: {
           inversion H9.
          } 
         inversion H9.
       }  
     simpl in H1.
     inversion H1; subst.  
     admit.
     }
   admit.  
  }
  admit.
Admitted.

Lemma SM_gen_schedule_Correct_coreB M :
  forall sst1 sst2 l jsL jsR,
(*    let TP := model_task_pol M
    in let LP := model_lock_protocol M                                 
    in let tenv := task_env M sstS
    in let env := job_env M sstS
    in let cenv := core_env M sstS
    in let renv := res_env M sstS
    in let lenv := cluster_env M sstS
    in let tm := time_mod M sstS                              
    in let t := tmm_SchedTime tm
    in let sstE := SST M tenv env1 cenv1 renv1 lenv tm
*)
(*    in let jbs := map fst env *)                      
      model_algorithm M = V2 ->
(*       is_a_cluster M l -> *)
(*       jsL ++ jsR = map fst env ->  *)
(*       (forall j, inList js j = true -> inList (map fst env) j = true) -> *)  
       SchedState_correct_step_clusterB M sst1 l jsL -> 
       OK _ sst2 = buildSchedule_2_W M l jsR sst1 -> 
       SchedState_correct_step_clusterB M sst2 l (jsL ++ jsR).
  unfold SchedState_correct_step_clusterB.
  intros.
  induction jsR.
  simpl in H1.
  assert (SchedState_correct_step_jobB M sst1 l j1) as K.
  { admit. }
  destruct sst1.
  inversion H1; subst; auto.

  simpl in H1.
  
Admitted.

(* double check
Print strongly_blocked.
*)

Lemma SM_gen_schedule_Correct_core M :
  forall l jsA,
    let TP := model_task_pol M
    in let LP := model_lock_protocol M                                 
    in model_algorithm M = V2 ->
       is_a_cluster M l ->
       forall jsL jsR, 
       jsL ++ jsR = jsA -> 
       forall sstS env1 cenv1 renv1,    
       let tenv := task_env M sstS
       in let env := job_env M sstS
       in let cenv := core_env M sstS
       in let renv := res_env M sstS
       in let lenv := cluster_env M sstS
       in let tm := time_mod M sstS                              
       in let t := tmm_SchedTime tm
       in let sstE := SST M tenv env1 cenv1 renv1 lenv tm
(*    in let jbs := map fst env *)                      
(*       (forall j, inList js j = true -> inList (map fst env) j = true) -> *)  
       in OK _ (env1, cenv1, renv1) = buildSchedule_2 TP LP tenv lenv t l
                                                  jsR (env, cenv, renv) -> 
           SchedState_correct_step_cluster M sstS sstE l jsL.
Proof.                                           
   unfold SchedState_correct_step_cluster.
   unfold buildSchedule_2.

   induction jsA.
   
   intros.
   assert (jsL = []) as K1.
   admit.
   assert (jsR = []) as K2.
   admit.
   inversion K1; subst.
   unfold SchedState_correct_step_job.
   intros.
   simpl in H7.
   inversion H7.

   intros A1 A2.
   specialize (IHjsA A1 A2).
   intros jsL jsR A3.
   destruct jsL.

   unfold SchedState_correct_step_job.
   intros.
   simpl in H3.
   inversion H3.

   simpl in A3.
   inversion A3; subst.

   specialize (IHjsA jsL jsR eq_refl).

   intros.
   
(*****************************************)   
   
   
   
   

   intros.
   
   
   
   induction jsR.
   
   simpl in H2.
   inversion H2; subst.
   unfold SchedState_correct_step_job.
   intros.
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
                                                  jsR (env, cenv, renv) -> 
           SchedState_correct_step_cluster M sstS sstE l jsL.
Proof.                                           
   unfold SchedState_correct_step_cluster.
   unfold buildSchedule_2.

   induction jsL.
   
   intros.
   simpl in H1.
   induction jsR.
   
   simpl in H2.
   inversion H2; subst.
   unfold SchedState_correct_step_job.
   intros.
   simpl in H6.
   inversion H6.

Admitted.   

(*   
   simpl in H2.
   destruct ls.
   
(* buildSchedule_one TP LP tenv lenv t l i
           (buildSchedule_2 TP LP tenv lenv t l jsR) env cenv renv *)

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
*)

(*
Lemma SM_gen_schedule_Correct_core1 M :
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
                                                   jsR (env, cenv, renv) -> 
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
*)

(*   
  unfold BuildScheduleC.
  rewrite AlgoAx.


  destruct sstS.
  simpl.

  
  unfold fold_leftRS.
  unfold buildSchedule_2.
Admitted.
*)  


(*

  
Lemma SM_gen_schedule_Correct_job_oneC M :
  forall sst1 sst2 l jsL j,
       model_algorithm M = V2 ->
       SchedState_correct_step_clusterC M sst1 l jsL -> 
       OK _ sst2 = buildSchedule_one_W M l j sst1 -> 
       SchedState_correct_step_clusterC M sst2 l (jsL ++ [j]).
Proof.
  unfold SchedState_correct_step_clusterC.
  unfold buildSchedule_one_W.
(*  unfold buildSchedule_one. *)
  intros.
  remember sst1 as sst1a.
  destruct sst1.
  rewrite Heqsst1a in H1.
  unfold buildSchedule_one in H1.

  remember (findE (mkFEnv task_env (fst (fst (job_env, core_env, res_env)))) j)
    as mj1.
  destruct mj1.
  2: {
        simpl in H1.
        inversion H1.
  }

  remember (locks_assign (model_task_pol M) (model_lock_protocol M) task_env
            (fst (fst (job_env, core_env, res_env)))
            (snd (job_env, core_env, res_env)) j (JInf f)
            (tmm_SchedTime time_mod)) as LA_comp.
  destruct LA_comp.
  2: {
        simpl in H1.
        inversion H1.
  }   

  assert (inList jsL j1 = true \/ j = j1) as K1. 
  { admit. }
  
  destruct a.
  2: {
     unfold locks_assign in HeqLA_comp.
     inversion HeqLA_comp; subst.
     remember (update_res_envM res_env j (tmm_SchedTime time_mod)
                            (map fst (missing_locks (JInf f)))) as URS_comp.
     destruct URS_comp.
     1: {
       destruct a.
       1: {
         remember (lp_protocol_post (model_lock_protocol M)
                            (map_update_lock_info job_env r) j) as LPP_comp.
         destruct LPP_comp.
         1: {
           inversion H4.
          } 
         inversion H4.
       }  
     simpl in H1.
     inversion H1; subst.  
     admit.
     }
   admit.  
  }
  admit.
Admitted.

*)
