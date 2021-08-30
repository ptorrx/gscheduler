Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

(*

Require Import AuxLib.
Require Import ArrivalData.
Require Import DataStruct.
Require Import DataLib.
Require Import State.
Require Import SchedAuxLib.
Require Import SchedLib.
Require Import FuncSpec.
Require Import FuncSpecAlt.

Import ListNotations.


(**********************************************************************)

(* build the generic schedule: order the jobs by priority, then build
   the schedule and update the environments (jobs, cores and
   resources) *)
Definition BuildScheduleC (TP: TPSpec) (LP: LockProtocol) (A: Algo)
           (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id) 
           (env: JEnv)
           (cenv: CEnv) (renv: REnv) :
  RS (JEnv * CEnv * REnv) :=
  (* order jobs by priority *)
  let fenv := SortedFEnv TP LP tenv env renv lenv l 
  in let env := fst (destFEnv fenv)  
  in let ls := map fst env
  (* build the schedule *)
     in match A with
     | V1 => buildSchedule_1 TP LP tenv lenv t l ls env cenv renv
     | V2 => buildSchedule_2_top TP LP tenv lenv t l ls (env, cenv, renv)
     | V3 => buildSchedule_3 TP LP tenv lenv t l ls env cenv renv
     | V4 => buildSchedule_4 TP LP tenv lenv t l ls env cenv renv
     | V5 => buildSchedule_5 TP LP tenv lenv t l ls env cenv renv      
     end.

     
Definition BuildSchedule (TP: TPSpec) (LP: LockProtocol) (A: Algo) 
           (tenv: TEnv) (lenv: LEnv) (t: time) 
           (env: JEnv)
           (cenv: CEnv) (renv: REnv) :
  RS (JEnv * CEnv * REnv) :=
  let ls := SortedClusters (lp_cluster_pol LP) lenv
  in fold_leftRS (fun x y => BuildScheduleC TP LP A tenv lenv t y
                                          (fst (fst x)) (snd (fst x)) (snd x))
               ls (env, cenv, renv).                         

(* apply generic scheduling to the scheduler state *)
Definition SM_gen_schedule (M: Model) (*TP: TPSpec) (LP: LockProtocol*) :
  SM0 M :=
  fun sst => let TP := model_task_pol M
             in let LP := model_lock_protocol M
             in let A := model_algorithm M                                  
     in match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               let pp := BuildSchedule TP LP A x1 x5 (tmm_SchedTime x6)
                                       x2 x3 x4 in
               match pp with
               | OK _ (jenv1, cenv1, renv1) =>  
                 Ret0 M (SST M x1 jenv1 cenv1 renv1 x5 x6)
               | _ => ErrorN
               end end. 


(********************************************************************)

Definition Arrival_Manager (M: Model) (MD: ModelData)
           (t: time) : SM0 M :=
  (TM_update_time M t)
    >> (AM_add_new_jobs M MD)
    >> (AM_add_preempt_secs M MD).

Definition Lock_Manager (M: Model) (MD: ModelData) : SM0 M :=
  LM_add_lock_reqs M MD
  >> QM_update_core_service M MD                   
  >> LM_release_locks M MD.

Definition TDMA_Manager (M: Model) : SM0 M :=  
  AM_update_task_rem_budget M
  >> AM_switch_act_tasks M.

Definition RR_Manager (M: Model) : SM0 M :=  
  QM_update_rem_budget M
  >> QM_preempt_out_of_budget M.

Definition SchedStateUpdate (MM: Model) (MD: ModelData) (t: time) :
  SM0 MM :=
  Arrival_Manager MM MD t
  >> Lock_Manager MM MD
  >> TDMA_Manager MM
  >> RR_Manager MM
  >> QM_update_service MM
  >> QM_preempt_completed MM
  >> QM_delete_completed MM
  >> QM_update_job_priorities MM
  >> LM_update_lock_info MM
  >> LM_lock_prot_update MM
  >> SM_gen_schedule MM
  >> SM_priority_switch MM
  >> TM_update_activation_time MM.

Definition SchedStateUpdate_FP (MM: Model) (MD: ModelData) (t: time) :
  SM0 MM :=
  TM_update_time MM t
  >> AM_add_new_jobs MM MD
  >> QM_update_core_service MM MD  
  >> QM_update_service MM
  >> QM_preempt_completed MM
  >> QM_delete_completed MM
  >> QM_update_job_priorities MM
  >> SM_gen_schedule MM
  >> TM_update_activation_time MM.

*)
