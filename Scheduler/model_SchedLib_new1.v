Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Require Import utils_BaseAux.
Require Import utils_EnvAux.
Require Import input_ArrivalData_new1.
Require Import model_DataStruct_new1.
Require Import model_Policies_new1.
Require Import model_DataLib_new1.
Require Import model_SchedAuxLib_new1.
(*
Require Import AuxLib.
Require Import ArrivalData.
Require Import DataStruct.
Require Import DataLib.
Require Import State.
Require Import SchedAuxLib.
*)

Import ListNotations.

(*********************************************************************)
(*********************************************************************)
(***** TIME-0 SCHEDULER INITIALISATION *******************************)

(* MODEL: initialize the model with a task scheduling policy, by
  updating the task environment. Only needed for the initialisation of
  the scheduler with task policies (FP, TDMA) and budget policies
  (TDMA, RR) *) 
(*
Definition gen_base_init (P: TaskPolicy) :
  State -> State :=
    let f := init_task_envs P         
    in let g := init_core_envs          
    in ST_tenv_UD f >c> ST_cenv_UD g.
       
Definition TDMA_base_init (P: TaskPolicy) :
  State -> State :=
    let F := gen_base_init P          
    in let h := TDMA_init_clus_envs P 
    in F >c> (ST_lenv_UD h).
       
Definition ST_base_init (M: Model) :
  State -> State := fun sst =>
    let TP := model_task_pol M
    in let P := comp_init_TaskPolicy M sst TP
    in match TP with
       | TDMA _ => TDMA_base_init P 
       | _ => gen_base_init P 
       end sst.                     
*)

(*
Definition MODEL_init_task_policy (M: Model) :
  State -> State :=
  fun sst =>
      let tp := comp_init_TaskPolicy M sst in
      let f := fun P => map_init_task_info (tp P) in         
      let g := fun P => map_init_core_info (tp P) in         
      let h := fun P => map_init_cluster_info (tp P) in         
      match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               SST M (f (task_pspec M sst) x1) x2 (g (task_pspec M sst) x3)
                   x4 (h (task_pspec M sst) x5) x6 end.    
*)

(****** POST-INITIALISATION, arrival phase ****************************)

(******* Time manager *********************************************)

(* updates the scheduler clock with the system-given one, and 
   the duration of the last slice *)
Definition TM_base_update (t: duration) (tm : TimeMod) : TimeMod :=
  match tm with
  | TM v1 v2 v3 => TM (v1 + t) t v3 end. 

Definition ST_TM_base_update IM (t: duration) 
           (sst: State) : State :=
  ST_tm_UD IM (TM_base_update t) sst.                           

(* the next activation time *)
(* Variable act_bound_pol : ModelData -> State -> RS duration. *)

(* updates the next activation time *)
Definition ST_TM_next_update IM (A: ActPol) (M: ModelData) 
  (sst: State) : State :=
  let tr := fun _ => TM_next_UD 
                       (fun _ => act_bound_pol A IM M sst) (ST_tm sst)
  in ST_tm_UD IM tr sst.                               

(*
Definition ST_TM_update' (M: Model) (t: duration) 
  (sst: State) : RS State :=
  let sst1 := ST_TM_base_update t sst
  in ST_TM_next_update M sst1.                             
 *)

(* t is the duration of the last slice *)
Definition ST_TM_update (MM: Model) (M: ModelData) (t: duration) :
  State -> State := fun st => 
  let IM := model_imms MM
  in let A := model_activation_pol MM                     
  in let st1 := ST_TM_base_update IM t st in ST_TM_next_update IM A M st1.                             

(******** JOB ARRIVAL ***************************************************)

(** Add new arrivals to the job environment *)

(* Initial update of the job environment, by adding the freshly
   initialised new arrivals *)
Definition add_new_jobs (M: Model) (MD: ModelData) :
  State -> RS State :=
  fun sst =>
  let P := model_scheduling_pol M
  in let IM := model_imms M
  in let tm := ST_tm sst
  in let arvs := md_job_arrivals MD
  in let F := update_jenv_with_new_jobs IM P tm arvs
  in ST_jenv_MUD _ IM F sst.

(*  
fun sst => let P := model_sched_pol M
        in let tenv := TE_task (ST_tenv sst)
        in let tm := ST_tm sst                              
        in ST_jenv_MUD _ (update_jenv_with_new_jobs P tenv
                                                  (model_core2affinity M)
                                                  (model_core2cluster M)
*)                                                

(*
Definition AM_add_new_jobs (MM: Model) (MD: ModelData)
  : State -> RS State :=
  let arvs := job_arrivals MD  
  in add_new_jobs MM arvs. 
*)

(*                                    
     in match sst with
             | SST x1 x2 x3 x4 x5 x6 =>
               update_jenv_with_new_jobs P
                                         (model_core2affinity M)
                                         (model_core2cluster M)
                                         (core_migr_pol
                                            (model_load_balancing_pol M) sst)
                                         (TM_time x6)
                                         arvs x2 end.


(* Initial update of the job environment, by adding the freshly
   initialised new arrivals *)
Definition IAM_add_new_jobs (M: Model) (arvs: arvs_type)
  (sst: State) : RS State :=
  let ff := add_new_jobs M arvs 
  in ST_jenv_MUD _ ff sst. 

Definition AM_add_new_jobs (MM: Model) (MD: ModelData)
  : State -> RS State :=
  let arvs := job_arrivals MD  
  in IAM_add_new_jobs MM arvs. 
*)

(***** Adding preemptive sections *************************************)

(* TO REINTEGRATE: 

(* add preemptive sections for cooperative preemption (coming from
   activation events) *)

Definition map_add_preempt_secs (M: Model)
           (acts: acts_type) (sst: State) :
  RS JEnv :=
  Ret (map (fun x => (fst x,
                 add_preempt_secs acts (SchedTime M sst) (fst x) (snd x)))
      (job_env M sst)).

Definition IAM_add_preempt_secs (M: Model) (acts: acts_type) : SM0 M :=
   SST_jenv_update M (map_add_preempt_secs M acts).

Definition AM_add_preempt_secs (M: Model) (MD: ModelData) : SM0 M :=
  let acts := act_arrivals MD
  in IAM_add_preempt_secs M acts.                         
*)


(******** TDMA budget manager ***************************************)
(*
  updares the TDMA task budgets. 
  This involves three sequential actions.
  1. update remaining task budgets
  2. switch active tasks, if needed (for empty budgets)
  3. reset empty budgets
*)

(* 1: TDMA-related: updates remaining task budgets, by subtracting the
  last slice duration.
 *)
Definition AM_update_task_rem_budget (M: Model) : State -> State :=
  SST_lenv_UD (model_imms M) (fun sst => TDMA_update_task_rem_budget
                                (ST_tm sst) (ST_lenv sst)).
               
(*  
  fun sst => match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               Ret0 M (SST M x1 x2 x3 x4
                         (TDMA_update_task_rem_budget (tmm_LastSlice x6) x5)
                         x6) end. 

Definition AM_update_task_rem_budget (M: Model) : SM0 M :=
  fun sst => match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               Ret0 M (SST M x1 x2 x3 x4
                         (TDMA_update_task_rem_budget (tmm_LastSlice x6) x5)
                         x6) end. 
*)

(* 2, 3: TDMA-related: switch active task and reset budgets *)
Definition AM_switch_act_task (M: Model) : State -> State :=
  fun sst =>
  let IM := model_imms M
  in let F := active_task_switch (model_scheduling_pol M)
  in let tenv := ST_tenv sst                               
  in ST_lenv_UD IM (fold_abs_cluster_switch_update IM F (ST_tenv sst)) sst.             

(*
     in let sst1 := ST_lenv_UD IM (fold_abs_cluster_switch_update IM F) sst
  in ST_lenv_UD IM (fold_replenish_task_budget IM tenv) sst1.             
*)
(*
Definition AM_switch_act_task (* M: Model *) : State -> State :=
  SST_lenv_cenv_UD (fun sst => TDMA_switch_act_tasks
                                (ST_tenv sst) (ST_lenv sst) (ST_cenv sst)).
*)               
(*
Definition AM_switch_act_tasks (M: Model) : SM0 M :=
  fun sst => let ls := mclusters M sst 
    in match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               let pp := map_switch_act_tasks x1 x5 x3 ls
               in Ret0 M (SST M x1 x2 (snd pp) x4 (fst pp) x6) end. 
*)

(******* update job remaining budget ************************************)

(* updates the job used budget in the currently executing jobs)*)
Definition ST_update_job_core_budget (M: Model) : State -> State :=
  fun sst =>
    let IM := model_imms M
    in ST_cenv_UD IM 
          (Envs_update_core_budget IM (ST_tm sst)) sst.


(*
(* updates the job remaining budget in the currently executing jobs)*)
Definition Envs_update_job_rem_budget (tm: TimeMod)
           (cenv: Core_envs) (jenv: Job_envs) : Job_envs :=
  JE_time_UD (TM_update_job_used_budget tm cenv (JE_sched jenv)) jenv.

Definition ST_update_job_rem_budget (M: Model) : State -> State :=
  fun sst => 
    ST_jenv_UD (model_imms M)
      (Envs_update_job_rem_budget (ST_tm sst) (ST_cenv sst)) sst.
*)

(*
Definition QM_update_rem_budget (M: Model) (* cs: list core_id *) :
  SM0 M :=
  fun sst => match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               let cs := map fst x3 
               in Ret0 M (SST M x1
                              (IQM_update_rem_budget cs
                                (tmm_LastSlice x6) x2
                                (currently_executing M sst))
                    x3 x4 x5 x6) end. 
*)


(*** Adding lock requests *********************************************)

(* updates the job env by adding all the new lock requests *)
(* 1. adding new lock requests to the job environment and updating
      core received service *)
Definition LM_add_lock_reqs (M: Model) (MD: ModelData) :
  State -> State :=
  TL_add_lock_reqs (model_imms M) (md_req_int MD). 


(*** Processing release notifications ***********************************)

Definition LM_release_locks (M: Model)
           (MD: ModelData) (sst: State) : State :=
  let IM := model_imms M
  in let exts := md_not_int MD
  in TL_release_locks IM exts sst.                       

(*** Deleting expired timers *******************************************)

Definition LM_delete_timers (M: Model)
           (sst: State) : State :=
  let IM := model_imms M
  in TL_delete_timers IM sst.                       

(*
(* updates the job env by adding all the new lock requests *)
Definition SILM_add_lock_reqs (env: JEnv) (larvs: larvs_type)
    (prev_t: time) : JEnv := 
  map (fun x => (fst x, add_lock_reqs larvs prev_t (fst x) (snd x))) env.

(* 1. adding new lock requests to the job environment and updating
      core received service *)
Definition ILM_add_lock_reqs (M: Model) (larvs: larvs_type) : SM0 M :=
  fun sst => match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               let t := prev_time M sst 
           in Ret0 M (SST M x1 (SILM_add_lock_reqs x2 larvs t) 
                          x3 x4 x5 x6) end.

Definition LM_add_lock_reqs (M: Model) (MD: ModelData) : SM0 M :=
  let larvs := res_int_arrivals MD
  in ILM_add_lock_reqs M larvs.                              
*)

(*** Update core received service ***************************************)

(* updates core-received service *)
Definition QM_update_rec_service (M: Model) : State -> RS State :=
  fun sst =>
  let IM := model_imms M
  in let F := service_policy (model_scheduling_pol M)                       
  in ST_jenv_MUD _ IM (JEnv_update_rec_service IM F (ST_tm sst)
                  (ST_renv sst) (ST_cenv sst)) sst.

(*    
Definition QM_update_core_service (MD: ModelData) : State -> State :=
  fun sst =>
    ST_cenv_UD (Envs_update_core_rec_service
                  (res_int_arrivals MD) (ST_tm sst)) sst.
*)  

(*
Definition SIQM_update_core_rec_service (larvs: larvs_type)
           (prev_t sl_dur: time) (cenv: CEnv) : CEnv :=
  map (fun x => (fst x, update_core_rec_service larvs prev_t sl_dur
                                                            (snd x))) cenv.

Definition IQM_update_core_rec_service (M: Model)
           (larvs: larvs_type) : SM0 M :=
  fun sst => match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               let t := prev_time M sst 
           in Ret0 M (SST M x1 x2 
                (SIQM_update_core_rec_service larvs t (tmm_LastSlice x6) x3)
                                                 x4 x5 x6) end. 

(* updates the received service, in Core_info *)  
Definition QM_update_core_service (M: Model) (MD: ModelData) : SM0 M :=
  let larvs := res_int_arrivals MD
  in IQM_update_core_rec_service M larvs.                              
*)                                                          
(*
Definition LM_add_lock_reqs (M: Model) (larvs: larvs_type) : SM0 M :=
  fun sst => match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               let t := prev_time M sst 
           in Ret0 M (SST M x1 (ILM_add_lock_reqs x2 larvs t)
                (ILM_update_core_rec_service larvs t (tmm_LastSlice x6) x3)
                                                 x4 x5 x6) end. 
*)

(*** Deleting completed jobs *******************************************)

Definition delete_weakly_complete (M: Model) (D: ModelData) :
  State -> RS State :=
  fun sst =>  
  let ls := md_complete_jobs D
  in let IM := model_imms M
  in let jenv := ST_jenv sst
  in let tenv := ST_tenv sst
  in let renv := ST_renv sst
  in let tm := ST_tm sst
                            
  in let F1 := preempt_weakly_complete IM ls tm tenv renv
  in let F2 := lock_info_delete_weakly_complete IM ls jenv 
  in let F3 := req_info_delete_weakly_complete IM ls jenv
  in let F4 := jenv_delete_weakly_complete IM ls
  in let SF1 := ST_jenv_cenv_MUD _ IM F1
  in let SF2 := ST_renv_UD IM F2
  in let SF3 := ST_renv_UD IM F3
  in let SF4 := ST_jenv_UD IM F4
  in let CF1 := Basics.compose SF2 (Basics.compose SF3 SF4)                     
  in RS_Bind (SF1 sst) (fun sst1 => OK _ (CF1 sst1)).                                 
Definition delete_complete (M: Model) (D: ModelData) :
  State -> RS State :=
  fun sst =>  
  let ls := md_complete_jobs D
  in let IM := model_imms M
  in let tenv := ST_tenv sst
  in let renv := ST_renv sst
  in let tm := ST_tm sst
                          
  in let F1 := preempt_complete IM ls tm tenv renv
  in let F2 := lock_info_delete_complete ls  
  in let F3 := req_info_delete_complete ls 
  in let F4 := jenv_delete_complete ls
  in let SF1 := ST_jenv_cenv_MUD _ IM F1
  in let SF2 := ST_renv_UD IM F2
  in let SF3 := ST_renv_UD IM F3
  in let SF4 := ST_jenv_UD IM F4
  in let CF1 := Basics.compose SF2 (Basics.compose SF3 SF4)                     
  in RS_Bind (SF1 sst) (fun sst1 => OK _ (CF1 sst1)).             


(****** Update service ********************************************)
(* NOT NEEDED *)
(*
(* 2. update received service in Job_info, following the update in
   Core_info *)
Definition Envs_update_job_service (* cs: list core_id *) (cenv: Core_envs) 
  (jenv: Job_envs) : RS Job_envs :=
  JE_time_MUD _ (TM_update_job_rec_service cenv) jenv.

Definition ST_update_job_service : (* cs: list core_id *) 
   State -> RS State :=
  fun sst => ST_jenv_MUD _ (Envs_update_job_service (ST_cenv sst)) sst.
*)
(*
    match sst with
             | SST _ x1 env0 cenv x4 x5 x6 =>
               let cs := map fst cenv 
               in let env := (fold_update_job_rec_service env0 cenv cs) 
               in Ret0 M (SST M x1 env cenv x4 x5 x6) end. 
*)
(*
Definition QM_update_service M (* cs: list core_id *) : SM0 M :=
  fun sst => match sst with
             | SST _ x1 env0 cenv x4 x5 x6 =>
               let cs := map fst cenv 
               in let env := (fold_update_job_rec_service env0 cenv cs) 
               in Ret0 M (SST M x1 env cenv x4 x5 x6) end. 
*)



(***** Preempt out-of-budget jobs (for RR) ****************************)

Definition QM_preempt_out_of_budget (MM: Model) : State -> RS State :=
  fun sst =>
  let IM := model_imms MM  
  in let tm := ST_tm sst
  in let ff := compute_current_budget (RE_locks (ST_renv sst)) 

  in let F := fun sst => JEnv_RR_preempt_all ff (ST_tm sst)
                                        (ST_jenv sst) (ST_cenv sst)     
  in SST_jenv_cenv_MUD _ IM F sst.                             

(*
     RS_Bind (ST_jenv_cenv_MUD _ IM (RR_preempt_and_update_all_W IM ff) sst)
             (fun sst1 => OK _
                (ST_jenv_UD IM (PM_enq_and_budget_preempt_update ff tm)
                                      sst1)).
*)

(*
  let F := fun sst => RR_preempt_and_update_enq (ST_tm sst)
                                        (ST_jenv sst) (ST_cenv sst)     
  in SST_jenv_cenv_MUD _ F.                             
*)

(*
Definition budget_based_update (M: Model) (cs: list core_id) :
  State M -> RS (JEnv * CEnv) :=
  fun sst => let JP := model_job_pol M 
    in match sst with
              SST _ x1 env0 cenv0 x4 x5 x6  =>
              preempt_and_update_enq JP (tmm_SchedTime x6)
                                     env0 cenv0 end. 

Definition IQM_preempt_out_of_budget (M: Model) 
           (cs: list core_id) : SM0 M :=
  SST_jenv_cenv_update M (budget_based_update M cs).

Definition QM_preempt_out_of_budget (MM: Model) : SM0 MM :=
  let cs := model_cores MM
  in IQM_preempt_out_of_budget MM cs.                   
*)
  
(***** Preempt blocked *******************************************)

(* preempt blocked jobs *)
Definition QM_preempt_strongly_blocked (M: Model) : State -> RS State :=
  fun sst =>  
    let IM := model_imms M
    in let tm := ST_tm sst
    in let renv := ST_renv sst
    in let tenv := ST_tenv sst                       
    in ST_jenv_cenv_MUD _ IM (preempt_strongly_blocked IM tm renv tenv) sst.  

(*  fun sst => ST_cenv_MUD _ (preempt_blocked (ST_jenv sst)) sst.  *)

(*
           (M: Model) (* cs: list core_id *) :
  SM0 M :=
  fun sst => match sst with
      | SST _ x1 x2 x3 x4 x5 x6 =>
        let cs := map fst x3         
        in Ret0 M (SST M x1 x2 (IQM_preempt_blocked x2 x3 cs) x4 x5 x6) end. 
*)

(***** Preempt task-blocked *******************************************)

(* preempt task-blocked jobs *)
Definition QM_preempt_task_blocked (M: Model) : State -> RS State :=
  fun sst =>  
    let IM := model_imms M
    in let tm := ST_tm sst
    in let renv := ST_renv sst
    in let tenv := ST_tenv sst
    in let lenv := ST_lenv sst                       
    in ST_jenv_cenv_MUD _ IM (LM_preempt_task_blocked IM tm renv tenv lenv) sst. 


(***** Process unconditional reqs ***************************************)

Definition QM_process_unconditional_reqs (M: Model) :
  State -> State :=
  fun sst =>
    let IM := model_imms M
    in let tm := ST_tm sst
    in let renv := ST_renv sst                                     
    in let jenv := ST_jenv sst                                     
    in let F1 := section_affinity_policy (model_lock_protocol M)
    in let F2 := section_budget_policy (model_lock_protocol M)
    in let F3 := section_sched_policy (model_lock_protocol M)
    in let FF1 := F1 tm jenv renv IM                  
    in let FF2 := F2 tm jenv renv IM                  
    in let FF3 := F3 renv IM
    in ST_renv_UD IM (process_unconditional_reqs FF1 FF2 FF3
                                                 (TM_time tm)) sst.

Definition QM_update_LPPS (M: Model) :
  State -> State := fun sst =>
    let IM := model_imms M
    in let tm := ST_tm sst
    in let renv := RE_locks (ST_renv sst)
    in ST_jenv_UD IM (J_update_LPPS tm renv) sst.                       
                      
Definition QM_process_unconditional_reqs_full (M: Model) :
  State -> State := fun sst =>
  QM_update_LPPS M (QM_process_unconditional_reqs M sst).


(***********************************************************************)
(*** priority and full budgets **************************************)

Definition J_update_task_priority (M: Model) : State -> State :=
  fun sst => 
  let IM := model_imms M
  in let PF := task_priority (model_scheduling_pol M) 
  in ST_tenv_UD IM (J_update_task_priority IM PF (ST_lenv sst)) sst.                                        
Definition J_update_task_full_budget (M: Model) : State -> State :=
  fun sst => 
  let IM := model_imms M
  in let PF := task_budget (model_scheduling_pol M)
  in ST_tenv_UD IM (J_update_task_full_budget IM PF (ST_lenv sst)) sst.                          
Definition J_update_job_priority (M: Model) : State -> State :=
  fun sst => 
  let IM := model_imms M
  in let PF := job_priority (model_scheduling_pol M)
  in let tm := ST_tm sst                          
  in ST_jenv_UD IM (J_update_job_priority IM PF tm) sst.

Definition J_update_job_full_budget (M: Model) : State -> State :=
  fun sst => 
  let IM := model_imms M
  in let PF := job_budget (model_scheduling_pol M)
  in ST_jenv_UD IM (J_update_job_full_budget IM PF) sst.                       

(*
Definition J_update_task_full_budget (M: Model) : State -> State :=
  fun sst => 
  let IM := model_imms M
  in let PF := task_budget (model_scheduling_pol M)
  in ST_tenv_UD IM (J_update_task_full_budget IM PF) sst.                          

           IM (PF: TaskBudget)  
           (env: Task_envs) : Task_envs :=
  TE_budget_UD (fun _ => SJ_update_task_full_budget IM PF env) env.             
*)

(***********************************************************************)
(**** GARBAGE *************************************************************)

(**** Delete completed jobs ****************************************)

(* needs to be applied *after* received service update. 
   1. remove the completed jobs from the environment
   2. preempt them from the executing jobs 
*)

(*



(* preempt from cenv0 and delete from env0 *)
Definition QM_delete_complete : State -> State :=
  fun sst => ST_jenv_UD delete_complete sst.




(* preempt from cenv0 and delete from env0 *)
Definition QM_delete_complete : State -> State :=
  fun sst => ST_jenv_UD delete_complete sst.

(*
  (M: Model) : SM0 M :=
  fun sst => match sst with
             | SST _ x1 env0 cenv0 x4 x5 x6 =>
               let cenv := map_preempt_complete env0 cenv0 
               in let jenv := delete_completed_jobs env0  
         in Ret0 M (SST M x1 jenv cenv x4 x5 x6) end. 
*)

(******* Delete resource lockings ***************************************)

(* 3. delete resource lockings *)
Definition Envs_release_locks (md: ModelData) : State -> State :=
  fun sst => let larvs := res_int_arrivals md
             in let tm := ST_tm sst
             in let env := JE_time (ST_jenv sst)
             in ST_renv_UD (fold_delete_reling_update larvs tm env) sst.                  
(*
Definition ILM_release_locks (M: Model) (larvs: larvs_type) : SM0 M :=
  fun sst => let rs := mresources M sst 
   in match sst with
         | SST _ x1 x2 x3 x4 x5 x6 =>
           let renv1 := fold_delete_reling_update
                          rs larvs x2 x4 (prev_time M sst) in 
           Ret0 M (SST M x1 x2 x3 renv1 x5 x6) end. 

Definition LM_release_locks (M: Model) (MD: ModelData) : SM0 M :=
  let larvs := res_int_arrivals MD
  in ILM_release_locks M larvs.                              
*)

(***** Preempt completed ******************************************)

(* preempt completed jobs *)
Definition QM_preempt_completed : State -> RS State :=
  fun sst => ST_cenv_MUD _ (preempt_complete (ST_jenv sst)) sst.

(*
           (M: Model) (* cs: list core_id *) :
  SM0 M :=
  fun sst => match sst with
      | SST _ x1 x2 x3 x4 x5 x6 =>
         let cs := map fst x3        
         in Ret0 M (SST M x1 x2 (IQM_preempt_comp x2 x3 cs) x4 x5 x6) end. 
*)

(***** Preempt blocked *******************************************)

(* preempt blocked jobs *)
Definition QM_preempt_blocked : State -> RS State :=
  fun sst => ST_cenv_MUD _ (preempt_blocked (ST_jenv sst)) sst.

(*
           (M: Model) (* cs: list core_id *) :
  SM0 M :=
  fun sst => match sst with
      | SST _ x1 x2 x3 x4 x5 x6 =>
        let cs := map fst x3         
        in Ret0 M (SST M x1 x2 (IQM_preempt_blocked x2 x3 cs) x4 x5 x6) end. 
*)

(***** Lock info update **********************************************)

(* updates Lock_info *)
Definition Envs_update_lock_info (tenv: Task_envs) (renv: Res_envs) 
  (jenv: Job_envs) : Job_envs :=
  let tenv1 := TE_task tenv
  in let renv2 := RE_locked renv 
  in let jenv1 := JE_job jenv 
  in JE_lock_UD (update_lock_info tenv1 renv2 jenv1) jenv.                      
  
Definition ST_update_lock_info : State -> State :=
  fun sst => let tenv := ST_tenv sst
             in let renv := ST_renv sst 
  in ST_jenv_UD (Envs_update_lock_info tenv renv) sst.                      

(*
(* updates Lock_info *)
Definition LM_update_lock_info (M: Model) : SM0 M :=
  SST_jenv_update M (LMI_update_lock_info M).
*)

(***** LOCKING PROTOCOL RELATED ***************************************)
(*
(* updates critical section priorities *)
Definition ILM_lock_prot_update (M: Model) (sst: SchedState M) :
  RS JEnv := let LP := model_lock_protocol M
  in match sst with              
  | SST _ x1 x2 x3 x4 x5 x6 => Ret (LMI_update_csec_prior LP x2) end.

Definition LM_lock_prot_update (M: Model) : SM0 M :=
  SST_jenv_update M (ILM_lock_prot_update M).
*)
(* Definition API_lock_prot_update (MM: Model) : SM0 MM :=
  LM_lock_prot_update MM.                             *) 

(*********** Queueing phase (computation of budgets and priorities) *****)

(***** Job priority update *********************************************)

(* specializes the job policy to each sort *)
Definition job_priority (JP: JPSpec) (tm: TimeMod) (ji: Job_info) :
  option nat := 
     match JP with
     | FCFS => Some (sync_arrival (J_job ji))
     | EDF => Some (abs_deadline (J_job ji))
     | LLF => Some (laxity ji tm)
     | RR _ => last_ready ji
     end.                             

(* updates job priorities in the job env *)
Definition MM_update_job_priority (M: Model) : State -> State := 
  ST_update_job_priority (job_priority (model_job_pol M)).

(*
Definition QM_update_job_priorities (M: Model) : SM0 M :=
  fun sst => let JP := model_job_pol M 
    in match sst with
       | SST _ x1 x2 x3 x4 x5 x6 =>
         Ret0 M (SST M x1 (map_update_job_priority JP x2 (tmm_SchedTime x6))
                   x3 x4 x5 x6) end. 
*)
(*
Definition API_update_job_priorities (MM: Model) : SM0 MM :=
  QM_update_job_priorities MM.            
 *)

(***** Priority switch **************************************************)

(* Needed to mark out the jobs that are already running. To be applied
at the beginning of a cycle, before the new scheduling. (this makes it
non-declarative) *)
(*
Definition priority_switch_one (ji: Job_info) : Job_info :=
  match ji with
  | JFI x1 x2 x3 x4 x5 x6 x7 =>
    JFI x1 x2 x3 x4 x5 x6 (switch_on x7) end.

Definition priority_switch (cenv: CEnv) (env: JEnv) : JEnv :=
  let js := on_core_jobs cenv
  in fold_right (fun x xs => let x1 := fst x 
                          in let x2 := snd x
                          in (match (inList js x1) with
                             | true => (x1, priority_switch_one x2)
                             | false => x end) :: xs) nil env.                 

Definition SM_priority_switch (M: Model) : SM0 M :=
  fun sst => 
       match sst with
       | SST _ x1 x2 x3 x4 x5 x6 =>
         let x2a := priority_switch x3 x2 
         in Ret0 M (SST M x1 x2a x3 x4 x5 x6) end. 

*)
(**** Migration manager **********************************************)
(* not integrated *)

Definition cluster_migrate (F: State -> job_id -> option clus_id)
           (sst: State) : State :=
  let senv := SJE_cluster (JE_sched (ST_jenv sst))
  in let F' := opt_mapE (F sst)
               (*  (fun x => match F sst (fst x) with
                            | Some y => y | _ => snd x end) *)
  in let F'' := SJE_cluster_UD F'
  in let F''' := JE_sched_UD F''                                
  in ST_jenv_UD F''' sst.

(* concrete application of the balancing policiy P *)
Definition CM_cluster_migrate (M: Model) : State -> State :=
  cluster_migrate (cluster_migr_pol (model_load_balancing_pol M)).


Definition affinity_migrate (F: State -> job_id -> option aff_id)
           (sst: State) : State :=
  let senv := SJE_affinity (JE_sched (ST_jenv sst))
  in let F' := opt_mapE (F sst)
               (*  (fun x => match F sst (fst x) with
                            | Some y => y | _ => snd x end) *)
  in let F'' := SJE_affinity_UD F'
  in let F''' := JE_sched_UD F''                                
  in ST_jenv_UD F''' sst.

(* concrete application of the balancing policiy P *)
Definition CM_affinity_migrate (M: Model) : State -> State :=
  affinity_migrate (affinity_migr_pol (model_load_balancing_pol M)).


(*
           (*A: Arch) (P: ClusterMigrPol*) :
  SchedState M -> SchedState M :=
  fun sst => let A := model_arch M 
             in let P := cluster_migr_pol (model_load_balancing_pol M) 
    in match sst with
             | SST _ x1 je0 x3 x4 x5 x6 =>
               let je1 := ClusterMigrate A P x1 je0
                                         (mclusters M sst) (mtasks M sst)  
               in SST M x1 je1 x3 x4 x5 x6 end. 

Definition CM_affinity_migrate (M: Model)
           (*A: Arch) (P: ClusterMigrPol*) :
  SchedState M -> SchedState M :=
  fun sst => let A := model_arch M 
             in let P := affinity_migr_pol (model_load_balancing_pol M) 
    in match sst with
             | SST _ x1 je0 x3 x4 x5 x6 =>
               let je1 := AffinityMigrate A P x1 je0
                                         (maffinities M sst) (mtasks M sst)  
               in SST M x1 je1 x3 x4 x5 x6 end. 
*)

(*
Definition CM_core_migrate (M: Model)
           (*A: Arch) (P: CoreMigrPol*) :
  SchedState M -> SchedState M :=
  fun sst => let A := model_arch M 
             in let P := core_migr_pol (model_load_balancing_pol M) 
    in match sst with
             | SST _ x1 je0 x3 x4 x5 x6 =>
               let je1 := CoreMigrate A P x5 x1 je0
                                         (mcores M sst) (mtasks M sst)  
               in SST M x1 je1 x3 x4 x5 x6 end. 
*)


*)
