Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Require Import utils_BaseAux.
Require Import utils_EnvAux.
Require Import input_ArrivalData.
Require Import model_DataStruct.
Require Import model_Policies.
Require Import model_DataLib.
(*
Require Import AuxLib.
Require Import ArrivalData.
Require Import DataStruct.
Require Import DataLib.
Require Import State.
Require Import SchedAuxLib.
*)

Import ListNotations.

(* from SchedAuxLib *)

Definition init_job_entry' (P: JPSpec)
           (f: core_id -> option core_id)          
           (g: core_id -> aff_id)
           (h: core_id -> clus_id)           
           (t: time) 
           (x: job_id) (j: Job) : (job_id * Job_info) :=
  let tid := j_task_id j in
  let c := arrival_core j in
  let fbf := match P with
             | RR bdg => bdg
             | _ => fun _ _ => None end in              
  let fb := fbf tid (h c)   
  in (x, J_info (j, t)
                (SJ_info (f c) (g c) (h c) None fb)
                (LJ_info None nil nil nil)
                (TJ_info (Some t) fb 0)
                 PSNil).

Definition init_job_entry (P: JPSpec)
           (f: core_id -> option core_id)          
           (g: core_id -> aff_id)
           (h: core_id -> clus_id)           
           (t: time) 
           (x: job_id * Job) : (job_id * Job_info) :=
   init_job_entry' P f g h t (fst x) (snd x).


(* Updates the job environment, adding the new arrivals *)
Definition update_jenv_with_new_job (P: JPSpec)
           (f: core_id -> option core_id)          
           (g: core_id -> aff_id)
           (h: core_id -> clus_id)           
           (t: time)
           (x: job_id * Job) (jenv: Job_envs) : RS Job_envs :=

  let w := init_job_entry P f g h t x
  in JE_update (fst w) (snd w) jenv.                        

  
Definition fold_rightRS {A B}
           (f: B -> A -> RS A) (a: A) (ls: list B) : RS A :=
  let f1 := fun x y => match y with
                       | OK _ z => f x z
                       | Error _ _ => Error _ None end in
  fold_right f1 (OK _ a) ls.


(* Updates the job environment, adding the new arrivals *)
Definition update_jenv_with_new_jobs (P: JPSpec)
           (f: core_id -> option core_id)          
           (g: core_id -> aff_id)
           (h: core_id -> clus_id)           
           (t: time) 
           (arvs: arvs_type) (jenv: Job_envs) : RS Job_envs :=
  
  let arvs1 := concat (map snd arvs) 

  in fold_rightRS (update_jenv_with_new_job P f g h t) jenv arvs1. 


(*               
  in let arvs4 := arvs3 ++ jenv
     in if andb (Nat.eqb (length arvs2) (length arvs3)) (env_OK arvs4)
        then OK _ arvs4 else Error _.



  
  let arvs1 := concat (map snd arvs) 
  in let arvs2 := map (init_job_entry P f g h t) arvs1 
  in let arvs3 := unoptL arvs2
                               
  in let arvs4 := arvs3 ++ jenv
     in if andb (Nat.eqb (length arvs2) (length arvs3)) (env_OK arvs4)
        then OK _ arvs4 else Error _.

*)

(*
(* Updates the job environment, adding the new arrivals *)
Definition update_jenv_with_new_jobs (P: JPSpec)
           (f: core_id -> option core_id)          
           (g: core_id -> aff_id)
           (h: core_id -> clus_id)           
           (t: time) 
           (arvs: arvs_type) (jenv: Job_envs) : RS Job_envs :=
  
  let arvs1 := concat (map snd arvs) 
  in let arvs2 := map (init_job_entry P f g h t) arvs1 
  in let arvs3 := unoptL arvs2
                               
  in let arvs4 := arvs3 ++ jenv
     in if andb (Nat.eqb (length arvs2) (length arvs3)) (env_OK arvs4)
        then OK _ arvs4 else Error _.

*)

(*********************************************************************)
(*********************************************************************)
(***** TIME-0 SCHEDULER INITIALISATION *******************************)

(**************** REINTEGRATE 
(* MODEL: initialize the model with a task scheduling policy, by
  updating the task environment. Only needed for the initialisation of
  the scheduler with task policies (FP, TDMA) and budget policies
  (TDMA, RR) *) 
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

(* updates the scheduler clock with the system-given one, and computes
   the duration of the last slice *)
Definition TM_base_update (t: duration) (tm : TimeMod) : TimeMod :=
  match tm with
  | TM v1 v2 v3 => TM (v1 + t) t v3 end. 

Variable act_bound_pol : Model -> State -> RS duration.

(* updates the next activation time *)
Definition TM_update_next (M: Model) 
  (sst: State) : RS State :=
  let tr0 := TM_next_MUD _ (fun _ => act_bound_pol M sst) 
  in ST_tm_MUD _ tr0 sst.                     

(*
           (M: Model) : SM0 M :=
  fun sst => match sst with
             | SST _ x1 x2 x3 x4 x5 (TMM v1 v2 _) =>
               let nv := act_bound_pol (act_pspec M sst) x3
                                       (preemptive_sections M sst) v1
               in Ret0 M (SST M x1 x2 x3 x4 x5 (TMM v1 v2 nv)) end. 
*)

(******** Job arrival manager ***************************************)

(** Add new arrivals to the job environment *)

(* Initial update of the job environment, by adding the freshly
   initialised new arrivals *)
Definition add_new_jobs (M: Model) (arvs: arvs_type) :
  SchedState M -> RS JEnv :=
  fun sst => let P := model_job_pol M 
     in match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               update_jenv_with_new_jobs P (mcore2affinity M sst)
                                         (maffinity2cluster M sst)
                                         (tmm_SchedTime x6)
                                         x1 x2 arvs end.

(* Initial update of the job environment, by adding the freshly
   initialised new arrivals *)
Definition IAM_add_new_jobs (M: Model) (arvs: arvs_type) : SM0 M :=
  let ff := add_new_jobs M arvs 
  in SST_jenv_update M ff. 

Definition AM_add_new_jobs (MM: Model) (MD: ModelData) : SM0 MM :=
  let arvs := job_arrivals MD 
  in IAM_add_new_jobs MM arvs. 


(***** Adding preemptive sections *************************************)

(* add preemptive sections for cooperative preemption (coming from
   activation events) *)

Definition map_add_preempt_secs (M: Model)
           (acts: acts_type) (sst: SchedState M) :
  RS JEnv :=
  Ret (map (fun x => (fst x,
                 add_preempt_secs acts (SchedTime M sst) (fst x) (snd x)))
      (job_env M sst)).

Definition IAM_add_preempt_secs (M: Model) (acts: acts_type) : SM0 M :=
   SST_jenv_update M (map_add_preempt_secs M acts).

Definition AM_add_preempt_secs (M: Model) (MD: ModelData) : SM0 M :=
  let acts := act_arrivals MD
  in IAM_add_preempt_secs M acts.                         


(***** Preempt out-of-budget jobs (for RR) ****************************)

Definition budget_based_update (M: Model) (cs: list core_id) :
  SchedState M -> RS (JEnv * CEnv) :=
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
Definition AM_update_task_rem_budget (M: Model) : SM0 M :=
  fun sst => match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               Ret0 M (SST M x1 x2 x3 x4
                         (map_update_task_rem_budget (tmm_LastSlice x6) x5)
                         x6) end. 

(* 2, 3: TDMA-related: switch active task and reset budgets *)
Definition AM_switch_act_tasks (M: Model) : SM0 M :=
  fun sst => let ls := mclusters M sst 
    in match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               let pp := map_switch_act_tasks x1 x5 x3 ls
               in Ret0 M (SST M x1 x2 (snd pp) x4 (fst pp) x6) end. 


(*** Adding lock requests *********************************************)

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


(*** Update core received service ***************************************)

(* updates core-received service *)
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
                                                          
(*
Definition LM_add_lock_reqs (M: Model) (larvs: larvs_type) : SM0 M :=
  fun sst => match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               let t := prev_time M sst 
           in Ret0 M (SST M x1 (ILM_add_lock_reqs x2 larvs t)
                (ILM_update_core_rec_service larvs t (tmm_LastSlice x6) x3)
                                                 x4 x5 x6) end. 
*)

(****** Update service ********************************************)

(* 2. update received service in Job_info, following the update in
   Core_info *)
Definition QM_update_service (M: Model) (* cs: list core_id *) : SM0 M :=
  fun sst => match sst with
             | SST _ x1 env0 cenv x4 x5 x6 =>
               let cs := map fst cenv 
               in let env := (fold_update_job_rec_service env0 cenv cs) 
               in Ret0 M (SST M x1 env cenv x4 x5 x6) end. 


(**** Delete completed jobs ****************************************)

(* needs to be applied *after* received service update. 
   1. remove the completed jobs from the environment
   2. preempt them from the executing jobs 
*)
  
(* preempt from cenv0 and delete from env0 *)
Definition QM_delete_completed (M: Model) : SM0 M :=
  fun sst => match sst with
             | SST _ x1 env0 cenv0 x4 x5 x6 =>
               let cenv := map_preempt_complete env0 cenv0 
               in let jenv := delete_completed_jobs env0  
         in Ret0 M (SST M x1 jenv cenv x4 x5 x6) end. 


(******* Delete resource lockings ***************************************)

(* 3. delete resource lockings *)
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


(***** Preempt completed ******************************************)

(* preempt completed jobs *)
Definition QM_preempt_completed (M: Model) (* cs: list core_id *) :
  SM0 M :=
  fun sst => match sst with
      | SST _ x1 x2 x3 x4 x5 x6 =>
         let cs := map fst x3        
         in Ret0 M (SST M x1 x2 (IQM_preempt_comp x2 x3 cs) x4 x5 x6) end. 


(***** Preempt blocked *******************************************)

(* preempt blocked jobs *)
Definition QM_preempt_blocked (M: Model) (* cs: list core_id *) :
  SM0 M :=
  fun sst => match sst with
      | SST _ x1 x2 x3 x4 x5 x6 =>
        let cs := map fst x3         
        in Ret0 M (SST M x1 x2 (IQM_preempt_blocked x2 x3 cs) x4 x5 x6) end. 

(***** Lock info update **********************************************)

(* updates Lock_info *)
Definition LM_update_lock_info (M: Model) : SM0 M :=
  SST_jenv_update M (LMI_update_lock_info M).


(***** LOCKING PROTOCOL RELATED ***************************************)

(* updates critical section priorities *)
Definition ILM_lock_prot_update (M: Model) (sst: SchedState M) :
  RS JEnv := let LP := model_lock_protocol M
  in match sst with              
  | SST _ x1 x2 x3 x4 x5 x6 => Ret (LMI_update_csec_prior LP x2) end.

Definition LM_lock_prot_update (M: Model) : SM0 M :=
  SST_jenv_update M (ILM_lock_prot_update M).

(* Definition API_lock_prot_update (MM: Model) : SM0 MM :=
  LM_lock_prot_update MM.                             *) 

(*********** Queueing phase (computation of budgets and priorities) *****)

(******* update job remaining budget ************************************)


(* updates the job remaining budget in the currently executing jobs)*)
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

(***** Job priority update *********************************************)

(* updates job priorities in the job env *)
Definition QM_update_job_priorities (M: Model) : SM0 M :=
  fun sst => let JP := model_job_pol M 
    in match sst with
       | SST _ x1 x2 x3 x4 x5 x6 =>
         Ret0 M (SST M x1 (map_update_job_priority JP x2 (tmm_SchedTime x6))
                   x3 x4 x5 x6) end. 

(*
Definition API_update_job_priorities (MM: Model) : SM0 MM :=
  QM_update_job_priorities MM.            
 *)

(***** Priority switch **************************************************)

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


(**** Migration manager **********************************************)
(* not integrated *)

(* concrete application of the balancing policiy P *)
Definition CM_cluster_migrate (M: Model)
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
