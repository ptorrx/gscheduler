Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Require Import AuxLib.
Require Import ArrivalData.
Require Import DataStruct.
Require Import State.
Require Import SchedAuxLib.

Import ListNotations.

(***** Scheduler INITIALISATION phase **********************************)

(* MODEL: initialize the model with a task scheduling policy, by
  updating the task environment. Only needed for the initialisation
  of the scheduler with task policies *) 
Definition MODEL_init_task_policy : SchedState -> SchedState :=
  fun sst =>
      let tp := comp_init_TaskPolicy sst in
      let f := fun P => IMODEL_init_task_policy (tp P) in         
      let g := fun P => IMODEL_init_task_policy_core (tp P) in         
      let h := fun P => IMODEL_init_task_policy_cluster (tp P) in         
      match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               SST (f (task_pspec sst) x1) x2 (g (task_pspec sst) x3)
                   x4 (h (task_pspec sst) x5) x6 x7 x8 end.    



(****** POST-INITIALISATION, arrival phase ****************************)

(******* Time manager *********************************************)

(* updates the scheduler clock, by the system given one, and computes
   the duration of the last slice *)
Definition TM_update_time (t: time) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 _ x8 =>
               Ret0 (SST x1 x2 x3 x4 x5 t (t - x6) x8) end. 


(******** Job arrival manager ***************************************)

(* 1. add new arrivals to the job environment (the active job queues
   is treated as an implicit structure) *)

(* Initial update of the job environment, by adding the freshly
   initialised new arrivals *)
Definition IAM_jenv_add_news (P: JPSpec) (arvs: arvs_type) :
                                    SchedState -> RS1 JEnv :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               jenv_add_news P (mcore2affinity sst)
                               (maffinity2cluster sst) x6 x1 x2 arvs end.

(* Initial update of the job environment, by adding the freshly
   initialised new arrivals *)
Definition AM_add_new_jobs (P: JPSpec) (arvs: arvs_type) : SM0 :=
  let ff := IAM_jenv_add_news P arvs 
  in SST_jenv_update ff. 

(***** adding preemptive sections *************************************)

Definition IAM_add_preempt_up (acts: acts_type) (sst: SchedState) :
  RS1 JEnv :=
  Ret1 (map (fun x => (fst x,
                 IAM_add_preempt_secs acts (SchedTime sst) (fst x) (snd x)))
      (job_env sst)).

Definition AM_add_preempt (acts: acts_type) : SM0 :=
   SST_jenv_update (IAM_add_preempt_up acts).


(***** Preempt jobs out of budget (for RR) ****************************)

Definition IQM_preempt_and_update_enq (JP: JPSpec) (cs: list core_id) :
  SchedState -> RS1 (JEnv * CEnv) :=
  fun sst => match sst with
              SST x1 env0 cenv0 x4 x5 x6 x7 x8 =>
                 preempt_and_update_enq JP x6 env0 cenv0 cs end. 

Definition QM_preempt_out_of_budget (JP: JPSpec) (cs: list core_id) 
                    : SM0 :=
  SST_jenv_cenv_update (IQM_preempt_and_update_enq JP cs).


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
Definition AM_update_task_rem_budget : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               Ret0 (SST x1 x2 x3 x4
                         (map_update_task_rem_budget x7 x5) x6 x7 x8) end. 

Definition AM_switch_act_tasks : SM0 :=
  fun sst => let ls := mclusters sst 
    in match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               let pp := TI_switch_act_tasks x1 x5 x3 ls
               in Ret0 (SST x1 x2 (snd pp) x4 (fst pp) x6 x7 x8) end. 


(**** Delete completed jobs ****************************************)

(* needs to be applied *after* received service update. 
   1. remove the completed jobs from the environment
   2. preempt them from the executing jobs 
*)
  
(* preempt from cenv0 and delete from env0 *)
Definition QM_delete_completed : SM0 :=
  fun sst => match sst with
             | SST x1 env0 cenv0 x4 x5 x6 x7 x8 =>
               let cenv := map_preempt_complete env0 cenv0 
               in let jenv := delete_completed_jobs env0  
         in Ret0 (SST x1 jenv cenv x4 x5 x6 x7 x8) end. 


(****** Update service ********************************************)

(* 2. update received service in Job_info, following the update in
   Core_info *)
Definition QM_update_service (cs: list core_id) : SM0 :=
  fun sst => match sst with
             | SST x1 env0 cenv x4 x5 x6 x7 x8 =>
               let env := (IQM_update_job_rec_service env0 cenv cs) in 
               Ret0 (SST x1 env cenv x4 x5 x6 x7 x8) end. 


(*** adding lock requests *********************************************)

(* 1. adding new lock requests to the job environment and updating
      core received service *)
Definition LM_add_lock_reqs (larvs: larvs_type) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               let t := prev_time sst 
           in Ret0 (SST x1 (ILM_add_lock_reqs x2 larvs t)
                   (ILM_compute_core_rec_service larvs t x7 x3)
                                                 x4 x5 x6 x7 x8) end. 

(******* Delete resource lockings ***************************************)

(* 3. delete resource lockings *)
Definition LM_release_locks (larvs: larvs_type) : SM0 :=
  fun sst => let rs := mresources sst 
   in match sst with
         | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
           let renv1 := ILM_delete_relings rs larvs x2 x4 (prev_time sst) in 
           Ret0 (SST x1 x2 x3 renv1 x5 x6 x7 x8) end. 

 
(*********** Queueing phase (computation of budgets and priorities) *****)

(******* update job remaining budget ************************************)


(* updates the job remaining budget in the currently executing jobs)*)
Definition QM_update_rem_budget (cs: list core_id) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               Ret0 (SST x1 (IQM_update_rem_budget cs x7 x2
                                (currently_executing sst))
                    x3 x4 x5 x6 x7 x8) end. 


(***** preempt completed ******************************************)


(* preempt completed jobs *)
Definition QM_preempt_completed (cs: list core_id) : SM0 :=
  fun sst => match sst with
       | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
         Ret0 (SST x1 x2 (IQM_preempt_comp x2 x3 cs) x4 x5 x6 x7 x8) end. 


(***** preempt blocked *******************************************)

(* preempt blocked jobs *)
Definition QM_preempt_blocked (cs: list core_id) : SM0 :=
  fun sst => match sst with
       | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
         Ret0 (SST x1 x2 (IQM_preempt_blocked x2 x3 cs) x4 x5 x6 x7 x8) end. 


(***** Job priority update *********************************************)

(* updates job priorities in the job env *)
Definition QM_update_job_priorities (JP: JPSpec) : SM0 :=
  fun sst => match sst with
       | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
         Ret0 (SST x1 (map_update_job_priority JP x2 x6)
                   x3 x4 x5 x6 x7 x8) end. 

(* LOCKING PROTOCOL RELATED UPDATES *)


Definition LM_lock_info : SM0 := SST_jenv_update LMI_lock_info.


Definition LMI_lock_prot_update (LP: LockProtocol) (sst: SchedState) :
   RS1 JEnv := match sst with
 | SST x1 x2 x3 x4 x5 x6 x7 x8 => Ret1 (LMI_map_lock_protocol LP x2) end.

Definition LM_lock_prot_update (LP: LockProtocol) : SM0 :=
  SST_jenv_update (LMI_lock_prot_update LP).
 

