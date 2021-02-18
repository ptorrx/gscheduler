Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Require Import AuxLib.
Require Import ArrivalData.
Require Import DataStruct.

Import ListNotations.

(***** MODEL POLICIES *************************************************)

(*** ARCHITECTURE *****************************************************)

(** Multicore and scheduling architecture: cores, partitioned by
   affinities, partitioned by clusters. Clusters induce partitioned
   scheduling, affinities do not. *)
Record Arch : Type := AA {
  (* 1: core list *)
  arch_core_list : list core_id ;  
  (* 2: maps cores to affinities *)
  arch_core2affinity : core_id -> affinity_id ;
  (* 3: maps affinities to clusters *)
  arch_affinity2cluster : affinity_id -> cluster_id ;  
}. 

(* NOTE: we consider two variants of partitioning with respect to
  global resources. One, based on clusters, gives cluster
  scheduling. The other one constrains global scheduling using
  affinities. *)

(*** ACTIVATION POLICY *********************************************)

(* gives the next scheduler activation, based on current time,
   processor state and activation events *)

Definition ActPol : Type := CEnv -> acts_type -> time -> time.


(*** SCHEDULING POLICIES *********************************************)

(* task scheduling policies; TDMA requires clusters *)
Variant TPSpec := TDMA (bdg: cluster_id -> option duration)
                 | FP (prt: task_id -> cluster_id -> option nat)
                 | NoTP.

(* job scheduling policies *)
Variant JPSpec := FCFS | EDF
                 | LLF | RR (bdg: task_id -> cluster_id -> option duration). 

(* Scheduling policy record *)
Record SchedPol : Type := SchedP { 
                              task_pol : TPSpec ;
                              job_pol : JPSpec ;
  }.                              

(* wrappers and auxiliary definitions *)

Definition No2Map : task_id -> cluster_id -> option nat := fun _ _ => None.

Definition NoMap : nat -> option nat := fun _ => None.

(* includes task policy info and clustering info *)
Record TaskPolicy := TSP {
       task_priority_asgnm : task_id -> cluster_id -> option nat ;
       task_budget_asgnm : cluster_id -> option nat ;
       init_active_tasks : cluster_id -> list task_id ;
}.       

Definition NoTaskPolicy (fc: cluster_id -> list task_id) :
  TaskPolicy := TSP No2Map NoMap fc.

(* includes job policy info *)
Record JobPolicy := JSP {
       job_priority_asgnm : job_id -> option nat ;
       job_budget_asgnm : job_id -> option nat ;
}.       

(* defines the task priority in the scheduler state *)
Definition mk_state_task_priority (TP: TPSpec) :
  task_id -> cluster_id -> option nat :=
    match TP with
    | TDMA _ => fun _ _ => Some 1   (* check whether neeeded *)
    | FP prt => prt
    | NoTP => No2Map end.


(*** LOCKING PROTOCOL ***********************************************)

(* order on clusters; explicitly needed only in locking protocols *)
Definition ClusterPol : Type := cluster_id -> nat.

(* protocol_pre: defines priority for lock requests; protocol_post:
   defines job priority in critical section *)
Record LockProtocol : Type := LP {
  (* 1 *)                                
  lp_cluster_pol : ClusterPol ;
  (* 2 *)                                
  lp_protocol_pre : Job_info -> Job_info -> option bool ;
  (* 3 *)
  lp_protocol_post : JEnv -> job_id -> option Job_info ;
  
  (* computed *)
  lp_protocol_post_env : JEnv -> job_id -> JEnv :=
      fun env i => updateEO env i (lp_protocol_post env i) ; 
  }.

Definition NoLP : LockProtocol :=
  LP id (fun _ _ => None) findE.

Definition NPTrivLP : LockProtocol :=
  LP id (fun _ _ => None)
     (fun env x => match (findE env x) with
                   | None => None   
                   | Some ji => 
                     match ji with
                     | JFI v1 v2 v3 v4 v5 v6 v7 =>
                         Some (JFI v1 v2 v3 v4 v5 v6 (NP v3)) end end).  


(*** MIGRATION POLICIES ********************************************)

(* load balancing policy, mapping jobs to targets (either clusters,
   affinities or cores), relying on TC (an env for tasks), CC
   (associates each target with the number of scheduled jobs for each
   task), and the current target assignment. *)
Definition MigrPol (T: Type) : Type :=
  forall (TC: list (task_id * list T))
           (CC: list (T * list (task_id * nat)))
           (ls: list (job_id * (task_id * T))),
    job_id -> option T.

Definition ClusterMigrPol := MigrPol cluster_id.
Definition AffinityMigrPol := MigrPol affinity_id.
Definition CoreMigrPol := MigrPol core_id.

Record LoadBalPol : Type := LBPol {
                                cluster_migr_pol : ClusterMigrPol ;
                                affinity_migr_pol : AffinityMigrPol ;
                                core_migr_pol : CoreMigrPol ;
                                }.

(* trivial balancing policy *)
Definition noMigration T : MigrPol T := fun _ _ ls j => 
      findE (map (fun x => (fst x, snd (snd x))) ls) j.           

(* specialization of the target balancing policy *)
Definition TargetReAssgn (gg: TEnv -> list (task_id * list nat))
           (ff: Job_info -> nat)
           (P: MigrPol nat) (tenv: TEnv) (env: JEnv)
           (cs: list nat) (ts: list task_id) : job_id -> option nat :=
  P (gg tenv) (TargetCount ff env cs ts) (TargetAssgn ff env).

Definition TargetReAssgnP (gg: TEnv -> list (task_id * list nat))
           (ff: Job_info -> option nat)
           (P: MigrPol nat) (tenv: TEnv) (env: JEnv)
           (cs: list nat) (ts: list task_id) : job_id -> option nat :=
  P (gg tenv) (TargetCountP ff env cs ts) (TargetAssgnP ff env).

Definition SFI_cluster_update (si: Sched_info)
           (x: cluster_id) : Sched_info :=
  match si with
  | SFI z1 z2 z3 z4 z5 => SFI z1 z2 x z4 z5 end.

Definition SFI_affinity_update (si: Sched_info)
           (x: affinity_id) : Sched_info :=
  match si with
  | SFI z1 z2 z3 z4 z5 => SFI z1 x z3 z4 z5 end.  

Definition SFI_core_update (si: Sched_info)
           (x: option core_id) : Sched_info :=
  match si with
  | SFI z1 z2 z3 z4 z5 => SFI x z2 z3 z4 z5 end.  

(* migrate jobs according to partial policy f (currently not used) *)
Definition AbsTargetMigrate (hh: Sched_info -> nat -> Sched_info)
           (env: JEnv) (f: job_id -> option nat) : JEnv :=
  let g := (fun x => match (f x, findE env x) with
                    | (Some y, Some (JFI x1 x2 x3 x4 x5 x6 x7)) =>
                         Some (JFI x1 x2 (hh x3 y) x4 x5 x6 x7)
                    | _ => None end) in       
  opt_mapE g env.

Definition AbsTargetMigrateP (hh: Sched_info -> option nat -> Sched_info)
           (env: JEnv) (f: job_id -> option nat) : JEnv :=
  let g := (fun x => match (findE env x) with
                    | (Some (JFI x1 x2 x3 x4 x5 x6 x7)) =>
                         Some (JFI x1 x2 (hh x3 (f x)) x4 x5 x6 x7)
                    | _ => None end) in       
  opt_mapE g env.

Definition ClusterReAssgn (A: Arch) :=
  let ff := arch_affinity2cluster A
  in TargetReAssgn (TaskClusters ff) designated_cluster.

Definition CoreReAssgn (A: Arch) (lenv: LEnv) :=
             let ff := arch_affinity2cluster A
             in TargetReAssgnP (TaskCores ff lenv) assigned_core.

(* concrete application of the balancing policiy P *)
Definition ClusterMigrate (A: Arch) (P: ClusterMigrPol)
           (tenv: TEnv) (env: JEnv)
           (cs: list cluster_id) (ts: list task_id) : JEnv :=
  AbsTargetMigrate SFI_cluster_update env (ClusterReAssgn A P tenv env cs ts).

Definition AffinityMigrate (A: Arch) (P: AffinityMigrPol)
           (tenv: TEnv) (env: JEnv)
           (cs: list affinity_id) (ts: list task_id) : JEnv :=
  AbsTargetMigrate SFI_affinity_update env (ClusterReAssgn A P tenv env cs ts).

Definition CoreMigrate (A: Arch) (P: CoreMigrPol) (lenv: LEnv)
           (tenv: TEnv) (env: JEnv)
           (cs: list core_id) (ts: list task_id) : JEnv :=
  AbsTargetMigrateP SFI_core_update env (CoreReAssgn A lenv P tenv env cs ts).


(***** THE MODEL including the static information **********************)

(* model providing the immutable information about the policies, and
   by associating identifiers with values (for clusters, tasks, and
   resources). environments are key-value association lists (we
   enforce no duplicates). *)
Record Model : Type := MM {
  (* 1 - 3 *)
  model_cluster_env : Envr Cluster ;
  model_task_env : Envr Task ;
  model_resource_env : Envr Resource ;
  (* 4 *)                           
  model_arch : Arch ;
  (* 5 *)
  model_activation_pol : ActPol ;
  (* 6 *)
  model_scheduling_pol : SchedPol ;
  (* 7 *)
  model_lock_protocol : LockProtocol ;
  (* 8 *)
  model_load_balancing_pol : LoadBalPol ;

  (* derived *) 
  model_task_pol : TPSpec := task_pol model_scheduling_pol ;
  model_job_pol : JPSpec := job_pol model_scheduling_pol ;  
  model_core_list := arch_core_list model_arch ;
  model_core2affinity := arch_core2affinity model_arch ;
  model_affinity2cluster := arch_affinity2cluster model_arch ;
 
  model_core2cluster : core_id -> cluster_id :=
    fun x => model_affinity2cluster (model_core2affinity x) ;
  
  model_cores : list core_id := nodupN model_core_list ;
  model_clusters : list cluster_id := nodupN (map fst model_cluster_env) ;
  model_tasks : list task_id := nodupN (map fst model_task_env) ;
  model_resources : list res_id := nodupN (map fst model_resource_env) ;

  model_affinities := nodupN (concat
              (map snd (mapE cluster_affinities model_cluster_env))) ;
  
  tasks : task_id -> option Task := findE model_task_env ;
  resources : res_id -> option Resource := findE model_resource_env ;

  LockPPre := lp_protocol_pre model_lock_protocol ;
  LockPPost := lp_protocol_post model_lock_protocol ;
  model_cluster_pol := lp_cluster_pol model_lock_protocol ;
}. 


(*********************************************************************)

(*** STATE DATASTRUCTURES *)

(** SCHEDULER STATE *)
(* scheduler state type; updated at scheduler activation time *)
Record SchedState : Type := SST {
(* 1: task environment *)                                
  task_env : TEnv ; 

(* 2: job environment *)  
  job_env : JEnv ;
  
(* 3: core environment *)                                
  core_env : CEnv ; 

(* 4: resource environment *)  
  res_env : REnv ;

(* 5: cluster environment *)  
  cluster_env : LEnv ;

(* 6: clock *)
  SchedTime : instant ;

(* 7: preceeding slice duration *)
  LastSlice : duration ;
  
(* 8: model *)
  model : Model ;   

(* DERIVED *)  
  exec_tasks : core_id -> option task_id := mk_exec_tasks core_env ;
  
  currently_executing : cex_type := mk_cur_executing core_env ;

  locking_map : lckm_type := mk_locking_map res_env ;
    
  task_pspec : TPSpec := model_task_pol model ;   

  job_pspec : JPSpec := model_job_pol model ;   
  
  mcores : list core_id := model_cores model ;

  mclusters : list cluster_id := model_clusters model ;

  mtasks : list task_id := model_tasks model ;

  mresources : list res_id := model_resources model ;

  maffinities : list affinity_id := model_affinities model ;
  
  mcore2affinity : core_id -> affinity_id := model_core2affinity model ;

  maffinity2cluster : affinity_id -> cluster_id :=
    model_affinity2cluster model ;

  mcore2cluster : core_id -> cluster_id :=
    model_core2cluster model ;
  
(* full environment *)  
  full_env : FEnv := mkFEnv task_env job_env ;

(* TDMA or FP task priority *)  
  state_task_priority : task_id -> core_id -> option nat :=
    mk_state_task_priority task_pspec ;

  job_ids : list job_id := nodupN (map fst job_env) ;

  prev_time : time := SchedTime - LastSlice ;
}.


(** ABSTRACT SYSTEM STATE *)
(* updated at each time unit *)
Record ModelFrame : Type := MF {
  (* 1: system time *)                                         
  ModelTime : instant ;

  (* 2: next activation *)
  NextAct : time ;

  (* 3: arriving jobs *)
  job_arrivals : arvs_type ;

  (* 4: arriving lock events *)
  res_int_arrivals : larvs_type ;

  (* 5: activation events *)
  act_arrivals : acts_type ;

  (* 6: scheduler state *)
  sched_state : SchedState ;

  (* computed *)
  is_start_frame : bool := eqb ModelTime NextAct ;  
  }.

(*********************************************************************)

Definition RS0 := RS SchedState unit.
Definition OK0 (s: SchedState) := OK SchedState unit tt s. 
Definition Ret0 : SM SchedState unit := fun x => OK SchedState unit tt x.
Definition Error0 : RS SchedState unit := Error SchedState unit None.
Definition Lift0 (f: SchedState -> SchedState) :
  SM SchedState unit := fun x => OK SchedState unit tt (f x).

Definition SM0 := SchedState -> RS SchedState unit.

Notation "A >>> B" := (Seq (Lift0 A) B)
                        (at level 42, left associativity).

Definition SST_tenv_update (ff: SchedState -> RS1 TEnv) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               let menv := ff sst 
               in match menv with
                  | OK _ _ _ tenv => Ret0 (SST tenv x2 x3 x4 x5 x6 x7 x8)
                  | Error1 => Error0 end end. 

Definition SST_jenv_update (ff: SchedState -> RS1 JEnv) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               let menv := ff sst 
               in match menv with
                  | OK _ _ _ jenv => Ret0 (SST x1 jenv x3 x4 x5 x6 x7 x8)
                  | Error1 => Error0 end end. 

Definition SST_cenv_update (ff: SchedState -> RS1 CEnv) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               let menv := ff sst 
               in match menv with
                  | OK _ _ _ cenv => Ret0 (SST x1 x2 cenv x4 x5 x6 x7 x8)
                  | Error1 => Error0 end end. 

Definition SST_renv_update (ff: SchedState -> RS1 REnv) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               let menv := ff sst 
               in match menv with
                  | OK _ _ _ renv => Ret0 (SST x1 x2 x3 renv x5 x6 x7 x8)
                  | Error1 => Error0 end end. 

Definition SST_lenv_update (ff: SchedState -> RS1 LEnv) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               let menv := ff sst 
               in match menv with
                  | OK _ _ _ lenv => Ret0 (SST x1 x2 x3 x4 lenv x6 x7 x8)
                  | Error1 => Error0 end end. 

Definition SST_jenv_cenv_update
           (ff: SchedState -> RS1 (JEnv * CEnv)) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               let menv := ff sst 
               in match menv with
                  | OK _ _ _ (jenv, cenv) =>
                      Ret0 (SST x1 jenv cenv x4 x5 x6 x7 x8)
                  | Error1 => Error0 end end. 


(*********************************************************************)

(*** GENERIC SCHEDULING OPERATIONS *)

(* preempts job, not task *)
Definition preempt_job (c: Core_info) : Core_info :=
  match c with
  | CFI x1 x2 mj _ =>
    match mj with
    | (TJI (Some i) _) => CFI x1 x2 (TJI None None) 0 
    | _ => c end end.

Definition preempt_jobE (c: core_id) (cenv: CEnv) : CEnv :=
  updateF cenv c preempt_job.

Definition preempt_jobs (cenv: CEnv) (cs: list core_id) : CEnv := 
  fold_right preempt_jobE cenv cs.

 
(***** Scheduler INITIALISATION phase **********************************)

(* used to set the active tasks in TDMA initialisation, 
   to the head of the task cluster *)
Definition init_tasks_on_core (ci: Cluster_info) : list task_id :=
  let ts := cls_tasks ci in
  match ts with | x :: xs => [x] | _ => nil end.

(* map each core to its TDMA inititial active task; use nil also for
   error *)
Definition map_init_tasks_on_core (lenv: LEnv) (c: cluster_id) :
  list task_id := findL (mapE init_tasks_on_core lenv) c. 

(* check: the resulting list < cluster in task info *)
Definition init_current_cores (cenv: LEnv) (i: task_id) :
  (list core_id) :=
  map fst (filter (fun x => inList (init_tasks_on_core (snd x)) i) cenv). 

(* computes the task policy at initialisation time *)
Definition comp_init_TaskPolicy (sst : SchedState) (P: TPSpec) :
  TaskPolicy :=
  let tp := state_task_priority sst in
  let mcc := map_init_tasks_on_core (cluster_env sst) in
  let fc := fun _ => mcores sst in
  match P with
  | TDMA bdg => TSP tp bdg mcc 
  | FP prt => TSP tp NoMap fc
  | _ => NoTaskPolicy fc               
  end.                           

(* for FP, TDMA and RR: sets policy, budget and remaining budget
   (using comp_init_...)  *)
Definition init_task_info_policy
           (P: TaskPolicy)
           (tid: task_id) (tinf: Task_info) : Task_info := 
  match tinf with TKI x1 x2 _ _ x5 =>
      TKI x1 x2 (task_priority_asgnm P tid)  
                (task_budget_asgnm P) end.

Definition init_cluster_info_policy
           (P: TaskPolicy)
           (cid: cluster_id) (cinf: Cluster_info) : Cluster_info := 
  match cinf with
    CLS x1 _ _ =>
    (* need to check that cure_current_task < task_cluster,
       otherwise error *)
    CLS x1 (init_active_tasks P cid) (task_budget_asgnm P cid) end.

Definition init_core_info_policy
           (P: TaskPolicy)
           (cid: core_id) (cinf: Core_info) : Core_info := 
  match cinf with
    CFI x1 x2 _ _ =>
    (* need to check that cure_current_task < task_cluster,
       otherwise error *)
    CFI x1 x2 (TJI None None) 0 end.

Definition IMODEL_init_task_policy
           (P: TaskPolicy)
           (env: TEnv) : TEnv :=
  mapE2 (init_task_info_policy P) env.

Definition IMODEL_init_task_policy_core
           (P: TaskPolicy)
           (env: CEnv) : CEnv :=
  mapE2 (init_core_info_policy P) env.

Definition IMODEL_init_task_policy_cluster
           (P: TaskPolicy)
           (env: LEnv) : LEnv :=
  mapE2 (init_cluster_info_policy P) env.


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


(*
Record Model : Type := MM {
  (* 1 - 6: model policies *)                         
  model_task_pol : TPSpec ;
  model_job_pol : JPSpec ;                         
  model_cluster_migr_pol : ClusterMigrPol ;
  model_core_migr_pol : CoreMigrPol ;
  model_lock_protocol : LockProtocol ;
  model_activation_pol : CEnv -> acts_type -> time -> time ;
(*  model_arch_pol : ArchPol ; *)
(*  model_cluster_pol : ClusterPol ; *)

  (* 7: core list *)
  model_arch : Arch ;
(*  model_core_list : list core_id ; *)
  
  (* 8 - 10: environments *)
  model_cluster_env : Envr Cluster ;
  model_task_env : Envr Task ;
  model_resource_env : Envr Resource ;

  (* 11 - 12: maps cores to clusters and affinities *)
(*  model_core2affinity : core_id -> affinity_id ;
  model_affinity2cluster : affinity_id -> cluster_id ;
*) 
 
  (* computed *)
  model_core_list := arch_core_list model_arch ;
  model_core2affinity := arch_core2affinity model_arch ;
  model_affinity2cluster := arch_affinity2cluster model_arch ;
 
  model_core2cluster : core_id -> cluster_id :=
    fun x => model_affinity2cluster (model_core2affinity x) ;
  
  model_cores : list core_id := nodupN model_core_list ;
  model_clusters : list cluster_id := nodupN (map fst model_cluster_env) ;
  model_tasks : list task_id := nodupN (map fst model_task_env) ;
  model_resources : list res_id := nodupN (map fst model_resource_env) ;

  model_affinities := nodupN (concat
              (map snd (mapE cluster_affinities model_cluster_env))) ;
  
  tasks : task_id -> option Task := findE model_task_env ;
  resources : res_id -> option Resource := findE model_resource_env ;

  LockPPre := lp_protocol_pre model_lock_protocol ;
  LockPPost := lp_protocol_post model_lock_protocol ;
  model_cluster_pol := lp_cluster_pol model_lock_protocol ;
}. 
*)

