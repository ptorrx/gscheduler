Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Require Import AuxLib.
Require Import ArrivalData.
Require Import DataStruct.
Require Import DataLib.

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

(* gives the next scheduler activation (relative time), based on
   current time, processor state and activation events *)

Definition activs_type := list (job_id * list (time * time)).

Definition ActBoundPol : Type := CEnv -> activs_type -> time -> duration.

Definition EventActPol : Type := time -> act_type -> bool.

Record ActPol : Type := {
  act_bound_pol : ActBoundPol ;
  event_act_pol : EventActPol 
 }. 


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
                         Some (JFI v1 v2 v3 v4 v5 v6 (NP v3 false)) end end).  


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

Variant Algo : Type := V1 | V2 | V3 | V4 | V5.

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
  (* 9 *)
  model_algorithm : Algo ;
  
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

Record TimeMod : Type := TMM {
(* 1: clock *)
  tmm_SchedTime : instant ;

(* 2: preceeding slice duration *)
  tmm_LastSlice : duration ;

(* 3: next activation *)
  tmm_NextActBound : duration ;                         
}.                             


(** SCHEDULER STATE *)
(* scheduler state type; updated at scheduler activation time *)
Record SchedState (model : Model) : Type := SST {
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

(* 6: time module *)
  time_mod : TimeMod ;   

(* 7: model *)
(*  model : Model ;   *)
  
(* DERIVED *)
  SchedTime := tmm_SchedTime time_mod ;

  LastSlice := tmm_LastSlice time_mod ;

  NextActBound := tmm_NextActBound time_mod ; 
  
  exec_tasks : core_id -> option task_id := mk_exec_tasks core_env ;
  
  currently_executing : cex_type := mk_cur_executing core_env ;

  locking_map : lckm_type := mk_locking_map res_env ;
    
  task_pspec : TPSpec := model_task_pol model ;   

  job_pspec : JPSpec := model_job_pol model ;

  act_pspec : ActPol := model_activation_pol model ;
  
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

  preemptive_sections : list (job_id * (list (time * time))) :=
    mapE preemptive_secs job_env ;
 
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
Record ModelData : Type := MD {
  (* 1: arriving jobs *)
  job_arrivals : arvs_type ;

  (* 2: arriving lock events *)
  res_int_arrivals : larvs_type ;

  (* 3: activation events *)
  act_arrivals : acts_type ;
  }.

(*
Record ActivationMod (MM: Model) : Type := AM {
  (* 1: point in time realtive to the slice start *)
  ASliceTime : duration ; 

  (* 2: next activation *)
  ANextAct : duration                          
  }.                                             
*)

(** ABSTRACT SYSTEM STATE *)
(* updated at each time unit *)
Record ModelFrame (MM: Model) : Type := MF {
  (* 1: system time *)                                         
  model_data : ModelData ; 

  (* 2: scheduler state *)
  sched_state : SchedState MM ;

  (* 3: point in time realtive to the slice start *)
  slice_time : duration ; 

  (* computed *)
  MNextActBound := NextActBound MM sched_state ;

  NLastSlice := LastSlice MM sched_state ;

(*
  NextAct := ANextAct MM activation_mod ;

  SliceTime := ASliceTime MM activation_mod ;
*)  
  LastSchedTime := SchedTime MM sched_state ;

  NextSchedTime := SchedTime MM sched_state + MNextActBound ;

  ModelTime := LastSchedTime + slice_time ;

(*  is_start_frame : bool := eqb NextAct slice_time ;  *)
  }.


(*********************************************************************)

Definition RS0 (MM: Model) := RS (unit * SchedState MM).
Definition OK0 (MM: Model) (s: SchedState MM) :=
  OK (unit * SchedState MM) (tt, s). 
Definition Ret0 (MM: Model) : SM (SchedState MM) unit :=
  fun x => OK (unit * SchedState MM) (tt, x).
Definition Error0 (MM: Model) : RS (unit * SchedState MM) :=
  Error (unit * SchedState MM) None.
Definition Lift0 (MM: Model) (f: SchedState MM -> SchedState MM) :
  SM (SchedState MM) unit := fun x => OK (unit * SchedState MM) (tt, f x).

Definition SM0 (MM: Model) := SchedState MM -> RS (unit * SchedState MM).

Notation "A >>> B" := (Seq (Lift0 A) B)
                        (at level 42, left associativity).

Definition SST_tenv_update (M: Model)
           (ff: SchedState M -> RS TEnv) : SM0 M :=
  fun sst => match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               let menv := ff sst 
               in match menv with
                  | OK _ tenv => Ret0 M (SST M tenv x2 x3 x4 x5 x6)
                  | ErrorN => Error0 M end end. 

Definition SST_jenv_update (M: Model)
           (ff: SchedState M -> RS JEnv) : SM0 M :=
  fun sst => match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               let menv := ff sst 
               in match menv with
                  | OK _ jenv => Ret0 M (SST M x1 jenv x3 x4 x5 x6)
                  | ErrorN => Error0 M end end. 

Definition SST_cenv_update (M: Model)
           (ff: SchedState M -> RS CEnv) : SM0 M :=
  fun sst => match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               let menv := ff sst 
               in match menv with
                  | OK _ cenv => Ret0 M (SST M x1 x2 cenv x4 x5 x6)
                  | ErrorN => Error0 M end end. 

Definition SST_renv_update (M: Model)
           (ff: SchedState M -> RS REnv) : SM0 M :=
  fun sst => match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               let menv := ff sst 
               in match menv with
                  | OK _ renv => Ret0 M (SST M x1 x2 x3 renv x5 x6)
                  | ErrorN => Error0 M end end. 

Definition SST_lenv_update (M: Model)
           (ff: SchedState M -> RS LEnv) : SM0 M :=
  fun sst => match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               let menv := ff sst 
               in match menv with
                  | OK _ lenv => Ret0 M (SST M x1 x2 x3 x4 lenv x6)
                  | ErrorN => Error0 M end end. 

Definition SST_jenv_cenv_update (M: Model)
           (ff: SchedState M -> RS (JEnv * CEnv)) : SM0 M :=
  fun sst => match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               let menv := ff sst 
               in match menv with
                  | OK _ (jenv, cenv) =>
                      Ret0 M (SST M x1 jenv cenv x4 x5 x6)
                  | ErrorN => Error0 M end end. 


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

