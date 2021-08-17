Require Import Nat.
Require Import List.

Require Import utils_EnvAux.
Require Import utils_BaseAux.
Require Import input_ArrivalData_new1.
Require Import model_DataStruct_new1.
(*
Require Import model_TRecs.
Require Import model_DerDataStruct. 
*)

Import ListNotations.
Import Nat.

(***** MODEL POLICIES *************************************************)

(*
Definition Map_list_ct_image {A B} {X: BDT B}
           (f: A -> list B) (ls: list A) (v: B) : list A :=
  fold_right (fun x ys => if InList (f x) v then x :: ys else ys) nil ls.
*)


(* NOTE: we consider two variants of partitioning with respect to
  global resources. One, based on clusters, gives cluster
  scheduling. The other one constrains global scheduling using
  affinities. *)

(*** ACTIVATION POLICY *********************************************)

(* gives the next scheduler activation (relative time), based on
   current time, processor state and activation events *)

Definition activs_type := list (job_id * list (time * time)).

Definition ActBoundPol : Type := CEnv Job_info -> 
                                 activs_type -> time -> duration.

Definition EventActPol : Type := time -> tevents_type -> bool.

Record ActPol : Type := {
  act_bound_pol : ActBoundPol ;
  event_act_pol : EventActPol 
 }. 


(*** SCHEDULING POLICIES *********************************************)

Definition TaskPriority : Type := task_id -> clus_id -> aff_id -> option nat. 

Definition TaskBudget : Type := task_id -> clus_id -> aff_id -> option nat.

Definition JobPriority : Type := TJob -> Time_info -> task_id -> clus_id ->
                               aff_id -> option nat. 

Definition JobBudget : Type := TJob -> task_id -> clus_id ->
                               aff_id -> option nat. 

Definition InitAffinity : Type := TJob -> task_id -> clus_id -> aff_id.

(*****)
Definition JobAffinity : Type := TJob -> Time_info -> task_id ->
                                 clus_id -> aff_id -> aff_id.

Definition PreemptPolicy : Type := TJob -> Time_info -> task_id ->
                                 clus_id -> aff_id -> bool. 

Variant BlockTag : Type := Spins | Suspends | Preempts.

(* either spins, suspends (no enqueing-budget update), or preempts *)  
Definition SuspendPolicy : Type := TJob -> Time_info -> task_id ->
                                 clus_id -> aff_id -> BlockTag. 

(*****)

(* computes the core service from the first request to the current
time (the scheduler activation). 1st duration - difference between the
two times; 2nd duration - core service already received *)
Definition ServicePolicy : Type := TJob -> Time_info ->
                                   task_id -> core_id -> 
                    list (res_id * sec_id) -> duration -> duration -> duration. 


(* Definition LocalPol : Type := Sched_envs -> Res_envs -> 
option Sched_info. *)

(* protocol post- : parameters need to allow for the recomputation of
the basic priority and budget; notice that we need to store the result
with LPPS, because release notification are going to modify the stack
and so recomputation is unsafe *)
Definition SectionPolicy : Type := JEnv TJob -> Time_envs ->
                        JEnv clus_id -> JEnv aff_id ->
                        Res_envs -> job_id -> LKEnv LPPS -> Sched_info.
(*
Definition SectionPolicy : Type := job_id -> clus_id -> 
                    list (res_id * sec_id) -> LocalPol.
*)

(* protocol pre-: here anything goes, really *)
Definition RequestPriority : Type := Clus_envs -> Core_envs ->
                     Res_envs -> Job_envs -> job_id -> nat.

(* order on clusters; explicitly needed only in locking protocols *)
Definition ClusterPriority : Type := Clus_envs -> clus_id -> nat.

Definition TaskMigrate : Type := Core_envs -> Res_envs -> Job_envs ->
                                      clus_id ->
                                      (task_id -> list aff_id) ->
                                            (task_id -> list aff_id).

Definition JobAffinityMigrate : Type := Core_envs -> Res_envs -> Job_envs ->
                                       job_id -> aff_id.

Definition JobClusterMigrate : Type := Core_envs -> Res_envs -> Job_envs ->
                                       job_id -> clus_id.


Record SchedPolicies := SP {
   task_priority : TaskPriority ;
   task_budget : TaskBudget ;
   job_priority : JobPriority ;
   job_budget : JobBudget ;
   preempt_policy : PreemptPolicy ;
   init_affinity : InitAffinity ;
   job_affinity : JobAffinity ;
}.

Record LockingProtocol := LP {
   req_priority : RequestPriority ;
   section_policy : SectionPolicy ;
   cluster_priority : ClusterPriority;
   suspend_policy : SuspendPolicy ;
   service_policy : ServicePolicy ;
}.

Record LoadBalancing := LB {
   task_migrate : TaskMigrate ;
   job_aff_migrate : JobAffinityMigrate ;
   job_clus_migrate : JobClusterMigrate ;
}.

Variant Algo : Type := V1 | V2 | V3 | V4 | V5.


Record Model : Type := MM {
  (* 1 - 4 *)
(*  model_cluster_env : LEnv Cluster ;
  model_core_env : CEnv Core ;
  model_task_env : TEnv Task ;
  model_resource_env : REnv Resource ;
 *)
  (* 1 *)                           
  model_arch : Arch ;
  (* 2 *)
  model_tasks : Tasks ;                           
  (* 3 *)
  model_activation_pol : ActPol ;
  (* 4 *)
  model_scheduling_pol : SchedPolicies ;
  (* 5 *)
  model_lock_protocol : LockingProtocol ;
  (* 6 *)
  model_load_balancing_pol : LoadBalancing ;
  (* 7 *)
  model_algorithm : Algo ;
  
  (* derived *) 
  model_task_prior := task_priority model_scheduling_pol ;
  model_job_prior := job_priority model_scheduling_pol ;  
  model_task_budget := task_budget model_scheduling_pol ;
  model_job_budget := job_budget model_scheduling_pol ;  

  model_core_list := A_core_list model_arch ;
  model_affinity_list := A_affinity_list model_arch ;
  model_cluster_list := A_cluster_list model_arch ;

(*  model_task_list := Keys _ model_task_env ; *)
  
  model_core2affinities := A_core2affinities model_arch ;
  model_core2cluster := A_core2cluster model_arch ;
}.
  
(*  model_core2cluster : core_id -> clus_id :=
    fun x => model_affinity2cluster (model_core2affinity x) ;
*)  
(*  model_cores : list core_id := nodupN model_core_list ; *)
(*  model_clusters : list clus_id := nodupN (map fst model_cluster_env) ; *)
(*  model_tasks : list task_id := nodupN (map fst model_task_env) ; *)
(*  model_resources : list res_id := nodupN (map fst model_resource_env) ; *)

(*  model_affinities := nodupL _ (concat
              (map snd (mapE cluster_affinities model_cluster_env))) ;
*)
  
(*  tasks : task_id -> option Task := findE model_task_env ; *)
(*  resources : res_id -> option Resource := findE model_resource_env ; *)

(*
  LockPPre := lp_protocol_pre model_lock_protocol ;
  LockPPost := lp_protocol_post model_lock_protocol ;
  model_cluster_pol := lp_cluster_pol model_lock_protocol ;
}. 
*)

(*

(*
(************ OLD ************************************************)

(* task scheduling policies; TDMA requires clusters *)
Variant TPSpec := TDMA (bdg: task_id -> clus_id -> option duration)
                 | FP (prt: task_id -> clus_id -> option nat)
                 | NoTP.

(* job scheduling policies *)
Variant JPSpec := FCFS | EDF
                 | LLF | RR (bdg: task_id -> clus_id -> option duration). 

(* Scheduling policy record *)
Record SchedPol : Type := SchedP { 
                              task_pol : TPSpec ;
                              job_pol : JPSpec ;
  }.                              

(* wrappers and auxiliary definitions *)

Definition No2Map : task_id -> clus_id -> option nat := fun _ _ => None.

Definition NoMap : clus_id -> option nat := fun _ => None.

(* includes task policy info and clustering info *)
Record TaskPolicy := TSP {
       task_priority_asgnm : task_id -> clus_id -> option nat ;
       task_budget_asgnm : task_id -> clus_id -> option nat ;
       init_active_tasks : clus_id -> list task_id ;
}.       

Definition NoTaskPolicy (fc: clus_id -> list task_id) :
  TaskPolicy := TSP No2Map No2Map fc.

(* includes job policy info *)
Record JobPolicy := JSP {
       job_priority_asgnm : job_id -> option nat ;
       job_budget_asgnm : job_id -> option nat ;
}.       

(* defines the task priority in the scheduler state *)
Definition mk_state_task_priority (TP: TPSpec) :
  task_id -> clus_id -> option nat :=
    match TP with
    | TDMA _ => fun _ _ => Some 1   (* check whether neeeded *)
    | FP prt => prt
    | NoTP => No2Map end.
*)

(*** LOCKING PROTOCOL ***********************************************)

(* order on clusters; explicitly needed only in locking protocols *)
Definition ClusterPol : Type := Clus_envs -> clus_id -> nat.

(* protocol_pre: defines priority for lock requests; protocol_post:
   defines job priority in critical section *)
Record LockProtocol : Type := LP {
  (* 1 *)                                
  lp_cluster_pol : ClusterPol ;
  (* 2 *)                                
  lp_protocol_pre : option (Res_envs -> Job_envs -> job_id -> job_id -> bool) ;
  (* 3 *)
  lp_protocol_post : Res_envs -> Job_envs -> job_id -> sec_id -> SEnv LPPS ;
  
  (* computed *)
(*  lp_protocol_post_env : JEnv Job_info -> job_id -> JEnv :=
      fun env i => updateEO env i (lp_protocol_post env i) ;  *)
  }.

Definition cluster_id : Clus_envs -> clus_id -> nat :=
  fun _ x => match x with LId n => n end.
  
Definition NoLP : LockProtocol :=
  LP cluster_id None (fun _ _ _ _ => nil).

(*
Definition NPTrivLP : LockProtocol :=
  LP cluster_id None (fun _ _ x => (x, PSNil) :: ()).
*)
(*
     (fun env x => match (findE env x) with
                   | None => None   
                   | Some ji => 
                     match ji with
                     | J_info v1 v2 v3 v4 v5 =>
                         Some (J_info v1 v2 v3 v4 (NP v2 false)) end end).  
*)

(*** MIGRATION POLICIES ********************************************)

(* load balancing policy, mapping jobs to targets (either clusters,
   affinities or cores), relying on TC (an env for tasks), CC
   (associates each target with the number of scheduled jobs for each
   task), and the current target assignment. *)
Definition MigrPol_old (T: Type) : Type :=
  forall (TC: list (task_id * list T))
           (CC: list (T * list (task_id * nat)))
           (ls: list (job_id * (task_id * T))),
    job_id -> option T.

(* trivial balancing policy *)
Definition noMigration_old T : MigrPol_old T := fun _ _ ls j => 
      findE (map (fun x => (fst x, snd (snd x))) ls) j.           


Definition MigrPol (T: Type) : Type :=
  Clus_envs -> Core_envs -> Task_envs -> Job_envs -> job_id -> option T.

Definition ClusterMigrPol := MigrPol clus_id.
Definition AffinityMigrPol := MigrPol aff_id.
(* Definition CoreMigrPol := MigrPol core_id. *)

Record LoadBalPol : Type := LBPol {
                                cluster_migr_pol : ClusterMigrPol ;
                                affinity_migr_pol : AffinityMigrPol ;
                             (*   core_migr_pol : CoreMigrPol ; *)
                                }.

(*
(* specialization of the target balancing policy *)
Definition TargetReAssgn (gg: TEnv Task_info -> list (task_id * list nat))
           (ff: Job_info -> nat)
           (P: MigrPol nat) (tenv: TEnv Task_info) (env: JEnv Job_info)
           (cs: list nat) (ts: list task_id) : job_id -> option nat :=
  P (gg tenv) (TargetCount ff env cs ts) (TargetAssgn ff env).

Definition TargetReAssgnP (gg: TEnv -> list (task_id * list nat))
           (ff: Job_info -> option nat)
           (P: MigrPol nat) (tenv: TEnv) (env: JEnv)
           (cs: list nat) (ts: list task_id) : job_id -> option nat :=
  P (gg tenv) (TargetCountP ff env cs ts) (TargetAssgnP ff env).

Definition SFI_cluster_update (si: Sched_info)
           (x: clus_id) : Sched_info :=
  match si with
  | SFI z1 z2 z3 z4 z5 => SFI z1 z2 x z4 z5 end.

Definition SFI_affinity_update (si: Sched_info)
           (x: aff_id) : Sched_info :=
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
           (cs: list aff_id) (ts: list task_id) : JEnv :=
  AbsTargetMigrate SFI_affinity_update env (ClusterReAssgn A P tenv env cs ts).

Definition CoreMigrate (A: Arch) (P: CoreMigrPol) (lenv: LEnv)
           (tenv: TEnv) (env: JEnv)
           (cs: list core_id) (ts: list task_id) : JEnv :=
  AbsTargetMigrateP SFI_core_update env (CoreReAssgn A lenv P tenv env cs ts).
*)


(***** THE MODEL including the static information **********************)

Variant Algo : Type := V1 | V2 | V3 | V4 | V5.

(* model providing the immutable information about the policies, and
   by associating identifiers with values (for clusters, tasks, and
   resources). environments are key-value association lists (we
   enforce no duplicates). *)
Record Model : Type := MM {
  (* 1 - 4 *)
(*  model_cluster_env : LEnv Cluster ;
  model_core_env : CEnv Core ;
  model_task_env : TEnv Task ;
  model_resource_env : REnv Resource ;
 *)
  (* 1 *)                           
  model_arch : Arch ;
  (* 2 *)
  model_tasks : Tasks ;                           
  (* 3 *)
  model_activation_pol : ActPol ;
  (* 4 *)
  model_scheduling_pol : SchedPol ;
  (* 5 *)
  model_lock_protocol : LockProtocol ;
  (* 6 *)
  model_load_balancing_pol : LoadBalPol ;
  (* 7 *)
  model_algorithm : Algo ;
  
  (* derived *) 
  model_task_pol : TPSpec := task_pol model_scheduling_pol ;
  model_job_pol : JPSpec := job_pol model_scheduling_pol ;  
  model_core_list := A_core_list model_arch ;
  model_affinity_list := A_affinity_list model_arch ;
  model_cluster_list := A_cluster_list model_arch ;

(*  model_task_list := Keys _ model_task_env ; *)
  
  model_core2affinities := A_core2affinities model_arch ;
  model_core2cluster := A_core2cluster model_arch ;
 
(*  model_core2cluster : core_id -> clus_id :=
    fun x => model_affinity2cluster (model_core2affinity x) ;
*)  
(*  model_cores : list core_id := nodupN model_core_list ; *)
(*  model_clusters : list clus_id := nodupN (map fst model_cluster_env) ; *)
(*  model_tasks : list task_id := nodupN (map fst model_task_env) ; *)
(*  model_resources : list res_id := nodupN (map fst model_resource_env) ; *)

(*  model_affinities := nodupL _ (concat
              (map snd (mapE cluster_affinities model_cluster_env))) ;
*)
  
(*  tasks : task_id -> option Task := findE model_task_env ; *)
(*  resources : res_id -> option Resource := findE model_resource_env ; *)

  LockPPre := lp_protocol_pre model_lock_protocol ;
  LockPPost := lp_protocol_post model_lock_protocol ;
  model_cluster_pol := lp_cluster_pol model_lock_protocol ;
}. 

*)

(*********************************************************************)
(*********************************************************************)
