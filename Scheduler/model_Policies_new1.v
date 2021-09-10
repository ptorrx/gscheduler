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

Definition ActBoundPol : Type :=
  forall IM, ModelData -> @State IM -> duration.

Definition EventActPol : Type := time -> entries_type -> bool.

Record ActPol : Type := {
  act_high_bound_pol : ActBoundPol ;
  act_low_bound_pol : ActBoundPol ;
  event_act_pol : EventActPol 
 }. 


(*** SCHEDULING POLICIES *********************************************)

Definition TaskPriority : Type := Clus_envs -> Task_info ->
                                  task_id -> clus_id -> nat. 

Definition TaskBudget : Type := Clus_envs -> Task_info ->
                                task_id -> clus_id -> option nat.

Definition JobPriority : Type := ImmS -> TimeMod ->
                           TJob -> Time_info -> task_id -> clus_id -> nat. 

Definition JobBudget : Type := TJob -> task_id -> clus_id -> option nat. 

(*
Definition JobBudget : Type := TJob -> task_id -> clus_id ->
                               aff_id -> option nat. 
*)

(* Definition InitAffinity : Type := TJob -> task_id -> clus_id -> aff_id. *)

(*****)
Definition JobCluster : Type := Clus_envs -> TJob -> task_id ->
                                 clus_id -> clus_id.

Definition JobAffinity : Type := TJob -> task_id ->
                                 clus_id -> option aff_id -> aff_id.

Definition PreemptPolicy : Type := TJob -> Time_info -> task_id ->
                                 clus_id -> (bool * bool). 


(* either spins, suspends (no enqueing-budget update), or preempts *)  
Definition SuspendPolicy : Type := TJob -> Time_info -> task_id ->
                                 clus_id -> bool. 

(*
Definition PreemptPolicy : Type := TJob -> Time_info -> task_id ->
                                 clus_id -> aff_id -> bool. 


(* either spins, suspends (no enqueing-budget update), or preempts *)  
Definition SuspendPolicy : Type := TJob -> Time_info -> task_id ->
                                 clus_id -> aff_id -> BlockBeh. 
*)
(*****)
(*
(* computes the core service from the first request to the current
time (the scheduler activation). 1st duration - difference between the
two times; 2nd duration - core service already received *)
*)

(* computes the core service from the first request to the current
time (the scheduler activation). 1st time - preceeding activation; 2nd
time - current time *)
Definition ServicePolicy : Type := (* TJob -> Time_info ->
                                   task_id -> *)
   core_id -> list ReqContent -> time -> time -> duration. 

(* Definition LocalPol : Type := Sched_envs -> Res_envs -> 
option Sched_info. 

Definition LocalPol : Type := TimeMod -> Job_envs -> option Sched_info.
*)

(* protocol post- : parameters need to allow for the recomputation of
the basic priority and budget; notice that we need to store the result
with LPPS, because release notification are going to modify the stack
and so recomputation is unsafe *)
(* NOT NEEDED *)
(*
Definition SectionPolicy : Type :=
                      TimeMod -> Res_envs ->    
                      entries_type -> exits_type ->              
                      JEnv TJob -> Time_envs -> Sched_envs ->
                      JEnv clus_id -> JEnv aff_id ->
                      job_id -> LKEnv LPPS -> LKEnv LPPS.
*)

Definition SectionAffinityPolicy : Type :=
                      TimeMod -> Job_envs -> Res_envs -> ImmS ->        
                      ReqInfo -> option aff_id.

Definition SectionBudgetPolicy : Type :=
                      TimeMod -> Job_envs -> Res_envs -> ImmS ->        
                      ReqInfo -> option duration.

Definition SectionSchedPolicy : Type :=
                      Res_envs -> ImmS ->            
                      ReqInfo -> option LocalPol.
                                                          

(*
Definition SectionPolicy : Type := job_id -> clus_id -> 
                    list (res_id * sec_id) -> LocalPol.
*)

(* protocol pre-: here anything goes, really *)
Definition RequestPriority : Type := list ReqInfo -> option nat.
(*  Clus_envs -> Core_envs ->
                     Res_envs -> Job_envs -> job_id -> nat. *)

Definition BaseIntegratedPriority : Type :=
  (nat * nat) -> nat -> (nat * nat).

Definition IntegratedPriority : Type :=  list ReqInfo ->
                                         (nat * nat) -> (nat * nat).

(* order on clusters; explicitly needed only in locking protocols *)
Definition ClusterPriority : Type := Clus_envs -> clus_id -> nat.

Definition ActiveTaskSwitch : Type := 
                LEnv (task_id -> list aff_id) ->
                          list task_id -> clus_id -> task_id -> list aff_id.

Definition JobAffinityMigrate : Type :=
  Task_envs -> Clus_envs -> Core_envs -> Res_envs -> Job_envs ->
                                       job_id -> aff_id.

Definition JobClusterMigrate : Type :=
  Task_envs -> Clus_envs -> Core_envs -> Res_envs -> Job_envs ->
                                       job_id -> clus_id.


Record SchedPolicies := SP {
   task_priority : TaskPriority ;
   task_budget : TaskBudget ;
   
   active_task_switch : ActiveTaskSwitch ;

   job_affinity : JobAffinity ;
   cluster_affinity : JobCluster ;

   job_priority : JobPriority ;
   job_budget : JobBudget ;
   preempt_policy : PreemptPolicy ;
   suspend_policy : SuspendPolicy ;

   service_policy : ServicePolicy ;                                            
}.

Record LockingProtocol := LP {
   request_priority : RequestPriority ;
   base_integrated_priority : BaseIntegratedPriority ;
                              
   section_affinity_policy : SectionAffinityPolicy ;
   section_budget_policy : SectionBudgetPolicy ;
   section_sched_policy : SectionSchedPolicy ;
   cluster_priority : ClusterPriority;

   integrated_priority : IntegratedPriority :=
    fun rs p =>
     match (request_priority rs) with
     | Some x => base_integrated_priority p x
     | _ => p end ;                                     
}.

Record LoadBalance := LB {
   job_aff_migrate : JobAffinityMigrate ;
   job_clus_migrate : JobClusterMigrate ;
}.


Definition DetPolicy := Job_envs -> 
  list (CEnv job_id) -> option (CEnv job_id).                      

(* Variant Algo : Type := V1 | V2 | V3 | V4 | V5. *)

Record Model : Type := MM {
  (* 1 - 4 *)
(*  model_cluster_env : LEnv Cluster ;
  model_core_env : CEnv Core ;
  model_task_env : TEnv Task ;
  model_resource_env : REnv Resource ;
 *)
  (* 1 *)                           
  model_imms :> ImmS ;
  (* 2 *)  
  (* 3 *)
  model_activation_pol :> ActPol ;
  (* 4 *)
  model_scheduling_pol :> SchedPolicies ;
  (* 5 *)
  model_lock_protocol :> LockingProtocol ;
  (* 6 *)
  model_load_balance :> LoadBalance ;
  (* 7 *)
  model_det_pol :> DetPolicy ;
  
(*   model_algorithm : Algo ;  *)
  
  (* derived *)
(*
  model_arch := IArch model_imms ;
  (* 2 *)
  model_tasks := ITasks model_imms ;                           
  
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
*)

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

(* Auxiliary functions *)
(*
Definition comp_CSched_info (P: LocalPol)
           (senv: Sched_envs) (renv: Res_envs) : nat :=
  P senv renv. 
*)


(*
Fixpoint mk_sched_info_R (C: time -> bool)
         (jobs: JEnv TJob) (cuss: JEnv clus_id)
         (affs: JEnv aff_id) (temps: Time_envs)
         (renv: Res_envs)
         (u: BaseSched_info) (secs: LKEnv LPPS) : BaseSched_info :=
     match secs with
     | nil => u
     | w :: ws => let yy := mk_sched_info_R C jobs cuss affs temps renv u ws
                  in match yy with
                  | BSJ_info pr aff bdg np bb =>
                    let PF := fun P t => match P with
                                         | Some (FP xx) => if (C t) then pr
                                                           else (xx, false)  
                                         | Some (DP K) => if (C t) then pr
                                           else (K jobs cuss temps renv, false)
                                       | _ => pr end       
                    in let SF := fun Q p => match Q with
                                          | SJ_info aff0 bdg0 np0 bb0 =>
                                            BSJ_info p
                                                (option_default aff aff0)   
                                                (option_default bdg bdg0)
                                                (option_default np np0)
                                                (option_default bb bb0) end
                    in match w with
                       | (_, TMR P Q _ t0) => SF Q (PF P t0)
                       | (_, SCT P Q t0) => SF Q (PF P t0) end end end.

(* the true tag means this is the base priority (no sections) *)
Definition Job2BaseSched_info (T: Tasks) (P: SchedPolicies)
           (j: job_id) (jinf: Job_info) : BaseSched_info := 
  let tsk := job_task T j in                        
  match jinf with
  | J_info jj cc aa tms ws =>  
             BSJ_info (job_priority P jj tms tsk cc, true)
                      (job_affinity P jj tsk cc (Some aa))
                      (job_budget P jj tsk cc aa)
                      (preempt_policy P jj tms tsk cc aa)
                      (suspend_policy P jj tms tsk cc aa) end.

Definition new_sched_info_B (T: Tasks) (P: SchedPolicies)
           (env: Job_envs) (renv: Res_envs)
           (j: job_id) (jinf: Job_info) : BaseSched_info :=
  let tsk := job_task T j                         
  in let u := Job2BaseSched_info T P j jinf
  in match jinf with
     | J_info jj cc aa tms ws =>
       match env with
       | J_envs jobs cluss affs times secs =>
              mk_sched_info_R (fun _ => false)
                                    jobs cluss affs times renv u ws
             end end.                

Definition new_sched_info_A (T: Tasks) (P: SchedPolicies)
           (env: Job_envs) (renv: Res_envs)
           (j: job_id) : RS BaseSched_info :=
  let pji := Job_info_map env j
  in match pji with
     | None => Error _ None   
     | Some jinf =>
         OK _ (new_sched_info_B T P env renv j jinf) end.


Definition current_sched_info_B (T: Tasks) (P: SchedPolicies) (tm: TimeMod)
           (env: Job_envs) (renv: Res_envs)
           (j: job_id) (jinf: Job_info) : BaseSched_info :=
  let t := TM_time tm
  in let tsk := job_task T j                         
  in let u := Job2BaseSched_info T P j jinf
  in match jinf with
     | J_info jj cc aa tms ws =>
       match env with
       | J_envs jobs cluss affs times secs =>
              mk_sched_info_R (fun t0 => T_eqb t t0)
                                    jobs cluss affs times renv u ws
     end end.                

Definition current_sched_info_A (T: Tasks) (P: SchedPolicies) (tm: TimeMod)
           (env: Job_envs) (renv: Res_envs)
           (j: job_id) : RS BaseSched_info :=
  let pji := Job_info_map env j 
  in match pji with
     | None => Error _ None   
     | Some jinf =>
        OK _ (current_sched_info_B T P tm env renv j jinf) end.

(* WRONG! *)
(*
Definition prec_sched_info_B (T: Tasks) (P: SchedPolicies)
           (env: Job_envs) (renv: Res_envs)
           (j: job_id) (jinf: Job_info) : BaseSched_info := 
  let tsk := job_task T j                         
  in let u := Job2BaseSched_info T P j jinf
  in match jinf with
     | J_info jj cc aa tms ws =>
       match ws with
       | nil => u
       | _ :: ws1 =>            
         match env with
         | J_envs jobs cluss affs times secs =>
                mk_sched_info_R (fun _ => false)
                                  jobs cluss affs times renv u ws
              end end end.                


Definition prec_sched_info_A (T: Tasks) (P: SchedPolicies)
           (env: Job_envs) (renv: Res_envs)
           (j: job_id) : RS BaseSched_info := 
  let pji := Job_info_map env j 
  in match pji with
     | None => Error _ None   
     | Some jinf =>
        OK _ (prec_sched_info_B T P env renv j jinf) end.
*)        

Definition CurrentPrior (det_prior: job_id -> nat)
           (T: Tasks) (P: SchedPolicies)
           (tm: TimeMod) (env: Job_envs) (renv: Res_envs)
           (j: job_id) (jinf: Job_info) : (option nat * nat * nat) :=
  let cp := current_sched_info_B T P tm env renv j jinf
  in let jpi := BSJ_priority cp                               
  in let jp := fst jpi
  in let dp := det_prior j                    
  in let tsk := job_task T j
  in let l := J_cluster jinf                       
  in let tp := task_priority P tsk l
  in match snd jpi with
     | true => (tp, jp, dp)
     | false => (Some jp, jp, dp) end.            

Definition NewPrior (det_prior: job_id -> nat)
           (T: Tasks) (P: SchedPolicies)
           (env: Job_envs) (renv: Res_envs)
           (j: job_id) (jinf: Job_info) : (option nat * nat * nat) :=
  let cp := new_sched_info_B T P env renv j jinf
  in let jpi := BSJ_priority cp                               
  in let jp := fst jpi
  in let dp := det_prior j                    
  in let tsk := job_task T j
  in let l := J_cluster jinf                       
  in let tp := task_priority P tsk l
  in match snd jpi with
     | true => (tp, jp, dp)
     | false => (Some jp, jp, dp) end.            


(*
           (pk: PriorKind) (TP: TPSpec) (bd: bool) (t: time)
           (l: clus_id)
           (x: job_id) (fi: FInfo) : (option nat * option nat * option nat) :=
  match x with
  | JId n => let ji := JInf fi   
  in AbsP3PriorFI pk (match TP with | NoTP => false | _ => true end) bd
              (switched_on ji t)
              (job_current_priority ji)
              (T_priority (TInf fi) l)
              (job_base_priority ji)
              n end.
*)

(*

                            match vs with
  | nil => u
  | _ :: ws => last_sched_info_A senv renv u ws end. 

Fixpoint base_sched_info_A (senv: Sched_envs) (renv: Res_envs)
         (tm: TimeMod) (u: Sched_info) (vs: LKEnv LPPS) :
  Sched_info := let t := TM_time tm in 
  match vs with
  | nil => u
  | w :: ws => let F := fun P t0 =>
                          let y := last_sched_info_A senv renv u ws
                          in match P senv renv with
                             | Some x => if T_eqb t t0 then y else x 
                             | _ => y end
               in match w with
                  | (_, TMR P _ t0) => F P t0
                  | (_, SCT P t0) => F P t0 end end.


Definition last_sched_info_B (senv: Sched_envs) (renv: Res_envs)
         (u: Job_info) : Sched_info := 
  last_sched_info_A senv renv (J_sched u) (J_csec u). 

Definition prec_sched_info_B (senv: Sched_envs) (renv: Res_envs)
         (u: Job_info) : Sched_info := 
  prec_sched_info_A senv renv (J_sched u) (J_csec u). 

Definition base_sched_info_B (senv: Sched_envs) (renv: Res_envs) 
        (tm: TimeMod) (u: Job_info) : Sched_info := 
  base_sched_info_A senv renv tm (J_sched u) (J_csec u). 
*)

(*********************************************************************)
(*
Definition last_sched_info (senv: Sched_envs) (penv: JEnv (LKEnv LPPS))
                  (renv: Res_envs) 
                  (j: job_id) : option Sched_info :=
  let sf := Sched_info_map senv
  in match (sf j, findE penv j) with
     | (Some x, Some y) => Some (last_sched_info_A senv renv x y)
     | _ => None end.                              
  
Definition prec_sched_info (senv: Sched_envs) (penv: JEnv (LKEnv LPPS))
                  (renv: Res_envs) 
                  (j: job_id) : option Sched_info :=
  let sf := Sched_info_map senv
  in match (sf j, findE penv j) with
     | (Some x, Some y) => Some (prec_sched_info_A senv renv x y)
     | _ => None end.                              

Definition base_sched_info (tm: TimeMod)
           (senv: Sched_envs) (penv: JEnv (LKEnv LPPS)) (renv: Res_envs) 
                  (j: job_id) : option Sched_info :=
  let sf := Sched_info_map senv
  in match (sf j, findE penv j) with
     | (Some x, Some y) => Some (base_sched_info_A senv renv tm x y)
     | _ => None end.                              

Definition baseSchedInfo (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
                  (j: job_id) : option Sched_info :=
   base_sched_info tm (JE_sched jenv) (JE_csec jenv) renv j.        

Definition baseSchedInfoB (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
                  (ji: Job_info) : Sched_info :=
   base_sched_info_B (JE_sched jenv) renv tm ji.        

*)
(************************************************************************)

(*
Definition base_affinity (t: time) (x: Job_info) : aff_id :=
  SJ_affinity (base_sched_info t x).

Definition base_cluster (t: time) (x: Job_info) : clus_id :=
  SJ_cluster (base_sched_info t x).
  
Definition job_base_priority (t: time) (x: Job_info) : option nat :=
  SJ_priority (base_sched_info t x).

Definition job_base_budget (t: time) (x: Job_info) : option duration :=
  SJ_budget (base_sched_info t x).

*)

(*
Fixpoint prec_sched_info_A (t: time) (u: Sched_info) (vs: LKEnv LPPS) :
  Sched_info :=
  match vs with
  | nil => u
  | w :: ws => let y := base_sched_info_A t u ws  
    in match w with
               | (_, TMR _ _) => y 
               | (_, SCT _ x t0) => if T_eqb t t0 then y else x end end.
*)

(*
Fixpoint has_prior_switched (t: time) (vs: SEnv LPPS) : bool :=
  match vs with
  | nil => false
  | (_, TMR _ _) :: ws => has_prior_switched t ws             
  | (_, SCT _ _ t0) :: ws =>
    if T_eqb t t0 then has_prior_switched t ws else true end.

Fixpoint LPPS_on (vs: SEnv LPPS) : bool :=
  match vs with
  | nil => false
  | w :: ws => match w with            
               | (_, PSNil) => LPPS_on ws  
               | (_, NP _ b) => b
               | (_, PSBoost _ b) => b
               | (_, PSInherit _ b) => b
               | (_, PSMigr _ b) => b end end.                     


(*
Definition base_sched_info_A (u: Sched_info) (vs: SEnv LPPS) :
  Sched_info := if (LPPS_on vs) then (current_sched_info_A u vs) else u.
*)

Definition switch_on_last (vs: SEnv LPPS) : SEnv LPPS :=
  match vs with
  | nil => nil
  | w :: ws => match w with           
               | (_, PSNil) => vs   
               | (a, NP x b) => (a, NP x true) :: ws 
               | (a, PSBoost x b) => (a, PSBoost x true) :: ws 
               | (a, PSInherit x b) => (a, PSInherit x true) :: ws
               | (a, PSMigr x b) => (a, PSMigr x true) :: ws end end.  
                                                     
*)

(************* Derived from Job_info ********************************)

  (* scheduling manager *)
(*
Definition current_sched_info (x: Job_info) : Sched_info :=
  current_sched_info_A (J_sched x) (J_csec x).

(*
Definition current_assigned_core (x: Job_info) : option core_id :=
  SJ_core (current_sched_info x).  
*)  

Definition current_affinity (x: Job_info) : aff_id :=
  SJ_affinity (current_sched_info x).

Definition current_cluster (x: Job_info) : clus_id :=
  SJ_cluster (current_sched_info x).
  
Definition job_current_priority (x: Job_info) : option nat :=
  SJ_priority (current_sched_info x).

Definition job_current_budget (x: Job_info) : option duration :=
  SJ_budget (current_sched_info x).

Definition base_sched_info (t: time) (x: Job_info) : Sched_info :=
  base_sched_info_A t (J_sched x) (J_csec x).

(*
Definition base_assigned_core (x: Job_info) : option core_id :=
  SJ_core (base_sched_info x).  
*)

Definition base_affinity (t: time) (x: Job_info) : aff_id :=
  SJ_affinity (base_sched_info t x).

Definition base_cluster (t: time) (x: Job_info) : clus_id :=
  SJ_cluster (base_sched_info t x).
  
Definition job_base_priority (t: time) (x: Job_info) : option nat :=
  SJ_priority (base_sched_info t x).

Definition job_base_budget (t: time) (x: Job_info) : option duration :=
  SJ_budget (base_sched_info t x).

*)


  (* time manager *)
Definition last_ready (x: Job_info) : option instant :=
  TJ_last (J_time x).

Definition rem_budget (x: Job_info) : option duration :=
  TJ_budget (J_time x).  

Definition rec_service (x: Job_info) : duration :=
  TJ_service (J_time x).      

(*
 (* task and event dependent *)
Definition deadline (ti: Task_info) : duration :=
  task_deadline (T_task ti).

Definition cost (ti: Task_info) : duration :=
  task_cost (T_task ti).

Definition task_np_tag (ti: Task_info) : bool :=
  task_NP_bias (T_task ti).

Definition crt_secs (ti: Task_info) : list (sec_id * CSec) :=
  task_crt_secs (T_task ti). 
*)

(*  preemptive_secs : list (time * time) := td_preemptive_secs td_info ; *)
  
  (* lock manager *)
(*
  lock_reqs : option (list ReqMs * (time * duration)) :=
    li_lock_reqs lock_info ;
                               
  request_history : list ReqInfo := li_request_history lock_info;

  held_locks := li_held_locks lock_info ;

  concur_jobs := li_concur_jobs lock_info ;
*)  


(* Functions about critical sections *)

(* returns the locks required by a critical section (implicitly
   related to a job) *)
Definition csec_to_locks (css: list (sec_id * CSec)) (cc: sec_id) :
  list res_id :=
  match (findE css cc) with
  | Some x => cs_locks x
  | None => nil
  end.            

(* resources required by a list of critical sections in a job *)
Definition map_csec_to_locks (css: list (sec_id * CSec))
           (ls: list sec_id) : list res_id := 
  concat (map (csec_to_locks css) ls).

(* TO REINTEGRATE:

Definition resource_reqs (x: Lock_info) (tsk: Task) : list res_id :=
  map_csec_to_locks (task_crt_secs tsk)
                    (match (LJ_reqs x) with
                                | None => nil
                                | Some rs =>             
                                   map_ReqMs2csecs (fst rs) end).



Definition resource_reqs_ji (jenv1: JEnv TJob) (jenv3: JEnv Lock_info)
           (tenv: TEnv Task)
           (x: job_id) : list res_id :=
  match (findE jenv1 x, findE jenv3 x) with
  | (Some y1, Some y3) =>
    let ti := job_task (base_job (fst y1))
    in match (findE tenv ti) with
       | Some tsk => resource_reqs y3 tsk
       | _ => nil end                            
  | _ => nil end.                                      

 *)

Definition entry_locks IM (ti: task_id) :
  sec_id -> list res_id := csec_to_locks (task_crt_secs (ITasks IM) ti).

(*  lock_request_list : list res_id := let mxs := lock_reqs  
  in match mxs with
     | None => nil
     | Some xs => let ys := fst xs
                  in map_ReqMs2ress crt_secs ys end ;
*)

(* TO REINTEGRATE ?

Definition lock_request_time (x: Lock_info) : option time :=
  let mxs := LJ_reqs x  
  in match mxs with
     | None => None
     | Some xs => Some (fst (snd xs)) end.
  
Definition timed_lock_request_list (x: Lock_info) (tsk: Task) :
  list (res_id * time) :=
    map_TimedReqMs2ress (task_crt_secs tsk) (LJ_reqs x).

Definition missing_locks (x: Lock_info) (tsk: Task) :
  list (res_id * time) :=
    let rs0 := timed_lock_request_list x tsk  
    in let rs1 := map fst (LJ_held x)
    in filter (fun x => negb (InList rs1 (fst x))) rs0.                  

Definition first_request_time (x: Lock_info) (tsk: Task) : option time :=
    let ts := map snd (missing_locks x tsk)
    in min_list ts.

*)
  
(* inherited job records *)
(*
  incoming_core : core_id := arrival_core job ;
*)
(*
Definition tjob_task_id (x: TJob) : task_id :=
  job_task (base_job (fst x)).

Definition job_task_id (jr: Job_envs) (j: job_id) : option task_id :=
  option_Bind (findE (JE_job jr) j)
              (fun x => Ret (tjob_task_id x)).

Definition ji_task_id (x: Job_info) : task_id := 
  tjob_task_id (J_job x).
*) 

(*
  (* computed *)
Definition blocked (x: Lock_info) : bool := match (LJ_reqs x) with
                    | nil => false            
                    | _ => true end.
*)

Definition exact_arrival (j: TJob) : time := arrival_time (fst j).

Definition sync_arrival (j: TJob) : time := snd j. 

Definition job_deadline IM (j: job_id) : time :=
  let IT := ITasks IM
  in let ti := job_task IT j
  in task_deadline IT ti.

Definition job_cost IM (j: job_id) : time :=
  let IT := ITasks IM
  in let ti := job_task IT j
  in task_cost IT ti.
  
Definition abs_deadline IM (j: job_id) (tj: TJob) : time :=
  sync_arrival tj + job_deadline IM j.

Definition exact_deadline IM (j: job_id) (tj: TJob) : time :=
  exact_arrival tj + job_deadline IM j.
  
Definition jitter (tj: TJob) : time :=
  sync_arrival tj - exact_arrival tj.

Definition remaining_cost IM (j: job_id) (x: Job_info) :
  duration := job_cost IM j - rec_service x.

Definition latency IM (tm: TimeMod) (j: job_id) (tj: TJob) : duration :=
  abs_deadline IM j tj - (TM_time tm).
  
Definition laxity IM (tm: TimeMod) (j: job_id) (x: Job_info) : duration :=
  latency IM tm j (J_job x) - remaining_cost IM j x.

Definition supp_pending IM (j: job_id) (x: Job_info) : bool :=
  Nat.ltb (rec_service x) (job_cost IM j).

Definition supp_completed IM (j: job_id) (x: Job_info) : bool :=
  negb (supp_pending IM j x).

Definition just_arrived (x: Job_info) : bool :=
  Nat.eqb (rec_service x) 0.

(***************)

Definition completed (ls: compl_type) (x: job_id) : bool :=
  InList (map snd ls) x.

Definition weakly_completed IM (ls: compl_type) (env: Job_envs)
           (x: job_id) : bool :=
  orb (completed ls x) (match (Job_info_map env x) with
                        | Some b => supp_completed IM x b | _ => false end).   


(*
Definition pending_Old (x: Job_info) : bool :=
  Nat.ltb (rec_service x) (job_cost (J_job x)).
*)

(* TO REINTEGRATE :

Definition is_NP (x: LPPS) : bool :=
  match x with
  | NP _ _ => true
  | _ => false end. 

*)

(**********************************************************************)

(** ABSTRACT SYSTEM STATE *)
(* updated at each time unit *)
Record ModelData : Type := MD {
  (* 1: arriving jobs *)
  job_arrivals : arvs_type ;

  (* 2: complete jobs *) 
  complete_jobs : compl_type ;
  
  (* 3: arriving lock requests *)
  req_int : entries_type ;

  (* 4: arriving release notifications *)
  not_int : exits_type ;
  
  (* 5: timer evens *)
  timer_int : tevents_type ;
  }.

(************************************************************************)
(************************************************************************)
(************************************************************************)

(*
Require Import Equality.

Parameter A : Type.
Parameter f : A -> option nat.
Parameter g : forall (a:A)(n:nat), (f a = Some n) -> bool.

Lemma hhh: forall a, match f a as o return (f a = o -> bool) with
          | Some i => g a i
          | None => fun _ => false
          end eq_refl = true -> forall n, (f a = Some n) -> bool.
  intros a m n e. 
  generalize dependent (g a).
  generalize dependent (f a). intros. subst.
  eapply b.
  reflexivity.
Qed.

Lemma hhh0: forall a, match f a as o return (f a = o -> bool) with
          | Some i => g a i
          | None => fun _ => false
          end eq_refl = true -> forall n, (f a = Some n) -> bool.
  intros a m n e. 
  eapply g.
  eapply e.
Qed.

*)
(* Fail rewrite e in m. *)

(*
(* Execution data: used to identify what is executing, job id and task
   id, both optional. With TDMA, the task id may be defined while the
   job id is not.  *)
Record TJ_info : Type := TJI {
   tj_job : option job_id ;
   tj_task : option task_id ;                          
 }.                            
*)

Definition RS0 {IM: ImmS} := RS (@State IM).
Definition OK0 {IM: ImmS} (s: @State IM) := OK _ s. 
Definition Error0 {IM: ImmS} : RS (@State IM) := Error State None.

Definition SM0 {IM: ImmS} := @State IM -> RS (unit * @State IM).

Notation "A >>>' B" := (Seq A B)
                        (at level 42, left associativity).

Notation "A .>>> B" := (Seq (Ret _ A) B)
                        (at level 42, left associativity).

Open Scope type_scope.

Definition SST_jenv_cenv_UD IM (tr: @State IM -> (Job_envs * Core_envs))
      (rd: State) : State :=
  match rd with                            
  | SST _ x1 x2 x3 x4 x5 =>
    let ys := tr rd
    in SST IM (fst ys) (snd ys) x3 x4 x5 end.  

Definition SST_jenv_cenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: @State IM -> M (Job_envs * Core_envs))
      (rd: State) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 =>
    Bind (tr rd) (fun y => Ret (SST IM (fst y) (snd y) x3 x4 x5)) end.  

Definition SST_lenv_cenv_UD IM (tr: State -> (Clus_envs * Core_envs))
      (rd: @State IM) : State :=
  match rd with                            
  | SST _ x1 x2 x3 x4 x5 =>
    let ys := tr rd
    in SST IM x1 (snd ys) (fst ys) x4 x5 end.  

*)

