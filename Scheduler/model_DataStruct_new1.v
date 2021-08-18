Require Import Nat.
Require Import List.

Require Import utils_BaseAux.
Require Import utils_DecEqAux.
Require Import utils_EnvAux.
Require Import input_ArrivalData_new1.

Import ListNotations.
Import Nat.

(* NOTE: 
1 - move cluster out of Sched_envs.  
2 - add blocked suspension tag.  
3 - check service computation, wrt suspension tag and speed 
4 - in ImmS, replace Core and Cluster with functions from Arch 
5 - make sure parametrisation from locking protocols dooes not get into
the way when there is none (carry on with the abs- approach). 
*)

(* BASE STRUCTURES *)

(*
Definition JEnv : Type -> Type := Env job_id.
1Definition TEnv : Type -> Type := Env task_id.
Definition CEnv : Type -> Type := Env core_id.
Definition LEnv : Type -> Type := Env clus_id.
Definition AEnv : Type -> Type := Env aff_id.
Definition SEnv : Type -> Type := Env sec_id.
Definition REnv : Type -> Type := Env res_id.
Definition LKEnv : Type -> Type := Env (option (sec_id * res_id)).

(* the type of the lock request info of a job: that is, the request,
   the request time, and received service at request time (unvaried at
   granting time) *) 
(* Definition ReqInfo : Type := (list ReqMs * (time * duration)). *)

Definition ReqInfo : Type := REnv ((time * duration) * sec_id).

Definition HeldInfo : Type := REnv (sec_id * time).

Definition LockedInfo : Type := JEnv (sec_id * time).

Definition input_Reqs : duration -> entries_type -> list ReqInfo.

Definition input_Nots : exits_type -> list HeldInfo.
  
Definition Nots_convert : list HeldInfo -> list LockedInfo.
*)

Record ImmS : Type := IMM {
  (* 1 *)                                
  IArch: Arch ;

  ITasks: Tasks ; 
  (*
                          LE_cluster : LEnv Cluster ;
  (* 2 *)                            
  CE_core : CEnv Core ;            
  (* 3 *)                             
  TE_task : TEnv Task ;
  (* 4 *)                          
  RE_res : REnv Resource ;
*)
}.
                              
(* cluster extended with mutable data: the active tasks and the
   remaining task budget (used in task budget-based policies such as
   TDMA). The budget is meant to be the same for all the active
   tasks. In the usual TDMA, there is a single active task at each
   time. *)
Record Clus_envs : Type := L_envs {
  (* 1 *)                                
(*  LE_cluster : LEnv Cluster ; *)
  (* 2 *)
  LE_active : LEnv (task_id -> list aff_id) ;
  (* 3 : task remaining budget *)
  LE_budget : LEnv (task_id -> aff_id -> option duration) ;
}.                            

Record Clus_info : Type := L_info {
  (* 1 *)                                
(*  L_cluster : Cluster ;  *)
  (* 2 *)
  L_active : task_id -> list aff_id ;
  (* 3 *)
  L_budget : task_id -> aff_id -> option duration ;
}.                            

(* mutable core data: cluster; speed; exec data; locally received 
   service *)
Record Core_envs : Type := C_envs {
(*   CE_core : CEnv Core ;            (* 1 *) *)
   CE_task : CEnv (option task_id) ;       (* 2 *)
   CE_job : CEnv (option job_id) ;        (* 3 *)
   CE_service : CEnv duration ;          (* 4 *)                    
(*   CE_speed : CEnv nat ;                (* 5 *)    *)                       
 }.

Record Core_info : Type := C_info {
   C_task : option task_id ;       (* 2 *)
   C_job : option job_id ;        (* 3 *)
   C_service : duration ;          (* 4 *)                    
 }.

(*
Record Core_info : Type := C_info {
(*   C_core : Core ;   *)         (* 1 *)
   C_mut_info : Core_mut_info ;         
   (*   C_speed : nat ;                (* 5 *)  *)

   C_task := CM_task C_mut_info ;
   C_job := CM_job C_mut_info ;
   C_service := CM_service C_mut_info ;
   
(*   C_cluster := core_cluster C_core ;
   C_speed := core_speed C_core ; *)
 }.
*)

(*
(* task extended with mutable data *)
Record Task_envs : Type := T_envs {
  (* 1: the task *)                             
(*  TE_task : TEnv Task ; *)
                               
  (* 2: affinities associated with the task (clusters can be derived,
      and so the cores on which the task can run) *)
  TE_affinities : TEnv (list aff_id) ;  

  (* 3: used for task-based policies; defined for the task clusters,
    to allow for partitioned TDMA *)
  TE_priority : TEnv (clus_id -> option nat) ; 

  (* 4: full budget (used in TDMA); defined for all and only the
     task clusters *)
  TE_budget : TEnv (clus_id -> option duration) ;   
  }.

Record Task_info : Type := T_info {
  (* 1: the task *)                             
(*  T_task : Task ; *)
                               
  (* 2: affinities associated with the task (clusters can be derived,
      and so the cores on which the task can run) *)
  T_affinities : list aff_id ;  

  (* 3: used for task-based policies; defined for the task clusters,
    to allow for partitioned TDMA *)
  T_priority : clus_id -> option nat ; 

  (* 4: full budget (used in TDMA); defined for all and only the
     task clusters *)
  T_budget : clus_id -> option duration ;   
  }.
*)


(* resource extended with mutable data. ri_locked: says whether the
   resource is locked and in case, by which job and from which time
   (lock request granting time). history (for trace consistency
   checking): list of relase notifications annotated with received
   service of the releasing job at release time. *)
Record Res_envs : Type := R_envs {
   RE_reqs : list ReqInfo ;
                              
   RE_locks : list LockInfo ;

(*   RE_hist : REnv (list (NotMs * duration)) ; *)
 }.                             

(*
Record Res_info : Type := R_info {
   R_res : Resource ;
                              
   R_locked : LockedInfos ;

(*   R_hist : list (NotMs * duration) ; *)
 }.                             
*)

(* JOB-RELATED DATA *)

(*
(* lock manager info. *)
Record Lock_envs : Type := LJ_envs {
  (* 1: notice, all access requests must come at the same time *)    
  LJE_reqs : JEnv ReqInfos ; 

  (* 2: locked resources, with granting time *) 
  LJE_held : JEnv HeldInfos ;
  
  (* 3: lock request history - needed for consistency checking *)
(*  LJE_hist : JEnv (list ReqInfo) ;  *)

  (* 4: concurrently blocked jobs; needed for priority inheritance
     protocols *)
(*  LJE_concur : JEnv (list job_id) ; *)
  }.                               

(* lock manager info. *)
Record Lock_info : Type := LJ_info {
  (* 1: notice, all access requests must come at the same time *)    
  LJ_reqs : ReqInfos ; 

  (* 2: locked resources, with granting time *) 
  LJ_held : HeldInfos ;

  (* 3: lock request history - needed for consistency checking *)
(*  LJ_hist : list ReqInfo ; *)

  (* 4: concurrently blocked jobs; needed for priority inheritance
     protocols *)
(*  LJ_concur : list job_id ; *)
  }.                               
*)


(* time manager info *)
Record Time_envs : Type := TJ_envs {
  (* 1: last enqueing time (to define priority in RR) *)
  TJE_last : JEnv (option instant) ;

  (* 2: remaining budget (used in RR) *)
  TJE_budget : JEnv (option duration) ;  
  
  (* 3: received service (used to define priority in LLF) *)
  TJE_service : JEnv duration ;
  }.

Record Time_info : Type := TJ_info {
  (* 1: last enqueing time (to define priority in RR) *)
  TJ_last : option instant ;

  (* 2: remaining budget (used in RR) *)
  TJ_budget : option duration ;  
  
  (* 3: received service (used to define priority in LLF) *)
  TJ_service : duration ;
  }.



(* scheduling manager info *)
Record Sched_envs : Type := SJ_envs {
  (* 1: core on which the job is either arrived, or on which it needs
        to start execution; only used to forbid job-level migration *)
(*  SJE_core : JEnv (option core_id) ;  *)

  (* 1 : affinity to which the job is assigned (notice: this needs to
         be unique and exclusive; given two jobs, either they can run
         on the same set of cores, or the sets they can run on are
         disjoint) *)
  SJE_affinity : JEnv aff_id ;

  (* 2: cluster to which the job is assigned *)
(*  SJE_cluster : JEnv clus_id ; *)
    
  (* 3: job priority, as used with job-based policies *)
  SJE_priority : JEnv (option nat) ;
  
  (* 4: full job budget, as used with RR; initialised by task (or policy) *)
  SJE_budget : JEnv (option duration) ;

  (* 5: NP tag: 1 - preemptible; 2 - suspensible *)
  SJE_nptag : JEnv (option (bool * bool)) ;  
  }.                              


(* job, sync arrival time *) 
Definition TJob : Type := (AJob * time).

Definition LocalPol : Type :=
  JEnv TJob -> JEnv clus_id -> Time_envs -> Res_envs -> nat.

Variant LocalPrior : Type := FP (x: nat) | DP (f: LocalPol).

Variant BlockBeh : Type := Spin | Suspend | Preempt.

Record Sched_info : Type := SJ_info {
  (* 1: core on which the job is either arrived, or on which it needs
        to start execution; only used to forbid job-level migration *)
(*  SJ_core : option core_id ;  *)

  (* 1 : affinity to which the job is assigned (notice: this needs to
         be unique and exclusive; given two jobs, either they can run
         on the same set of cores, or the sets they can run on are
         disjoint) *)
  SJ_affinity : option aff_id ;

  (* 2: cluster to which the job is assigned *)
(*  SJ_cluster : clus_id ; *)

  (* 3: job priority, as used with job-based policies *)
(*  SJ_priority : option LocalPrior ; *)
  
  (* 4: full job budget, as used with RR *)
  SJ_budget : option (option duration) ;

  (* 5: NP tag *)
  SJ_nptag : option bool ;

  SJ_blockbeh : option BlockBeh ;
  }.                              

Record BaseSched_info : Type := BSJ_info {
  (* 1: core on which the job is either arrived, or on which it needs
        to start execution; only used to forbid job-level migration *)
(*  SJ_core : option core_id ;  *)

  (* 1 : affinity to which the job is assigned (notice: this needs to
         be unique and exclusive; given two jobs, either they can run
         on the same set of cores, or the sets they can run on are
         disjoint) *)
  BSJ_priority : (nat * bool) ;

  BSJ_affinity : aff_id ;

  (* 2: cluster to which the job is assigned *)
(*  SJ_cluster : clus_id ; *)

  (* 3: job priority, as used with job-based policies *)
(*  SJ_priority : option LocalPrior ; *)
  
  (* 4: full job budget, as used with RR *)
  BSJ_budget : option duration ;

  (* 5: NP tag *)
  BSJ_nptag : bool ;

  BSJ_blockbeh : BlockBeh ;
  }.                              


(* Critical section priority, used in locking protocols *)
Variant LPPS := TMR (P: option LocalPrior) (S: Sched_info)
                    (d: duration) (t: time)
              | SCT (P: option LocalPrior) (S: Sched_info)
                    (t: time).

Definition CSec_envs := JEnv (LKEnv LPPS).


(*
Record FixedJobInfo : Type := FJ { F_arrival : time ;
                                F_deadline : time ;
                                F_cost : time
                              }.          
*)


(*
Variant TimerP := PT | NPT.

Variant SectionP := PSec | NPSec | PSBoost | PSInherit | PSMigr.
*)


(* Job extended with scheduling info *)
Record Job_envs : Type := J_envs {
  (* 1: immutable job data *)
  JE_job : JEnv TJob ;

  JE_cluster : JEnv clus_id ;                            

  (* MUTABLE *)
  (* 1: SCHEDULING MANAGER *)
  JE_affinity : JEnv aff_id ;                            

  (* 3: LOCK MANAGED *)
(*  JE_lock : JEnv Lock_info ; *)
 
  (* 2: TIME MANAGER *)
  JE_time : Time_envs ; 
  
  (* 3: SCHEDULING AND LOCK MANAGER *)
  JE_csec : JEnv (LKEnv LPPS)
}.                     

(* Job extended with scheduling info *)
Record Job_info : Type := J_info {
  (* 1: immutable job data *)
  J_job : TJob ;

  J_cluster : clus_id ;                            

  (* MUTABLE *)
  (* 2: SCHEDULING MANAGER *)
  J_affinity : aff_id ;                            

  (* 4: LOCK MANAGED *)
(*  J_lock : Lock_info ; *)
 
  (* 3: TIME MANAGER *)
  J_time : Time_info ; 
  
  (* 4: SCHEDULING AND LOCK MANAGER *)
  J_csec : LKEnv LPPS
}.                     


Record TimeMod : Type := TM {
(* 1: clock *)
  TM_time : instant ;

(* 2: preceding slice duration *)
  TM_last : duration ;

(* 3: next activation (bound) *)
  TM_next : duration ;

  (* previous activation *)
  TM_previous : instant := TM_time - TM_last ;
}.                             


Record State {IM: ImmS} := SST {
(*  ST_tenv   : Task_envs ;  *) 
  ST_jenv   : Job_envs ; 
  ST_cenv   : Core_envs ; 
  ST_lenv   : Clus_envs ;  
  ST_renv   : Res_envs ;  
  ST_tm     : TimeMod ;
}.

(**************************************************************************)

(* Cluster env transformations *)

Definition LE_active_UD (tr: LEnv (task_id -> list aff_id) ->
                             LEnv (task_id -> list aff_id))
           (rd: Clus_envs) : Clus_envs :=
  match rd with
  | L_envs x1 x2 => L_envs (tr x1) x2 end.  

(*
Definition LE_active_UD (tr: LEnv (list task_id) -> LEnv (list task_id))
           (rd: Clus_envs) : Clus_envs :=
  match rd with
  | L_envs x1 x2 x3 => L_envs x1 (tr x2) x3 end.  
*)

Definition LE_budget_UD
           (tr: LEnv (task_id -> aff_id -> option duration) ->
                LEnv (task_id -> aff_id -> option duration))
           (rd: Clus_envs) : Clus_envs :=
  match rd with
  | L_envs x1 x2 => L_envs x1 (tr x2) end.  

(*
Definition LE_cluster_MUD {M: Type -> Type} (K: Monad M)
           (tr: LEnv Cluster -> M (LEnv Cluster))
           (rd: Clus_envs) : M Clus_envs :=
  match rd with
  | L_envs x1 x2 x3 =>
    Bind (tr x1) (fun y => Ret (L_envs y x2 x3)) end.  
*)

Definition LE_active_MUD {M: Type -> Type} (K: Monad M)
           (tr: LEnv (task_id -> list aff_id) ->
                M (LEnv (task_id -> list aff_id)))
           (rd: Clus_envs) : M Clus_envs :=
  match rd with
  | L_envs x1 x2 =>
    Bind (tr x1) (fun y => Ret (L_envs y x2)) end.  

Definition LE_budget_MUD {M: Type -> Type} (K: Monad M)
           (tr: LEnv (task_id -> aff_id -> option duration) ->
                M (LEnv (task_id -> aff_id -> option duration)))
           (rd: Clus_envs) : M Clus_envs :=
  match rd with
  | L_envs x1 x2 =>
    Bind (tr x2) (fun y => Ret (L_envs x1 y)) end.  

Definition Clus_info_map (rd: Clus_envs) (i: clus_id) : option Clus_info :=
    match rd with
    | L_envs x1 x2 =>
      match (findE x1 i, findE x2 i) with
                      | (Some y1, Some y2) =>
                            Some (L_info y1 y2)
                      | _ => None end end.          

(************************************************************************)

(* Core env transformation *)
(*
Definition CE_core_UD (tr: CEnv Core -> CEnv Core)
           (rd: Core_envs) : Core_envs :=
  match rd with
  | C_envs x1 x2 x3 => C_envs (tr x1) x2 x3 end.  
*)

Definition CE_task_UD (tr: CEnv (option task_id) -> CEnv (option task_id))
           (rd: Core_envs) : Core_envs :=
  match rd with
  | C_envs x1 x2 x3 => C_envs (tr x1) x2 x3 end.  

Definition CE_job_UD
           (tr: CEnv (option job_id) -> CEnv (option job_id))
           (rd: Core_envs) : Core_envs :=
  match rd with
  | C_envs x1 x2 x3 => C_envs x1 (tr x2) x3 end.  

Definition CE_service_UD (tr: CEnv duration -> CEnv duration)
           (rd: Core_envs) : Core_envs :=
  match rd with
  | C_envs x1 x2 x3 => C_envs x1 x2 (tr x3) end.  

(*
Definition CE_speed_UD
           (tr: CEnv nat -> CEnv nat)
           (rd: Core_envs) : Core_envs :=
  match rd with
  | C_envs x1 x2 x3 x4 x5 => C_envs x1 x2 x3 x4 (tr x5) end.  
*)
(*
Definition CE_core_MUD {M: Type -> Type} (K: Monad M)
           (tr: CEnv Core -> M (CEnv Core))
           (rd: Core_envs) : M Core_envs :=
  match rd with
  | C_envs x1 x2 x3 x4 =>
    Bind (tr x1) (fun y => Ret (C_envs y x2 x3 x4)) end.  
*)

Definition CE_task_MUD {M: Type -> Type} (K: Monad M)
           (tr: CEnv (option task_id) -> M (CEnv (option task_id)))
           (rd: Core_envs) : M Core_envs :=
  match rd with
  | C_envs x1 x2 x3 =>
    Bind (tr x1) (fun y => Ret (C_envs y x2 x3)) end.  

Definition CE_job_MUD {M: Type -> Type} (K: Monad M)
           (tr: CEnv (option job_id) -> M (CEnv (option job_id)))
           (rd: Core_envs) : M Core_envs :=
  match rd with
  | C_envs x1 x2 x3 =>
    Bind (tr x2) (fun y => Ret (C_envs x1 y x3)) end.  

Definition CE_service_MUD {M: Type -> Type} (K: Monad M)
           (tr: CEnv duration -> M (CEnv duration))
           (rd: Core_envs) : M Core_envs :=
  match rd with
  | C_envs x1 x2 x3 =>
    Bind (tr x3) (fun y => Ret (C_envs x1 x2 y)) end.  

(*
Definition CE_speed_MUD {M: Type -> Type} (K: Monad M)
           (tr: CEnv nat -> M (CEnv nat))
           (rd: Core_envs) : M Core_envs :=
  match rd with
  | C_envs x1 x2 x3 x4 x5 =>
    Bind (tr x5) (fun y => Ret (C_envs x1 x2 x3 x4 y)) end.  
*)

Definition Core_info_map (rd: Core_envs) (i: core_id) : option Core_info :=
    match rd with
    | C_envs x1 x2 x3 =>
      match (findE x1 i, findE x2 i, findE x3 i) with
                         | (Some y1, Some y2, Some y3) =>
                            Some (C_info y1 y2 y3)
                         | _ => None end end.          


Definition CE_gen_update 
           (F: forall K V, BDT K -> K -> V -> Env K V -> Env K V)
           (j: core_id) (li: Core_info)
           (rd: Core_envs) : Core_envs :=
  match li with
  | C_info hs hl cn =>
    match rd with
    | C_envs x1 x2 x3 => 
      C_envs (F _ _ _ j hs x1)
              (F _ _ _ j hl x2)
              (F _ _ _ j cn x3)                                       
    end
  end.  

Definition CE_update :=
   CE_gen_update (@updateE).


(************************************************************************)
(*
(* Task env transformations *)
(*
Definition TE_task_UD (tr: TEnv Task -> TEnv Task)
           (rd: Task_envs) : Task_envs :=
  match rd with
  | T_envs x1 x2 x3 x4 => T_envs (tr x1) x2 x3 x4 end.  
*)

Definition TE_affinities_UD
      (tr: TEnv (list aff_id) -> TEnv (list aff_id))
      (rd: Task_envs) : Task_envs :=
  match rd with
  | T_envs x1 x2 x3 => T_envs (tr x1) x2 x3 end.  

Definition TE_priority_UD
      (tr: TEnv (clus_id -> option nat) -> TEnv (clus_id -> option nat))
      (rd: Task_envs) : Task_envs :=
  match rd with
  | T_envs x1 x2 x3 => T_envs x1 (tr x2) x3 end.  

Definition TE_budget_UD
  (tr: TEnv (clus_id -> option duration) -> TEnv (clus_id -> option duration))
  (rd: Task_envs) : Task_envs :=
  match rd with
  | T_envs x1 x2 x3 => T_envs x1 x2 (tr x3) end.  

(*
Definition TE_task_MUD {M: Type -> Type} (K: Monad M)
           (tr: TEnv Task -> M (TEnv Task))
           (rd: Task_envs) : M Task_envs :=
  match rd with
  | T_envs x1 x2 x3 =>
    Bind (tr x1) (fun y => Ret (T_envs y x2 x3)) end.  
*)

Definition TE_affinities_MUD {M: Type -> Type} (K: Monad M)
   (tr: TEnv (list aff_id) -> M (TEnv (list aff_id)))
   (rd: Task_envs) : M Task_envs :=
  match rd with
  | T_envs x1 x2 x3 =>
    Bind (tr x1) (fun y => Ret (T_envs y x2 x3)) end.  

Definition TE_priority_MUD {M: Type -> Type} (K: Monad M)
  (tr: TEnv (clus_id -> option nat) -> M (TEnv (clus_id -> option nat)))
  (rd: Task_envs) : M Task_envs :=
  match rd with
  | T_envs x1 x2 x3 =>
    Bind (tr x2) (fun y => Ret (T_envs x1 y x3)) end.  

Definition TE_budget_MUD {M: Type -> Type} (K: Monad M)
  (tr: TEnv (clus_id -> option duration) ->
                M (TEnv (clus_id -> option duration)))
  (rd: Task_envs) : M Task_envs :=
  match rd with
  | T_envs x1 x2 x3 =>
    Bind (tr x3) (fun y => Ret (T_envs x1 x2 y)) end.  


Definition Task_info_map (rd: Task_envs) (i: task_id) :
  option Task_info := match rd with
    | T_envs x1 x2 x3 =>
      match (findE x1 i, findE x2 i, findE x3 i) with
                         | (Some y1, Some y2, Some y3) =>
                            Some (T_info y1 y2 y3)
                         | _ => None end end.          


Definition TE_gen_update 
           (F: forall K V, BDT K -> K -> V -> Env K V -> Env K V)
           (j: task_id) (li: Task_info)
           (rd: Task_envs) : Task_envs :=
  match li with
  | T_info hs hl cn =>
    match rd with
    | T_envs x1 x2 x3 => 
      T_envs (F _ _ _ j hs x1)
              (F _ _ _ j hl x2)
              (F _ _ _ j cn x3)                                       
    end
  end.  

Definition TE_gen_updateM M (X: Monad M)
           (F: forall K V, BDT K -> K -> V -> Env K V -> M (Env K V))
           (j: task_id) (li: Task_info)
           (rd: Task_envs) : M Task_envs :=
  match li with
  | T_info hs hl cn =>
    match rd with
    | T_envs x1 x2 x3 => 
      Bind3 X T_envs (F _ _ _ j hs x1)
                    (F _ _ _ j hl x2)
                    (F _ _ _ j cn x3)                                       
    end
  end.  

Definition TE_add_new :=
   TE_gen_update (@updateE).

*)
(************************************************************************)

(*        
  match ji with
  | J_info tj sch lk tm cs =>    
    match rd with
    | J_envs x1 x2 x3 x4 x5 => J_envs (tr x1) x2 x3 x4 x5 end.  
*)


(************************************************************************)

(* Sched env transformations *)

(* Definition SJE_core_UD (tr: JEnv (option core_id) -> JEnv (option core_id))
           (rd: Sched_envs) : Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 x5 => SJ_envs (tr x1) x2 x3 x4 x5 end.  
*)

Definition SJE_affinity_UD
      (tr: JEnv aff_id -> JEnv aff_id)
      (rd: Sched_envs) : Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 => SJ_envs (tr x1) x2 x3 x4 end.  

(*
Definition SJE_cluster_UD
      (tr: JEnv clus_id -> JEnv clus_id)
      (rd: Sched_envs) : Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 x5 => SJ_envs x1 (tr x2) x3 x4 x5 end.  
*)

Definition SJE_priority_UD
  (tr: JEnv (option nat) -> JEnv (option nat))
  (rd: Sched_envs) : Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 => SJ_envs x1 (tr x2) x3 x4 end.  

Definition SJE_budget_UD
  (tr: JEnv (option duration) -> JEnv (option duration))
  (rd: Sched_envs) : Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 => SJ_envs x1 x2 (tr x3) x4 end.  

Definition SJE_nptag_UD (tr: JEnv (option (bool * bool)) ->
                             JEnv (option (bool * bool)))
           (rd: Sched_envs) : Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 => SJ_envs x1 x2 x3 (tr x4) end.  


(*
Definition SJE_core_MUD {M: Type -> Type} (K: Monad M)
           (tr: JEnv (option core_id) -> M (JEnv (option core_id)))
           (rd: Sched_envs) : M Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 x5 =>
    Bind (tr x1) (fun y => Ret (SJ_envs y x2 x3 x4 x5)) end.  
*)

Definition SJE_affinity_MUD {M: Type -> Type} (K: Monad M)
      (tr: JEnv aff_id -> M (JEnv aff_id))
      (rd: Sched_envs) : M Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 =>
    Bind (tr x1) (fun y => Ret (SJ_envs y x2 x3 x4)) end.  

(*
Definition SJE_cluster_MUD {M: Type -> Type} (K: Monad M)
      (tr: JEnv clus_id -> M (JEnv clus_id))
      (rd: Sched_envs) : M Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 x5 =>
    Bind (tr x2) (fun y => Ret (SJ_envs x1 y x3 x4 x5)) end.  
*)

Definition SJE_priority_MUD {M: Type -> Type} (K: Monad M)
  (tr: JEnv (option nat) -> M (JEnv (option nat)))
  (rd: Sched_envs) : M Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 =>
    Bind (tr x2) (fun y => Ret (SJ_envs x1 y x3 x4)) end.  

Definition SJE_budget_MUD {M: Type -> Type} (K: Monad M)
  (tr: JEnv (option duration) -> M (JEnv (option duration)))
  (rd: Sched_envs) : M Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 =>
    Bind (tr x3) (fun y => Ret (SJ_envs x1 x2 y x4)) end.  

Definition SJE_core_MUD {M: Type -> Type} (K: Monad M)
           (tr: JEnv (option (bool * bool)) ->
                M (JEnv (option (bool * bool))))
           (rd: Sched_envs) : M Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 =>
    Bind (tr x4) (fun y => Ret (SJ_envs x1 x2 x3 y)) end.  

(*
Definition Sched_info_map (rd: Sched_envs) (i: job_id) : option Sched_info :=
    match rd with
    | SJ_envs x1 x2 x3 x4 =>
      match (findE x1 i, findE x2 i, findE x3 i, findE x4 i) with
                         | (Some y1, Some y2, Some y3, Some y4) =>
                            Some (SJ_info y1 y2 y3 y4)
                         | _ => None end end.          
*)
(*
Definition SJE_gen_updateM M (X: Monad M)
           (F: forall K V, BDT K -> K -> V -> Env K V -> M (Env K V))
           (j: job_id) (li: Sched_info) 
           (rd: Sched_envs) : M Sched_envs :=
  match li with
  | SJ_info c1 c2 c3 c4 =>
    match rd with
    | SJ_envs x1 x2 x3 x4 => 
      Bind4 X SJ_envs (F _ _ _ j c1 x1)
                    (F _ _ _ j c2 x2)
                    (F _ _ _ j c3 x3)
                    (F _ _ _ j c4 x4)
    end
  end.  

Definition SJE_add_new :=
   SJE_gen_updateM RS _ (@env_add_new).
*)
(*
Definition SJE_gen_updateM M (X: Monad M)
           (F: forall K V, BDT K -> K -> V -> Env K V -> M (Env K V))
           (j: job_id) (li: Sched_info) 
           (rd: Sched_envs) : M Sched_envs :=
  match li with
  | SJ_info c1 c2 c3 c4 =>
    match rd with
    | SJ_envs x1 x2 x3 x4 =>
      match (findE x1 j, findE x2 j, findE x3 j, findE x4 j) with
      | (Some y1, Some y2, Some y3, Some y4) =>   
      Bind4 X SJ_envs (F _ _ _ j c1 x1)
                    (F _ _ _ j c2 x2)
                    (F _ _ _ j c3 x3)
                    (F _ _ _ j c4 x4)
    end
  end.  
*)

(************************************************************************)

(* Sched info transformations *)
(*
Definition SJ_core_UD (tr: option core_id -> option core_id)
           (rd: Sched_info) : Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 x5 => SJ_info (tr x1) x2 x3 x4 x5 end.  
*)
Definition SJ_affinity_UD (tr: option aff_id -> option aff_id)
      (rd: Sched_info) : Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 => SJ_info (tr x1) x2 x3 x4 end.  

(*
Definition SJ_cluster_UD (tr: clus_id -> clus_id)
      (rd: Sched_info) : Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 x5 => SJ_info x1 (tr x2) x3 x4 x5 end.  
*)

Definition SJ_budget_UD (tr: option (option duration) ->
                             option (option duration))
  (rd: Sched_info) : Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 => SJ_info x1 (tr x2) x3 x4 end.  

Definition SJ_nptag_UD
  (tr: option bool -> option bool)
  (rd: Sched_info) : Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 => SJ_info x1 x2 (tr x3) x4 end.  

Definition SJ_blockbeh_UD
  (tr: option BlockBeh -> option BlockBeh)
  (rd: Sched_info) : Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 => SJ_info x1 x2 x3 (tr x4) end.  

(*
Definition SJ_core_MUD {M: Type -> Type} (K: Monad M)
           (tr: option core_id -> M (option core_id))
           (rd: Sched_info) : M Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 =>
    Bind (tr x1) (fun y => Ret (SJ_info y x2 x3 x4 x5)) end.  
*)

Definition SJ_affinity_MUD {M: Type -> Type} (K: Monad M)
      (tr: option aff_id -> M (option aff_id))
      (rd: Sched_info) : M Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 =>
    Bind (tr x1) (fun y => Ret (SJ_info y x2 x3 x4)) end.  

(*
Definition SJ_cluster_MUD {M: Type -> Type} (K: Monad M)
      (tr: clus_id -> M clus_id)
      (rd: Sched_info) : M Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 =>
    Bind (tr x2) (fun y => Ret (SJ_info x1 y x3 x4 x5)) end.  
*)

Definition SJ_budget_MUD {M: Type -> Type} (K: Monad M)
  (tr: option (option duration) -> M (option (option duration)))
  (rd: Sched_info) : M Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 =>
    Bind (tr x2) (fun y => Ret (SJ_info x1 y x3 x4)) end.  

Definition SJ_nptag_MUD {M: Type -> Type} (K: Monad M)
  (tr: option bool -> M (option bool))
  (rd: Sched_info) : M Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 =>
    Bind (tr x3) (fun y => Ret (SJ_info x1 x2 y x4)) end.  

Definition SJ_blockbeh_MUD {M: Type -> Type} (K: Monad M)
  (tr: option BlockBeh -> M (option BlockBeh))
  (rd: Sched_info) : M Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 =>
    Bind (tr x4) (fun y => Ret (SJ_info x1 x2 x3 y)) end.  


(************************************************************************)

(* Time env transformations *)

Definition TJE_last_UD (tr: JEnv (option instant) -> JEnv (option instant))
           (rd: Time_envs) : Time_envs :=
  match rd with
  | TJ_envs x1 x2 x3 => TJ_envs (tr x1) x2 x3 end.  

Definition TJE_budget_UD
      (tr: JEnv (option duration) -> JEnv (option duration))
      (rd: Time_envs) : Time_envs :=
  match rd with
  | TJ_envs x1 x2 x3 => TJ_envs x1 (tr x2) x3 end.  

Definition TJE_service_UD
      (tr: JEnv duration -> JEnv duration)
      (rd: Time_envs) : Time_envs :=
  match rd with
  | TJ_envs x1 x2 x3 => TJ_envs x1 x2 (tr x3) end.  


Definition TJE_last_MUD {M: Type -> Type} (K: Monad M)
           (tr: JEnv (option instant) -> M (JEnv (option instant)))
           (rd: Time_envs) : M Time_envs :=
  match rd with
  | TJ_envs x1 x2 x3 =>
    Bind (tr x1) (fun y => Ret (TJ_envs y x2 x3)) end.  

Definition TJE_budget_MUD {M: Type -> Type} (K: Monad M)
      (tr: JEnv (option duration) -> M (JEnv (option duration)))
      (rd: Time_envs) : M Time_envs :=
  match rd with
  | TJ_envs x1 x2 x3 =>
    Bind (tr x2) (fun y => Ret (TJ_envs x1 y x3)) end.  

Definition TJE_service_MUD {M: Type -> Type} (K: Monad M)
      (tr: JEnv duration -> M (JEnv duration))
      (rd: Time_envs) : M Time_envs :=
  match rd with
  | TJ_envs x1 x2 x3 =>
    Bind (tr x3) (fun y => Ret (TJ_envs x1 x2 y)) end.  


Definition Time_info_map (rd: Time_envs) (i: job_id) : option Time_info :=
    match rd with
    | TJ_envs x1 x2 x3 =>
      match (findE x1 i, findE x2 i, findE x3 i) with
                         | (Some y1, Some y2, Some y3) =>
                            Some (TJ_info y1 y2 y3)
                         | _ => None end end.          

Definition TJE_gen_updateM M (X: Monad M)
           (F: forall K V, BDT K -> K -> V -> Env K V -> M (Env K V))
           (j: job_id) (li: Time_info) 
           (rd: Time_envs) : M Time_envs :=
  match li with
  | TJ_info c1 c2 c3 =>
    match rd with
    | TJ_envs x1 x2 x3 => 
      Bind3 X TJ_envs (F _ _ _ j c1 x1)
                    (F _ _ _ j c2 x2)
                    (F _ _ _ j c3 x3)
    end
  end.  

Definition TJE_add_new :=
   TJE_gen_updateM RS _ (@env_add_new).
  

(************************************************************************)

(* Job env transformations *)

Definition JE_job_UD (tr: JEnv TJob -> JEnv TJob)
           (rd: Job_envs) : Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 => J_envs (tr x1) x2 x3 x4 x5 end.  

Definition JE_cluster_UD (tr: JEnv clus_id -> JEnv clus_id)
      (rd: Job_envs) : Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 => J_envs x1 (tr x2) x3 x4 x5 end.  

Definition JE_affinity_UD (tr: JEnv aff_id -> JEnv aff_id)
      (rd: Job_envs) : Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 => J_envs x1 x2 (tr x3) x4 x5 end.  

(*
Definition JE_lock_UD (tr: JEnv Lock_info -> JEnv Lock_info)
      (rd: Job_envs) : Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 => J_envs x1 x2 (tr x3) x4 x5 end.  
*)

Definition JE_time_UD (tr: Time_envs -> Time_envs)
  (rd: Job_envs) : Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 => J_envs x1 x2 x3 (tr x4) x5 end.  

Definition JE_csec_UD (tr: JEnv (LKEnv LPPS) -> JEnv (LKEnv LPPS))
  (rd: Job_envs) : Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 => J_envs x1 x2 x3 x4 (tr x5) end.  


Definition JE_job_MUD {M: Type -> Type} (K: Monad M)
           (tr: JEnv TJob -> M (JEnv TJob))
           (rd: Job_envs) : M Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 =>
    Bind (tr x1) (fun y => Ret (J_envs y x2 x3 x4 x5)) end.  

Definition JE_cluster_MUD {M: Type -> Type} (K: Monad M)
      (tr: JEnv clus_id -> M (JEnv clus_id))
      (rd: Job_envs) : M Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 =>
    Bind (tr x2) (fun y => Ret (J_envs x1 y x3 x4 x5)) end.  

Definition JE_affinity_MUD {M: Type -> Type} (K: Monad M)
      (tr: JEnv aff_id -> M (JEnv aff_id))
      (rd: Job_envs) : M Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 =>
    Bind (tr x3) (fun y => Ret (J_envs x1 x2 y x4 x5)) end.  

(*
Definition JE_lock_MUD {M: Type -> Type} (K: Monad M)
      (tr: JEnv Lock_info -> M (JEnv Lock_info))
      (rd: Job_envs) : M Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 =>
    Bind (tr x3) (fun y => Ret (J_envs x1 x2 y x4 x5)) end.  
*)

Definition JE_time_MUD {M: Type -> Type} (K: Monad M)
     (tr: Time_envs -> M Time_envs)
     (rd: Job_envs) : M Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 =>
    Bind (tr x4) (fun y => Ret (J_envs x1 x2 x3 y x5)) end.  

Definition JE_csec_MUD {M: Type -> Type} (K: Monad M)
           (tr: JEnv (LKEnv LPPS) -> M (JEnv (LKEnv LPPS)))
           (rd: Job_envs) : M Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 =>
    Bind (tr x5) (fun y => Ret (J_envs x1 x2 x3 x4 y)) end.  


Definition Job_info_map (rd: Job_envs) (i: job_id) : option Job_info :=
    match rd with
    | J_envs x1 x2 x3 x4 x5 =>
(*      let sj := Sched_info_map x3 i *)
(*      in let lj := Lock_info_map x3 i *)
      let tj := Time_info_map x4 i                           
      in match (findE x1 i, findE x2 i, findE x3 i, tj, findE x5 i) with
                         | (Some y1, Some y2, Some y3, Some y4, Some y5) =>
                            Some (J_info y1 y2 y3 y4 y5)
                         | _ => None end end.          


(************************************************************************)

(* Job env update *)

(*
Definition JE_job_update (j: job_id) (ji: Job_info) 
           (rd: Job_envs) : RS Job_envs :=
  match ji with
  | J_info tj sch lk tm cs =>    
    match rd with
    | J_envs x1 x2 x3 x4 x5 => J_envs (tr x1) x2 x3 x4 x5 end.  
*)

Definition JE_add_new (j: job_id) (ji: Job_info) 
           (rd: Job_envs) : RS Job_envs :=
  match ji with
  | J_info tj cl sch tm cs =>
    match rd with
    | J_envs x1 x2 x3 x4 x5 => 
      Bind5 RS_Monad J_envs (env_add_new j tj x1)
                    (env_add_new j cl x2)
                    (env_add_new j sch x3)
                    (TJE_add_new j tm x4)
                    (env_add_new j cs x5)
    end
  end.  

Definition JE_delete_one (j: job_id) (rd: Job_envs) : Job_envs :=
    match rd with
    | J_envs x1 x2 x3 x4 x5 =>
      match x4 with
      | (TJ_envs w1 w2 w3) =>   
      J_envs (deleteE x1 j) (deleteE x2 j) (deleteE x3 j)
             (TJ_envs (deleteE w1 j) (deleteE w2 j)
                      (deleteE w3 j))
             (deleteE x5 j) end end.

Definition JE_delete (js: list job_id) (rd: Job_envs) : Job_envs := 
  fold_right JE_delete_one rd js.
  
Definition JE_filter0 (f: Job_envs -> job_id -> bool) (jenv: Job_envs) :
  Job_envs :=
  match jenv with
  | J_envs x1 x2 x3 (TJ_envs v1 v2 v3)
           x5 =>
    let g := filterE1 (f jenv)
    in J_envs (g _ x1) (g _ x2) (g _ x3)
              (TJ_envs (g _ v1) (g _ v2) (g _ v3))
              (g _ x5) end.                

Definition JE_filter IM (f: @State IM -> job_id -> bool) (sst: State) :
  Job_envs :=
  match (ST_jenv sst) with
  | J_envs x1 x2 x3
           (TJ_envs v1 v2 v3)
           x5 =>
    let g := filterE1 (f sst)
    in J_envs (g _ x1) (g _ x2) (g _ x3) 
              (TJ_envs (g _ v1) (g _ v2) (g _ v3))
              (g _ x5) end.                

Definition AJE_filterFP {X: Type} (G: X -> Job_envs)
           (f: X -> job_id -> option bool) (sst: X) :
  Job_envs :=
  match (G sst) with
  | J_envs x1 x2 x3 
           (TJ_envs v1 v2 v3)
           x5 =>
    let g := filterFPE1 (f sst)
    in J_envs (g _ x1) (g _ x2) (g _ x3)
              (TJ_envs (g _ v1) (g _ v2) (g _ v3))
              (g _ x5) end.                

Definition JE_filterFP IM (f: State -> job_id -> option bool)
           (sst: @State IM) :
  Job_envs := AJE_filterFP ST_jenv f sst.

Definition J_filterFP (f: Job_envs -> job_id -> option bool) (env: Job_envs) :
  Job_envs := AJE_filterFP id f env.


Definition JE_filterP (IM: ImmS)
           (f: @State IM -> job_id -> option bool) (sst: State) :
  RS Job_envs :=
  match (ST_jenv sst) with
  | J_envs x1 x2 x3
           (TJ_envs v1 v2 v3)
           x5 =>
    let g := filterPE1 (f sst)
    in Bind5 _ J_envs (g _ x1) (g _ x2) (g _ x3) 
              (Bind3 _ TJ_envs (g _ v1) (g _ v2) (g _ v3))
              (g _ x5) end.                

Definition SST_filter IM (f: @State IM -> job_id -> bool) (sst: State) :
  State :=
  match sst with
  | SST _ x1 x2 x3 x4 x5 => SST IM (JE_filter _ f sst) x2 x3 x4 x5 end.  

Definition SST_filterFP IM (f: State -> job_id -> option bool) (sst: State) :
  State :=
  match sst with
  | SST _ x1 x2 x3 x4 x5 =>
    SST IM (JE_filterFP IM f sst) x2 x3 x4 x5 end.  

(**************************************************************************)

(* Resource env transformations *)

Definition RE_reqs_UD (tr: list ReqInfo -> list ReqInfo)
           (rd: Res_envs) : Res_envs :=
  match rd with
  | R_envs x1 x2 => R_envs (tr x1) x2 end.  

Definition RE_locks_UD
      (tr: list LockInfo -> list LockInfo)
      (rd: Res_envs) : Res_envs :=
  match rd with
  | R_envs x1 x2 => R_envs x1 (tr x2) end.  

(*
Definition RE_hist_UD
      (tr: REnv (list (NotMs * duration)) -> REnv (list (NotMs * duration)))
      (rd: Res_envs) : Res_envs :=
  match rd with
  | R_envs x1 x2 => R_envs x1 x2 (tr x3) end.  
*)

Definition RE_res_MUD {M: Type -> Type} (K: Monad M)
           (tr: list ReqInfo -> M (list ReqInfo))
           (rd: Res_envs) : M Res_envs :=
  match rd with
  | R_envs x1 x2 =>
    Bind (tr x1) (fun y => Ret (R_envs y x2)) end.  

Definition RE_locked_MUD {M: Type -> Type} (K: Monad M)
   (tr: list LockInfo -> M (list LockInfo))
   (rd: Res_envs) : M Res_envs :=
  match rd with
  | R_envs x1 x2 =>
    Bind (tr x2) (fun y => Ret (R_envs x1 y)) end.  

(*
Definition RE_hist_MUD {M: Type -> Type} (K: Monad M)
  (tr: REnv (list (NotMs * duration)) -> M (REnv (list (NotMs * duration))))
  (rd: Res_envs) : M Res_envs :=
  match rd with
  | R_envs x1 x2 x3 =>
    Bind (tr x3) (fun y => Ret (R_envs x1 x2 y)) end.  
*)
(*
Definition Res_info_map (rd: Res_envs) (i: res_id) : option Res_info :=
    match rd with
    | R_envs x1 x2 => match (findE x1 i, findE x2 i) with
                         | (Some y1, Some y2) =>
                            Some (R_info y1 y2)
                         | _ => None end end.          
*)


(*
(* Lock env transformations *)

Definition LJE_reqs_UD (tr: JEnv ReqInfos -> JEnv ReqInfos)
           (rd: Lock_envs) : Lock_envs :=
  match rd with
  | LJ_envs x1 x2 => LJ_envs (tr x1) x2 end.  

Definition LJE_held_UD
      (tr: JEnv HeldInfos -> JEnv HeldInfos)
      (rd: Lock_envs) : Lock_envs :=
  match rd with
  | LJ_envs x1 x2 => LJ_envs x1 (tr x2) end.  

(*
Definition LJE_hist_UD
      (tr: JEnv (list ReqInfo) -> JEnv (list ReqInfo))
      (rd: Lock_envs) : Lock_envs :=
  match rd with
  | LJ_envs x1 x2 x3 x4 => LJ_envs x1 x2 (tr x3) x4 end.  

Definition LJE_concur_UD
  (tr: JEnv (list job_id) -> JEnv (list job_id))
  (rd: Lock_envs) : Lock_envs :=
  match rd with
  | LJ_envs x1 x2 x3 x4 => LJ_envs x1 x2 x3 (tr x4) end.  
*)

Definition LJE_reqs_MUD {M: Type -> Type} (K: Monad M)
           (tr: JEnv ReqInfos -> M (JEnv ReqInfos))
           (rd: Lock_envs) : M Lock_envs :=
  match rd with
  | LJ_envs x1 x2 =>
    Bind (tr x1) (fun y => Ret (LJ_envs y x2)) end.  

Definition LJE_held_MUD {M: Type -> Type} (K: Monad M)
  (tr: JEnv HeldInfos -> M (JEnv HeldInfos))
  (rd: Lock_envs) : M Lock_envs :=
  match rd with
  | LJ_envs x1 x2 =>
    Bind (tr x2) (fun y => Ret (LJ_envs x1 y)) end.  

(*
Definition LJE_hist_MUD {M: Type -> Type} (K: Monad M)
   (tr: JEnv (list ReqInfo) -> M (JEnv (list ReqInfo)))
   (rd: Lock_envs) : M Lock_envs :=
  match rd with
  | LJ_envs x1 x2 x3 x4 =>
    Bind (tr x3) (fun y => Ret (LJ_envs x1 x2 y x4)) end.  

Definition LJE_concur_MUD {M: Type -> Type} (K: Monad M)
  (tr: JEnv (list job_id) -> M (JEnv (list job_id)))
  (rd: Lock_envs) : M Lock_envs :=
  match rd with
  | LJ_envs x1 x2 x3 x4 =>
    Bind (tr x4) (fun y => Ret (LJ_envs x1 x2 x3 y)) end.  
*)

Definition Lock_info_map (rd: Lock_envs) (i: job_id) : option Lock_info :=
    match rd with
    | LJ_envs x1 x2 =>
      match (findE x1 i, findE x2 i) with
                         | (Some y1, Some y2) =>
                            Some (LJ_info y1 y2)
                         | _ => None end end.          

Definition LJE_gen_update 
           (F: forall K V, BDT K -> K -> V -> Env K V -> Env K V)
           (j: job_id) (li: Lock_info)
           (rd: Lock_envs) : Lock_envs :=
  match li with
  | LJ_info rs hs =>
    match rd with
    | LJ_envs x1 x2 => 
      LJ_envs (F _ _ _ j rs x1)
              (F _ _ _ j hs x2)         
    end
  end.  

Definition LJE_gen_updateM M (X: Monad M)
           (F: forall K V, BDT K -> K -> V -> Env K V -> M (Env K V))
           (j: job_id) (li: Lock_info)
           (rd: Lock_envs) : M Lock_envs :=
  match li with
  | LJ_info rs hs =>
    match rd with
    | LJ_envs x1 x2 => 
      Bind2 X LJ_envs (F _ _ _ j rs x1)
                      (F _ _ _ j hs x2)
    end
  end.  

Definition LJE_add_new :=
   LJE_gen_updateM RS _ (@env_add_new).

(*
Definition LJE_update (j: job_id) (li: Lock_info) 
           (rd: Lock_envs) : RS Lock_envs :=
  match li with
  | LJ_info rs hs hl cn =>
    match rd with
    | LJ_envs x1 x2 x3 x4 => 
      Bind4 RS_Monad LJ_envs (env_add_new j rs x1)
                    (env_add_new j hs x2)
                    (env_add_new j hl x3)
                    (env_add_new j cn x4)                                       
    end
  end.  
*)
*)

(************************************************************************)

(* Time module transformations *)

Definition TM_time_UD (tr: instant -> instant)
           (rd: TimeMod) : TimeMod :=
  match rd with
  | TM x1 x2 x3 => TM (tr x1) x2 x3 end.  

Definition TM_last_UD (tr: duration -> duration)
      (rd: TimeMod) : TimeMod :=
  match rd with
  | TM x1 x2 x3 => TM x1 (tr x2) x3 end.  

Definition TM_next_UD (tr: duration -> duration)
      (rd: TimeMod) : TimeMod :=
  match rd with
  | TM x1 x2 x3 => TM x1 x2 (tr x3) end.  


Definition TM_time_MUD {M: Type -> Type} (K: Monad M)
           (tr: instant -> M instant)
           (rd: TimeMod) : M TimeMod :=
  match rd with
  | TM x1 x2 x3 =>
    Bind (tr x1) (fun y => Ret (TM y x2 x3)) end.  

Definition TM_last_MUD {M: Type -> Type} (K: Monad M)
      (tr: duration -> M duration)
      (rd: TimeMod) : M TimeMod :=
  match rd with
  | TM x1 x2 x3 =>
    Bind (tr x2) (fun y => Ret (TM x1 y x3)) end.  

Definition TM_next_MUD {M: Type -> Type} (K: Monad M)
      (tr: duration -> M duration)
      (rd: TimeMod) : M TimeMod :=
  match rd with
  | TM x1 x2 x3 =>
    Bind (tr x3) (fun y => Ret (TM x1 x2 y)) end.  


(************************************************************************)

(* Scheduler state transformations *)
(*
Definition SST_tenv_UD IM (tr: @State IM -> Task_envs)
           (rd: State) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 => SST IM (tr rd) x2 x3 x4 x5 end.  
*)

Definition SST_jenv_UD IM (tr: @State IM -> Job_envs)
      (rd: State) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 => SST IM (tr rd) x2 x3 x4 x5 end.  

Definition SST_cenv_UD IM (tr: @State IM -> Core_envs)
      (rd: State) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 => SST IM x1 (tr rd) x3 x4 x5 end.  

Definition SST_lenv_UD IM (tr: @State IM -> Clus_envs)
  (rd: State) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 => SST IM x1 x2 (tr rd) x4 x5 end.  

Definition SST_renv_UD IM (tr: @State IM -> Res_envs)
  (rd: State) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 => SST IM x1 x2 x3 (tr rd) x5 end.  

Definition SST_tm_UD IM (tr: @State IM -> TimeMod)
  (rd: State) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 => SST IM x1 x2 x3 x4 (tr rd) end.  

(*
Definition SST_tenv_MUD {M: Type -> Type} (K: Monad M) IM
           (tr: @State IM -> M Task_envs)
           (rd: State) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 =>
    Bind (tr rd) (fun y => Ret (SST IM y x2 x3 x4 x5)) end.  
*)

Definition SST_jenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: @State IM -> M Job_envs)
      (rd: State) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 =>
    Bind (tr rd) (fun y => Ret (SST IM y x2 x3 x4 x5)) end.  

Definition SST_cenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: @State IM -> M Core_envs)
      (rd: State) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 =>
    Bind (tr rd) (fun y => Ret (SST IM x1 y x3 x4 x5)) end.  

Definition SST_lenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: @State IM -> M Clus_envs)
      (rd: State) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 =>
    Bind (tr rd) (fun y => Ret (SST IM x1 x2 y x4 x5)) end.  

Definition SST_renv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: @State IM -> M Res_envs)
      (rd: State) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 =>
    Bind (tr rd) (fun y => Ret (SST IM x1 x2 x3 y x5)) end.  

Definition SST_tm_MUD {M: Type -> Type} (K: Monad M) IM 
      (tr: @State IM -> M TimeMod)
      (rd: State) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 =>
    Bind (tr rd) (fun y => Ret (SST IM x1 x2 x3 x4 y)) end.  


(* Scheduler state transformations *)
(*
Definition ST_tenv_UD IM (tr: Task_envs -> Task_envs)
           (rd: @State IM) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM (tr x1) x2 x3 x4 x5 x6 end.  
*)

Definition ST_jenv_UD IM (tr: Job_envs -> Job_envs)
      (rd: @State IM) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 => SST IM (tr x1) x2 x3 x4 x5 end.  

Definition ST_cenv_UD IM (tr: Core_envs -> Core_envs)
      (rd: @State IM) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 => SST IM x1 (tr x2) x3 x4 x5 end.  

Definition ST_lenv_UD IM (tr: Clus_envs -> Clus_envs)
  (rd: @State IM) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 => SST IM x1 x2 (tr x3) x4 x5 end.  

Definition ST_renv_UD IM (tr: Res_envs -> Res_envs)
  (rd: @State IM) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 => SST IM x1 x2 x3 (tr x4) x5 end.  

Definition ST_tm_UD IM (tr: TimeMod -> TimeMod)
  (rd: @State IM) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 => SST IM x1 x2 x3 x4 (tr x5) end.  

(*
Definition ST_tenv_MUD {M: Type -> Type} (K: Monad M) IM
           (tr: Task_envs -> M Task_envs)
           (rd: @State IM) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 =>
    Bind (tr x1) (fun y => Ret (SST IM y x2 x3 x4 x5)) end.  
*)

Definition ST_jenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: Job_envs -> M Job_envs)
      (rd: @State IM) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 =>
    Bind (tr x1) (fun y => Ret (SST IM y x2 x3 x4 x5)) end.  

Definition ST_cenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: Core_envs -> M Core_envs)
      (rd: @State IM) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 =>
    Bind (tr x2) (fun y => Ret (SST IM x1 y x3 x4 x5)) end.  

Definition ST_lenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: Clus_envs -> M Clus_envs)
      (rd: @State IM) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 =>
    Bind (tr x3) (fun y => Ret (SST IM x1 x2 y x4 x5)) end.  

Definition ST_renv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: Res_envs -> M Res_envs)
      (rd: @State IM) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 =>
    Bind (tr x4) (fun y => Ret (SST IM x1 x2 x3 y x5)) end.  

Definition ST_tm_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: TimeMod -> M TimeMod)
      (rd: @State IM) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 =>
    Bind (tr x5) (fun y => Ret (SST IM x1 x2 x3 x4 y)) end.  


(********************************************************************)
