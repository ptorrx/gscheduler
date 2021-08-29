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
  LE_budget : LEnv (task_id -> option duration) ;
}.                            

Record Clus_info : Type := L_info {
  (* 1 *)                                
(*  L_cluster : Cluster ;  *)
  (* 2 *)
  L_active : task_id -> list aff_id ;
  (* 3 *)
  L_budget : task_id -> option duration ;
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

(* task extended with mutable data *)
Record Task_envs : Type := T_envs {
  (* 1: the task *)                             
(*  TE_task : TEnv Task ; *)
                               
  (* 2: affinities associated with the task (clusters can be derived,
      and so the cores on which the task can run) *)
(*  TE_affinities : TEnv (list aff_id) ;  *)

  (* 3: used for task-based policies; defined for the task clusters,
    to allow for partitioned TDMA *)
  TE_priority : TEnv (clus_id -> nat) ; 

  (* 4: full budget (used in TDMA); defined for all and only the
     task clusters *)
  TE_budget : TEnv (clus_id -> option duration) ;   
  }.

Record Task_info : Type := T_info {
  (* 1: the task *)                             
(*  T_task : Task ; *)
                               
  (* 2: affinities associated with the task (clusters can be derived,
      and so the cores on which the task can run) *)
(*  T_affinities : list aff_id ;  *)

  (* 3: used for task-based policies; defined for the task clusters,
    to allow for partitioned TDMA *)
  T_priority : clus_id -> nat ; 

  (* 4: full budget (used in TDMA); defined for all and only the
     task clusters *)
  T_budget : clus_id -> option duration ;   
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

(* scheduling manager info *)
Record Sched_envs : Type := SJ_envs {
  (* 1: core on which the job is either arrived, or on which it needs
        to start execution; only used to forbid job-level migration *)
(*  SJE_core : JEnv (option core_id) ;  *)

  (* 1 : affinity to which the job is assigned (notice: this needs to
         be unique and exclusive; given two jobs, either they can run
         on the same set of cores, or the sets they can run on are
         disjoint) *)
(*  SJE_affinity : JEnv aff_id ; *)

  (* 2: cluster to which the job is assigned *)
(*  SJE_cluster : JEnv clus_id ; *)
    
  (* 3: job priority, as used with job-based policies; could drop the option *)
  SJE_priority : JEnv nat ;
  
  (* 4: full job budget, as used with RR; initialised by task (or policy) *)
  SJE_budget : JEnv (option duration) ;

  (* 5: NP tag *)
  SJE_nptag : JEnv bool ;

  (* 6: suspend tag *)
  SJE_blockbeh : JEnv BlockBeh ;
  }.                              

Record Sched_info : Type := SJ_info {
  (* 1: core on which the job is either arrived, or on which it needs
        to start execution; only used to forbid job-level migration *)
(*  SJ_core : option core_id ;  *)

  (* 1 : affinity to which the job is assigned (notice: this needs to
         be unique and exclusive; given two jobs, either they can run
         on the same set of cores, or the sets they can run on are
         disjoint) *)
(*  SJ_affinity : aff_id ; *)

  (* 2: cluster to which the job is assigned *)
(*  SJ_cluster : clus_id ; *)

  (* 3: job priority, as used with job-based policies *)
  SJ_priority : nat ;
  
  (* 4: full job budget, as used with RR *)
  SJ_budget : option duration ;

  (* 5: NP tag *)
  SJ_nptag : bool ;

  (* 6: suspend tag *)
  SJ_blockbeh : BlockBeh ;
  }.                              


(* time manager info *)
Record Time_envs : Type := TJ_envs {
  (* 1: last enqueing time (to define priority in RR) *)
  TJE_last : JEnv instant ;

  (* 2: remaining budget (used in RR) *)
  TJE_budget : JEnv duration ;  
  
  (* 3: received service (used to define priority in LLF) *)
  TJE_service : JEnv duration ;
  }.

Record Time_info : Type := TJ_info {
  (* 1: last enqueing time (to define priority in RR) *)
  TJ_last : instant ;

  (* 2: remaining budget (used in RR) *)
  TJ_budget : duration ;  
  
  (* 3: received service (used to define priority in LLF) *)
  TJ_service : duration ;
  }.

(*
Record FixedJobInfo : Type := FJ { F_arrival : time ;
                                F_deadline : time ;
                                F_cost : time
                              }.          
*)

(* job, sync arrival time *) 
Definition TJob : Type := (AJob * time).

(*
Variant TimerP := PT | NPT.

Variant SectionP := PSec | NPSec | PSBoost | PSInherit | PSMigr.
*)


(*
Definition LocalPol : Type := Sched_envs -> Res_envs -> option Sched_info.
*)

(* Definition GLocalPol : Type := job_id -> LocalPol. *)
(*
(* Critical section priority, used in locking protocols *)
Variant LPPS := TMR (* tm: TimerP *) (P: LocalPol) (d: duration) (t: time)
                | SCT (* sc: SectionP *) (P: LocalPol) (t: time).
*)
(*
(* Critical section priority, used in locking protocols *)
Variant LPPS := TMR (P: option LocalPol) (S: Sched_info)
                    (d: duration) (t: time)
              | SCT (P: option LocalPol) (a: option aff_id)
                    (S: Sched_info) (t: time).

Definition CSec_envs := JEnv (LKEnv LPPS).
*)

(* Definition LPPS : Type := (option aff_id * option Sched_info). *)


Record LPPS : Type := CS_info {
  (* 1: core on which the job is either arrived, or on which it needs
        to start execution; only used to forbid job-level migration *)
(*  SJ_core : option core_id ;  *)

  (* 1 : affinity to which the job is assigned (notice: this needs to
         be unique and exclusive; given two jobs, either they can run
         on the same set of cores, or the sets they can run on are
         disjoint) *)
(*  SJ_affinity : aff_id ; *)

  (* 2: cluster to which the job is assigned *)
(*  SJ_cluster : clus_id ; *)

  (* 3: job priority, as used with job-based policies *)
  CS_priority : option nat ;
  
  (* 4: full job budget, as used with RR *)
  CS_budget : option (option duration) ;

  (* 5: NP tag *)
  CS_nptag : option bool ;

  (* 6: suspend tag *)
  CS_blockbeh : option BlockBeh ;
  }.                              


(* Definition LPPS : Type := option Sched_info. *)


(* Job extended with scheduling info *)
Record Job_envs : Type := J_envs {
  (* 1: immutable job data *)
  JE_job : JEnv TJob ;

  JE_cluster : JEnv clus_id ;                            

  JE_affinity : JEnv aff_id ;
  
  (* MUTABLE *)
  (* 1: SCHEDULING MANAGER *)
  JE_sched : Sched_envs ;                            

  (* 3: LOCK MANAGED *)
(*  JE_lock : JEnv Lock_info ; *)
 
  (* 2: TIME MANAGER *)
  JE_time : Time_envs ; 
  
  (* 3: SCHEDULING AND LOCK MANAGER *)
  JE_csec : JEnv LPPS
}.                     

(* Job extended with scheduling info *)
Record Job_info : Type := J_info {
  (* 1: immutable job data *)
  J_job : TJob ;
  
  (* MUTABLE *)
  J_cluster : clus_id ;                            

  J_affinity : aff_id ;

  (* 2: SCHEDULING MANAGER *)
  J_sched : Sched_info ;                            

  (* 4: LOCK MANAGED *)
(*  J_lock : Lock_info ; *)
 
  (* 3: TIME MANAGER *)
  J_time : Time_info ; 
  
  (* 4: SCHEDULING AND LOCK MANAGER *)
  J_csec : LPPS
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


(*************************************************************************)

Definition LocalPol : Type := TimeMod -> Job_envs -> LPPS.

Definition Lock :Type := (job_id * option res_id * (sec_id * time)).

(* 1st time: granting time; 2nd time: scheduler time / timeout *)
Definition LockInfo : Type := (Lock * 
                                (option time *
                                 option aff_id * option LocalPol)).

(* 2nd time: scheduler time *)
Definition SecResLock (r: LockInfo) : bool :=
  match r with
  | (_, Some _, _, (None, _, _)) => true | _ => false end.

Definition SecLock (r: LockInfo) : bool :=
  match r with
  | (_, None, _, (None, _, _)) => true | _ => false end.

(*
Definition SecAccess (r: LockInfo) : bool :=
  match r with
  | (true, ((_, None), _), (_, None, _)) => true | _ => false end.
*)


(* 2nd time: timeout *)
Definition TimedResLock (r: LockInfo) : bool :=
  match r with
  | (_, Some _, _, (Some _, _, _)) => true | _ => false end.
                              
Definition TimedLock (r: LockInfo) : bool :=
  match r with
  | (_, None, _, (Some _, _, _)) => true | _ => false end.

(*
Definition TimedAccess (r: LockInfo) : bool :=
  match r with
  | (false, ((_, None), _), (_, None, _)) => true | _ => false end.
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


(*************************************************************************)
(*
Definition JRSEnv1 : Type -> Type :=
  Env (job_id * option res_id * sec_id).
*)

Definition flatten_NotMs (rm: NotMs) : (option res_id * sec_id * time) :=
  match rm with | RNot x y z => (x, y, z) end.

(* the time tag is the scheduler time at which the resource became
locked (needed to identify the lock) *)
Definition flatten_exit (e: SExit) : list Lock := 
  match e with
  | EXT _ j rns =>
    let ls := map flatten_NotMs rns
    in map (fun x => (j, fst (fst x), (snd (fst x), snd x))) ls
  end.

(*
Definition input_Not {A: Type} (e: A * list SExit) : JEnv HeldInfos :=
  map flatten_exit (snd e).
*)  
 
Definition input_Nots (es: exits_type) : list Lock (* bool *
                               ((job_id * option res_id) *
                                (sec_id * time)) *) :=
  concat (map flatten_exit (concat (map snd es))).
  
(*
Definition Held_convert (ns: job_id * HeldInfos) :
  REnv LockedInfos :=
  let j := fst ns
  in let ls := snd ns              
  in map (fun x => (fst x, (j, snd x))) ls.
*)


Definition ReqContent : Type :=
  (time * (time * (option res_id * sec_id * option duration))).

Definition RReqInfo : Type :=
  (core_id * (job_id * ReqContent)).

Definition reformat_ReqInfo (x: ReqInfo) : RReqInfo :=
  match x with | (j, r, d, (s, t1), (t2, c)) =>
                 (c, (j, (t1, (t2, (r, s, d))))) end.

Definition reformat_ReqInfos (xs : list ReqInfo) : list RReqInfo :=
  map reformat_ReqInfo xs.


(**************************************************************************)

Record State {IM: ImmS} := SST {
  ST_tenv   : Task_envs ;  
  ST_jenv   : Job_envs ; 
  ST_cenv   : Core_envs ; 
  ST_lenv   : Clus_envs ;  
  ST_renv   : Res_envs ;  
  ST_tm     : TimeMod ;
}.

(******************************************************************)

(*** Auxiliary basic functions for environments *)

(* job id list, without duplicates *)
Definition ST_present_jobs IM (sst: @State IM) : list job_id :=
  Keys _ (JE_job (ST_jenv sst)).

(* job id list, without duplicates *)
Definition present_jobs (jenv: Job_envs) : list job_id :=
  Keys _ (JE_job jenv).
(*
  nodupL _ (map fst (JE_job (ST_jenv sst))). *)

Definition present_tasks (IM: ImmS) : list task_id :=
  task_list (ITasks IM).
  
(*  nodupL _ (map fst (TE_task IM)). *)

Definition present_res (IM: ImmS) : list res_id :=
  A_res_list (IArch IM).
  
(*  nodupL _ (map fst (RE_res IM)). *)

Definition present_cores (IM: ImmS) : list core_id :=
  A_core_list (IArch IM).

(*  nodupL _ (map fst (CE_core IM)). *)

Definition present_clusters (IM: ImmS) : list clus_id :=
  A_cluster_list (IArch IM).

(*
  nodupL _ (map fst (LE_cluster IM)). *)


(*
Definition job_id_list (env: JEnv) : list job_id :=
  nodupN (map fst env).
*)

(*** Auxiliary functions for clusters and cores *)
(*
(* return the cores in a given cluster *)
Definition cluster2cores (lenv: LEnv Cluster) (l: clus_id) :
  list core_id :=
  match (findE lenv l) with
  | Some x => cluster_cores x | _ => nil end.

(* return the cores with an affinity in a given cluster *)
Definition affinity2cores (lenv: LEnv Cluster) (l: clus_id)
           (a: aff_id) : list core_id :=
  match (findE lenv l) with
  | Some x => cluster_affinity_cores x a | _ => nil end.
*)

Definition task2affinities (lenv: LEnv (task_id -> list aff_id))
            (t: task_id) (l: clus_id) : list aff_id :=
  match findE lenv l with
  | Some f => f t
  | _ => nil end.                   

Definition task2cores (A: Arch) (lenv: LEnv (task_id -> list aff_id))
           (t: task_id) (l: clus_id) : list core_id :=
  concat (map (fun x => A_location2cores A l x) (task2affinities lenv t l)).


(*
Definition task2affinities (tenv: TEnv (list aff_id))
           (i: task_id) : list aff_id :=
  match findE tenv i with
  | Some bs => bs
  | _ => nil end.                   

Definition task2cores (A: Arch) (tenv: TEnv (list aff_id))
           (i: task_id) : list core_id :=
  match findE tenv i with
  | Some bs => concat (map (A_affinity2cores A) bs)
  | _ => nil end.                   
*)

(*
Definition task2clusters (A: Arch) (tenv: TEnv (list aff_id))
           (i: task_id) : list clus_id :=
  match findE tenv i with
  | Some bs => map (A_affinity2cluster A) bs
  | _ => nil end.                   
*)

Definition TaskAffinities IM (lenv: LEnv (task_id -> list aff_id)) 
  : TEnv (clus_id -> list aff_id) :=
  MapToEnv (task2affinities lenv) (present_tasks IM).

Definition TaskCores IM (A: Arch) (lenv: LEnv (task_id -> list aff_id)) 
  : TEnv (clus_id -> list core_id) :=
  MapToEnv (task2cores A lenv) (present_tasks IM).


(*
Definition TaskAffinities (tenv: TEnv (list aff_id)) 
  : TEnv (list aff_id) :=
  MapToEnv (task2affinities tenv) (map fst tenv).

(*
Definition TaskClusters (A: Arch) (tenv: TEnv (list aff_id)) 
  : TEnv (list clus_id) :=
  MapToEnv (task2clusters A tenv) (map fst tenv).
*)

Definition TaskCores (A: Arch) (tenv: TEnv (list aff_id)) 
  : TEnv (list core_id) :=
  MapToEnv (task2cores A tenv) (map fst tenv).
*)
(*
Definition task_cores (ff: affinity_id -> cluster_id)
           (lenv: LEnv) (ti: Task_info) : list core_id :=
  concat (map (cluster2cores lenv) (map ff (task_affinities ti))).
*)
(*
(* maps tasks to their clusters *)
Definition TaskAffinities (tenv: TEnv) :
  list (task_id * list affinity_id) :=
  mapE task_affinities tenv.

Definition TaskClusters (ff: affinity_id -> cluster_id)
           (tenv: TEnv) : list (task_id * list cluster_id) :=
  mapE (fun x => map ff (task_affinities x)) tenv.

(* maps tasks to their cores *)
Definition TaskCores (ff: affinity_id -> cluster_id)
           (lenv: LEnv) (tenv: TEnv)  :
  list (task_id * list core_id) := mapE (task_cores ff lenv) tenv. 
*)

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
  | L_envs x1 x2 => L_envs (tr x1) x2 end.  
*)
(*
Definition LE_active_UD (tr: LEnv (list task_id) -> LEnv (list task_id))
           (rd: Clus_envs) : Clus_envs :=
  match rd with
  | L_envs x1 x2 x3 => L_envs x1 (tr x2) x3 end.  
*)

Definition LE_budget_UD
           (tr: LEnv (task_id -> option duration) ->
                LEnv (task_id -> option duration))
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

(*
Definition LE_active_MUD {M: Type -> Type} (K: Monad M)
           (tr: LEnv (list task_id) -> M (LEnv (list task_id)))
           (rd: Clus_envs) : M Clus_envs :=
  match rd with
  | L_envs x1 x2 =>
    Bind (tr x1) (fun y => Ret (L_envs y x2)) end.  
*)

Definition LE_budget_MUD {M: Type -> Type} (K: Monad M)
           (tr: LEnv (task_id -> option duration) ->
                M (LEnv (task_id -> option duration)))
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

(* Task env transformations *)
(*
Definition TE_task_UD (tr: TEnv Task -> TEnv Task)
           (rd: Task_envs) : Task_envs :=
  match rd with
  | T_envs x1 x2 x3 x4 => T_envs (tr x1) x2 x3 x4 end.  
*)
(*
Definition TE_affinities_UD
      (tr: TEnv (list aff_id) -> TEnv (list aff_id))
      (rd: Task_envs) : Task_envs :=
  match rd with
  | T_envs x1 x2 x3 => T_envs (tr x1) x2 x3 end.  
*)
Definition TE_priority_UD
      (tr: TEnv (clus_id -> nat) -> TEnv (clus_id -> nat))
      (rd: Task_envs) : Task_envs :=
  match rd with
  | T_envs x1 x2 => T_envs (tr x1) x2 end.  

Definition TE_budget_UD
  (tr: TEnv (clus_id -> option duration) -> TEnv (clus_id -> option duration))
  (rd: Task_envs) : Task_envs :=
  match rd with
  | T_envs x1 x2 => T_envs x1 (tr x2) end.  

(*
Definition TE_task_MUD {M: Type -> Type} (K: Monad M)
           (tr: TEnv Task -> M (TEnv Task))
           (rd: Task_envs) : M Task_envs :=
  match rd with
  | T_envs x1 x2 x3 =>
    Bind (tr x1) (fun y => Ret (T_envs y x2 x3)) end.  
*)
(*
Definition TE_affinities_MUD {M: Type -> Type} (K: Monad M)
   (tr: TEnv (list aff_id) -> M (TEnv (list aff_id)))
   (rd: Task_envs) : M Task_envs :=
  match rd with
  | T_envs x1 x2 x3 =>
    Bind (tr x1) (fun y => Ret (T_envs y x2 x3)) end.  
*)

Definition TE_priority_MUD {M: Type -> Type} (K: Monad M)
  (tr: TEnv (clus_id -> nat) -> M (TEnv (clus_id -> nat)))
  (rd: Task_envs) : M Task_envs :=
  match rd with
  | T_envs x1 x2 =>
    Bind (tr x1) (fun y => Ret (T_envs y x2)) end.  

Definition TE_budget_MUD {M: Type -> Type} (K: Monad M)
  (tr: TEnv (clus_id -> option duration) ->
                M (TEnv (clus_id -> option duration)))
  (rd: Task_envs) : M Task_envs :=
  match rd with
  | T_envs x1 x2 =>
    Bind (tr x2) (fun y => Ret (T_envs x1 y)) end.  


Definition Task_info_map (rd: Task_envs) (i: task_id) :
  option Task_info := match rd with
    | T_envs x1 x2 =>
      match (findE x1 i, findE x2 i) with
                         | (Some y1, Some y2) =>
                            Some (T_info y1 y2)
                         | _ => None end end.          


Definition TE_gen_update 
           (F: forall K V, BDT K -> K -> V -> Env K V -> Env K V)
           (j: task_id) (li: Task_info)
           (rd: Task_envs) : Task_envs :=
  match li with
  | T_info hl cn =>
    match rd with
    | T_envs x1 x2 => 
      T_envs (F _ _ _ j hl x1)
            (F _ _ _ j cn x2)                                       
    end
  end.  

Definition TE_gen_updateM M (X: Monad M)
           (F: forall K V, BDT K -> K -> V -> Env K V -> M (Env K V))
           (j: task_id) (li: Task_info)
           (rd: Task_envs) : M Task_envs :=
  match li with
  | T_info hl cn =>
    match rd with
    | T_envs x1 x2 => 
      Bind2 X T_envs (F _ _ _ j hl x1)
                    (F _ _ _ j cn x2)                                       
    end
  end.  

Definition TE_add_new :=
   TE_gen_update (@updateE).

Definition Task_info_env (rd: Task_envs) (ls: list task_id) :
  TEnv Task_info :=
   PMapToEnv (Task_info_map rd) ls.

Definition Task_info_env0 IM (rd: Task_envs) :
  TEnv Task_info := Task_info_env rd (present_tasks IM).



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

(*
Definition SJE_affinity_UD
      (tr: JEnv aff_id -> JEnv aff_id)
      (rd: Sched_envs) : Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 x5 => SJ_envs (tr x1) x2 x3 x4 x5 end.  
*)

(*
Definition SJE_cluster_UD
      (tr: JEnv clus_id -> JEnv clus_id)
      (rd: Sched_envs) : Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 x5 => SJ_envs x1 (tr x2) x3 x4 x5 end.  
*)

Definition SJE_priority_UD
  (tr: JEnv nat -> JEnv nat)
  (rd: Sched_envs) : Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 => SJ_envs (tr x1) x2 x3 x4 end.  

Definition SJE_budget_UD
  (tr: JEnv (option duration) -> JEnv (option duration))
  (rd: Sched_envs) : Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 => SJ_envs x1 (tr x2) x3 x4 end.  

Definition SJE_nptag_UD (tr: JEnv bool ->
                             JEnv bool)
           (rd: Sched_envs) : Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 => SJ_envs x1 x2 (tr x3) x4 end.  

Definition SJE_blockbeh_UD (tr: JEnv BlockBeh ->
                             JEnv BlockBeh)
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

(*
Definition SJE_affinity_MUD {M: Type -> Type} (K: Monad M)
      (tr: JEnv aff_id -> M (JEnv aff_id))
      (rd: Sched_envs) : M Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 x5 =>
    Bind (tr x1) (fun y => Ret (SJ_envs y x2 x3 x4 x5)) end.  
*)

(*
Definition SJE_cluster_MUD {M: Type -> Type} (K: Monad M)
      (tr: JEnv clus_id -> M (JEnv clus_id))
      (rd: Sched_envs) : M Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 x5 =>
    Bind (tr x2) (fun y => Ret (SJ_envs x1 y x3 x4 x5)) end.  
*)

Definition SJE_priority_MUD {M: Type -> Type} (K: Monad M)
  (tr: JEnv nat -> M (JEnv nat))
  (rd: Sched_envs) : M Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 =>
    Bind (tr x1) (fun y => Ret (SJ_envs y x2 x3 x4)) end.  

Definition SJE_budget_MUD {M: Type -> Type} (K: Monad M)
  (tr: JEnv (option duration) -> M (JEnv (option duration)))
  (rd: Sched_envs) : M Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 =>
    Bind (tr x2) (fun y => Ret (SJ_envs x1 y x3 x4)) end.  

Definition SJE_nptag_MUD {M: Type -> Type} (K: Monad M)
           (tr: JEnv bool ->
                M (JEnv bool))
           (rd: Sched_envs) : M Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 =>
    Bind (tr x3) (fun y => Ret (SJ_envs x1 x2 y x4)) end.  

Definition SJE_blockbeh_MUD {M: Type -> Type} (K: Monad M)
           (tr: JEnv BlockBeh ->
                M (JEnv BlockBeh))
           (rd: Sched_envs) : M Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 =>
    Bind (tr x4) (fun y => Ret (SJ_envs x1 x2 x3 y)) end.  



Definition Sched_info_map (rd: Sched_envs) (i: job_id) : option Sched_info :=
    match rd with
    | SJ_envs x1 x2 x3 x4 =>
      match (findE x1 i, findE x2 i, findE x3 i, findE x4 i) with
                         | (Some y1, Some y2, Some y3, Some y4) =>
                            Some (SJ_info y1 y2 y3 y4)
                         | _ => None end end.          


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


Definition Sched_info_env (rd: Sched_envs) (ls: list job_id) :
  JEnv Sched_info :=
   PMapToEnv (Sched_info_map rd) ls.

Definition Sched_info_env0 (rd: Sched_envs) :
  JEnv Sched_info := Sched_info_env rd (map fst (SJE_priority rd)).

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
(*
Definition SJ_affinity_UD (tr: aff_id -> aff_id)
      (rd: Sched_info) : Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 => SJ_info (tr x1) x2 x3 x4 end.  
*)

(*
Definition SJ_cluster_UD (tr: clus_id -> clus_id)
      (rd: Sched_info) : Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 x5 => SJ_info x1 (tr x2) x3 x4 x5 end.  
*)

Definition SJ_priority_UD (tr: nat -> nat)
  (rd: Sched_info) : Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 => SJ_info (tr x1) x2 x3 x4 end.  

Definition SJ_budget_UD
  (tr: option duration -> option duration)
  (rd: Sched_info) : Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 => SJ_info x1 (tr x2) x3 x4 end.  

Definition SJ_nptag_UD
  (tr: bool -> bool)
  (rd: Sched_info) : Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 => SJ_info x1 x2 (tr x3) x4 end.  

Definition SJ_blockbeh_UD
  (tr: BlockBeh -> BlockBeh)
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

(*
Definition SJ_affinity_MUD {M: Type -> Type} (K: Monad M)
      (tr: aff_id -> M aff_id)
      (rd: Sched_info) : M Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 =>
    Bind (tr x1) (fun y => Ret (SJ_info y x2 x3 x4 x5)) end.  
*)

(*
Definition SJ_cluster_MUD {M: Type -> Type} (K: Monad M)
      (tr: clus_id -> M clus_id)
      (rd: Sched_info) : M Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 =>
    Bind (tr x2) (fun y => Ret (SJ_info x1 y x3 x4 x5)) end.  
*)

Definition SJ_priority_MUD {M: Type -> Type} (K: Monad M)
  (tr: nat -> M nat)
  (rd: Sched_info) : M Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 =>
    Bind (tr x1) (fun y => Ret (SJ_info y x2 x3 x4)) end.  

Definition SJ_budget_MUD {M: Type -> Type} (K: Monad M)
  (tr: option duration -> M (option duration))
  (rd: Sched_info) : M Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 =>
    Bind (tr x2) (fun y => Ret (SJ_info x1 y x3 x4)) end.  

Definition SJ_nptag_MUD {M: Type -> Type} (K: Monad M)
  (tr: bool -> M bool)
  (rd: Sched_info) : M Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 =>
    Bind (tr x3) (fun y => Ret (SJ_info x1 x2 y x4)) end.  

Definition SJ_blockbeh_MUD {M: Type -> Type} (K: Monad M)
  (tr: BlockBeh -> M BlockBeh)
  (rd: Sched_info) : M Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 =>
    Bind (tr x4) (fun y => Ret (SJ_info x1 x2 x3 y)) end.  


(************************************************************************)

(* Time env transformations *)

Definition TJE_last_UD (tr: JEnv instant -> JEnv instant)
           (rd: Time_envs) : Time_envs :=
  match rd with
  | TJ_envs x1 x2 x3 => TJ_envs (tr x1) x2 x3 end.  

Definition TJE_budget_UD
      (tr: JEnv duration -> JEnv duration)
      (rd: Time_envs) : Time_envs :=
  match rd with
  | TJ_envs x1 x2 x3 => TJ_envs x1 (tr x2) x3 end.  

Definition TJE_service_UD
      (tr: JEnv duration -> JEnv duration)
      (rd: Time_envs) : Time_envs :=
  match rd with
  | TJ_envs x1 x2 x3 => TJ_envs x1 x2 (tr x3) end.  


Definition TJE_last_MUD {M: Type -> Type} (K: Monad M)
           (tr: JEnv instant -> M (JEnv instant))
           (rd: Time_envs) : M Time_envs :=
  match rd with
  | TJ_envs x1 x2 x3 =>
    Bind (tr x1) (fun y => Ret (TJ_envs y x2 x3)) end.  

Definition TJE_budget_MUD {M: Type -> Type} (K: Monad M)
      (tr: JEnv duration -> M (JEnv duration))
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


Definition TJE_gen_update
           (F: forall K V, BDT K -> K -> V -> Env K V -> Env K V)
           (j: job_id) (li: Time_info) 
           (rd: Time_envs) : Time_envs :=
  match li with
  | TJ_info c1 c2 c3 =>
    match rd with
    | TJ_envs x1 x2 x3 => 
      TJ_envs (F _ _ _ j c1 x1)
              (F _ _ _ j c2 x2)
              (F _ _ _ j c3 x3)
    end
  end.  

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
  
Definition TJE_update :=
   TJE_gen_update (@updateE).


(************************************************************************)

(* Job env transformations *)

Definition JE_job_UD (tr: JEnv TJob -> JEnv TJob)
           (rd: Job_envs) : Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 x6 => J_envs (tr x1) x2 x3 x4 x5 x6 end.  

Definition JE_cluster_UD (tr: JEnv clus_id -> JEnv clus_id)
      (rd: Job_envs) : Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 x6 => J_envs x1 (tr x2) x3 x4 x5 x6 end.

Definition JE_aff_UD (tr: JEnv aff_id -> JEnv aff_id)
      (rd: Job_envs) : Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 x6 => J_envs x1 x2 (tr x3) x4 x5 x6 end.  

Definition JE_sched_UD (tr: Sched_envs -> Sched_envs)
      (rd: Job_envs) : Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 x6 => J_envs x1 x2 x3 (tr x4) x5 x6 end.  

(*
Definition JE_lock_UD (tr: JEnv Lock_info -> JEnv Lock_info)
      (rd: Job_envs) : Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 => J_envs x1 x2 (tr x3) x4 x5 end.  
*)

Definition JE_time_UD (tr: Time_envs -> Time_envs)
  (rd: Job_envs) : Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 x6 => J_envs x1 x2 x3 x4 (tr x5) x6 end.  

Definition JE_csec_UD (tr: JEnv LPPS -> JEnv LPPS)
  (rd: Job_envs) : Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 x6 => J_envs x1 x2 x3 x4 x5 (tr x6) end.  


Definition JE_job_MUD {M: Type -> Type} (K: Monad M)
           (tr: JEnv TJob -> M (JEnv TJob))
           (rd: Job_envs) : M Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 x6 =>
    Bind (tr x1) (fun y => Ret (J_envs y x2 x3 x4 x5 x6)) end.  

Definition JE_cluster_MUD {M: Type -> Type} (K: Monad M)
      (tr: JEnv clus_id -> M (JEnv clus_id))
      (rd: Job_envs) : M Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 x6 =>
    Bind (tr x2) (fun y => Ret (J_envs x1 y x3 x4 x5 x6)) end.  

Definition JE_affinity_MUD {M: Type -> Type} (K: Monad M)
      (tr: JEnv aff_id -> M (JEnv aff_id))
      (rd: Job_envs) : M Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 x6 =>
    Bind (tr x3) (fun y => Ret (J_envs x1 x2 y x4 x5 x6)) end.  

Definition JE_sched_MUD {M: Type -> Type} (K: Monad M)
      (tr: Sched_envs -> M Sched_envs)
      (rd: Job_envs) : M Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 x6 =>
    Bind (tr x4) (fun y => Ret (J_envs x1 x2 x3 y x5 x6)) end.  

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
  | J_envs x1 x2 x3 x4 x5 x6 =>
    Bind (tr x5) (fun y => Ret (J_envs x1 x2 x3 x4 y x6)) end.  

Definition JE_csec_MUD {M: Type -> Type} (K: Monad M)
           (tr: JEnv LPPS -> M (JEnv LPPS))
           (rd: Job_envs) : M Job_envs :=
  match rd with
  | J_envs x1 x2 x3 x4 x5 x6 =>
    Bind (tr x6) (fun y => Ret (J_envs x1 x2 x3 x4 x5 y)) end.  


Definition Job_info_map (rd: Job_envs) (i: job_id) : option Job_info :=
    match rd with
    | J_envs x1 x2 x3 x4 x5 x6 =>
      let sj := Sched_info_map x4 i
(*      in let lj := Lock_info_map x3 i *)
      in let tj := Time_info_map x5 i                           
      in match (findE x1 i, findE x2 i, findE x3 i, sj, tj, findE x6 i) with
         | (Some y1, Some y2, Some y3, Some y4, Some y5, Some y6) =>
                            Some (J_info y1 y2 y3 y4 y5 y6)
                         | _ => None end end.          


Definition Job_info_env (rd: Job_envs) (ls: list job_id) :
  JEnv Job_info :=
   PMapToEnv (Job_info_map rd) ls.

Definition Job_info_env0 (rd: Job_envs) :
  JEnv Job_info := Job_info_env rd (present_jobs rd).

(*
Definition Job_info_env0 (rd: Job_envs) :
  JEnv Job_info := Job_info_env rd (map fst (JE_job rd)).
*)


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
  | J_info tj cl af sch tm cs =>
    match rd with
    | J_envs x1 x2 x3 x4 x5 x6 => 
      Bind6 RS_Monad J_envs (env_add_new j tj x1)
            (env_add_new j cl x2)
            (env_add_new j af x3)
            (SJE_add_new j sch x4)
            (TJE_add_new j tm x5)
            (env_add_new j cs x6)
    end
  end.  

Definition JE_delete_one (j: job_id) (rd: Job_envs) : Job_envs :=
    match rd with
    | J_envs x1 x2 x3 x4 x5 x6 =>
      match (x4, x5) with
      | (SJ_envs v1 v2 v3 v4, TJ_envs w1 w2 w3) =>   
      J_envs (deleteE j x1) (deleteE j x2) (deleteE j x3)
             (SJ_envs (deleteE j v1) (deleteE j v2)
                      (deleteE j v3) (deleteE j v4))
             (TJ_envs (deleteE j w1) (deleteE j w2)
                      (deleteE j w3))
             (deleteE j x6) end end.

Definition JE_delete (js: list job_id) (rd: Job_envs) : Job_envs := 
  fold_right JE_delete_one rd js.
  
Definition JE_filter0 (f: Job_envs -> job_id -> bool) (jenv: Job_envs) :
  Job_envs :=
  match jenv with
  | J_envs x1 x2 x3 (SJ_envs y1 y2 y3 y4)
           (TJ_envs v1 v2 v3)
           x6 =>
    let g := filterE1 (f jenv)
    in J_envs (g _ x1) (g _ x2) (g _ x3)
              (SJ_envs (g _ y1) (g _ y2) (g _ y3) (g _ y4))
              (TJ_envs (g _ v1) (g _ v2) (g _ v3))
              (g _ x6) end.                

Definition JE_filter IM (f: @State IM -> job_id -> bool) (sst: State) :
  Job_envs :=
  match (ST_jenv sst) with
  | J_envs x1 x2 x3
           (SJ_envs y1 y2 y3 y4)
           (TJ_envs v1 v2 v3)
           x6 =>
    let g := filterE1 (f sst)
    in J_envs (g _ x1) (g _ x2) (g _ x3)
              (SJ_envs (g _ y1) (g _ y2) (g _ y3) (g _ y4))
              (TJ_envs (g _ v1) (g _ v2) (g _ v3))
              (g _ x6) end.                

Definition AJE_filterFP {X: Type} (G: X -> Job_envs)
           (f: X -> job_id -> option bool) (sst: X) :
  Job_envs :=
  match (G sst) with
  | J_envs x1 x2 x3
           (SJ_envs y1 y2 y3 y4)
           (TJ_envs v1 v2 v3)
           x6 =>
    let g := filterFPE1 (f sst)
    in J_envs (g _ x1) (g _ x2) (g _ x3)
              (SJ_envs (g _ y1) (g _ y2) (g _ y3) (g _ y4))
              (TJ_envs (g _ v1) (g _ v2) (g _ v3))
              (g _ x6) end.                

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
           (SJ_envs y1 y2 y3 y4)
           (TJ_envs v1 v2 v3)
           x6 =>
    let g := filterPE1 (f sst)
    in Bind6 _ J_envs (g _ x1) (g _ x2) (g _ x3)
              (Bind4 _ SJ_envs (g _ y1) (g _ y2) (g _ y3) (g _ y4))
              (Bind3 _ TJ_envs (g _ v1) (g _ v2) (g _ v3))
              (g _ x6) end.                

Definition SST_filter IM (f: @State IM -> job_id -> bool) (sst: State) :
  State :=
  match sst with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM x1 (JE_filter _ f sst) x3 x4 x5 x6 end.  

Definition SST_filterFP IM (f: State -> job_id -> option bool) (sst: State) :
  State :=
  match sst with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    SST IM x1 (JE_filterFP IM f sst) x3 x4 x5 x6 end.  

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

Definition SST_tenv_UD IM (tr: @State IM -> Task_envs)
           (rd: State) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM (tr rd) x2 x3 x4 x5 x6 end.  

Definition SST_jenv_UD IM (tr: @State IM -> Job_envs)
      (rd: State) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM x1 (tr rd) x3 x4 x5 x6 end.  

Definition SST_cenv_UD IM (tr: @State IM -> Core_envs)
      (rd: State) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM x1 x2 (tr rd) x4 x5 x6 end.  

Definition SST_lenv_UD IM (tr: @State IM -> Clus_envs)
  (rd: State) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM x1 x2 x3 (tr rd) x5 x6 end.  

Definition SST_renv_UD IM (tr: @State IM -> Res_envs)
  (rd: State) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM x1 x2 x3 x4 (tr rd) x6 end.  

Definition SST_tm_UD IM (tr: @State IM -> TimeMod)
  (rd: State) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM x1 x2 x3 x4 x5 (tr rd) end.  


Definition SST_tenv_MUD {M: Type -> Type} (K: Monad M) IM
           (tr: @State IM -> M Task_envs)
           (rd: State) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr rd) (fun y => Ret (SST IM y x2 x3 x4 x5 x6)) end.  

Definition SST_jenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: @State IM -> M Job_envs)
      (rd: State) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr rd) (fun y => Ret (SST IM x1 y x3 x4 x5 x6)) end.  

Definition SST_cenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: @State IM -> M Core_envs)
      (rd: State) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr rd) (fun y => Ret (SST IM x1 x2 y x4 x5 x6)) end.  

Definition SST_lenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: @State IM -> M Clus_envs)
      (rd: State) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr rd) (fun y => Ret (SST IM x1 x2 x3 y x5 x6)) end.  

Definition SST_renv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: @State IM -> M Res_envs)
      (rd: State) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr rd) (fun y => Ret (SST IM x1 x2 x3 x4 y x6)) end.  

Definition SST_tm_MUD {M: Type -> Type} (K: Monad M) IM 
      (tr: @State IM -> M TimeMod)
      (rd: State) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr rd) (fun y => Ret (SST IM x1 x2 x3 x4 x5 y)) end.  


(* Scheduler state transformations *)

Definition ST_tenv_UD IM (tr: Task_envs -> Task_envs)
           (rd: @State IM) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM (tr x1) x2 x3 x4 x5 x6 end.  

Definition ST_jenv_UD IM (tr: Job_envs -> Job_envs)
      (rd: @State IM) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM x1 (tr x2) x3 x4 x5 x6 end.  

Definition ST_cenv_UD IM (tr: Core_envs -> Core_envs)
      (rd: @State IM) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM x1 x2 (tr x3) x4 x5 x6 end.  

Definition ST_lenv_UD IM (tr: Clus_envs -> Clus_envs)
  (rd: @State IM) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM x1 x2 x3 (tr x4) x5 x6 end.  

Definition ST_renv_UD IM (tr: Res_envs -> Res_envs)
  (rd: @State IM) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM x1 x2 x3 x4 (tr x5) x6 end.  

Definition ST_tm_UD IM (tr: TimeMod -> TimeMod)
  (rd: @State IM) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM x1 x2 x3 x4 x5 (tr x6) end.  


Definition ST_tenv_MUD {M: Type -> Type} (K: Monad M) IM
           (tr: Task_envs -> M Task_envs)
           (rd: @State IM) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr x1) (fun y => Ret (SST IM y x2 x3 x4 x5 x6)) end.  

Definition ST_jenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: Job_envs -> M Job_envs)
      (rd: @State IM) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr x2) (fun y => Ret (SST IM x1 y x3 x4 x5 x6)) end.  

Definition ST_cenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: Core_envs -> M Core_envs)
      (rd: @State IM) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr x3) (fun y => Ret (SST IM x1 x2 y x4 x5 x6)) end.  

Definition ST_lenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: Clus_envs -> M Clus_envs)
      (rd: @State IM) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr x4) (fun y => Ret (SST IM x1 x2 x3 y x5 x6)) end.  

Definition ST_renv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: Res_envs -> M Res_envs)
      (rd: @State IM) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr x5) (fun y => Ret (SST IM x1 x2 x3 x4 y x6)) end.  

Definition ST_tm_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: TimeMod -> M TimeMod)
      (rd: @State IM) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr x6) (fun y => Ret (SST IM x1 x2 x3 x4 x5 y)) end.  


(********************************************************************)
(* Auxiliary functions *)
(*
Definition comp_CSched_info (P: LocalPol)
           (senv: Sched_envs) (renv: Res_envs) : option Sched_info :=
  P senv renv. 
*)



Definition current_sched_info_A (* (senv: Sched_envs) (renv: Res_envs) *)
         (u: Sched_info) (v: LPPS) : Sched_info :=
  match (u, v) with
  | (SJ_info p0 b0 n0 s0, CS_info p b n s) => 
    (SJ_info (option_default p0 p) (option_default b0 b)
             (option_default n0 n) (option_default s0 s)) end.

(*
Definition current_sched_info_A (* (senv: Sched_envs) (renv: Res_envs) *)
         (u: Sched_info) (vs: LPPS) : Sched_info :=
  match vs with
  | (_, Some s) => s
  | _ => u end.
*)

Definition current_sched_info_B 
         (u: Job_info) : Sched_info := 
  current_sched_info_A (J_sched u) (J_csec u). 

Definition current_sched_info (senv: Sched_envs) (penv: JEnv LPPS)
                  (j: job_id) : option Sched_info :=
  let sf := Sched_info_map senv
  in match (sf j, findE penv j) with
     | (Some x, Some y) => Some (current_sched_info_A x y)
     | _ => None end.                              

Definition currentSchedInfo (jenv: Job_envs)
                  (j: job_id) : option Sched_info :=
   current_sched_info (JE_sched jenv) (JE_csec jenv) j.        

(*
Definition current_affinity_A (* (senv: Sched_envs) (renv: Res_envs) *)
         (x: aff_id) (vs: LPPS) : aff_id :=
  match vs with
  | (Some a, _) => a
  | _ => x end.

Definition current_affinity_B (u: Job_info) : aff_id := 
  current_affinity_A (J_affinity u) (J_csec u). 

Definition current_affinity (env: JEnv aff_id) (penv: JEnv LPPS)
                  (j: job_id) : option aff_id :=
     match (findE env j, findE penv j) with
     | (Some x, Some y) => Some (current_affinity_A x y)
     | _ => None end.

Definition currentAffinity (jenv: Job_envs)
                  (j: job_id) : option aff_id :=
   current_affinity (JE_affinity jenv) (JE_csec jenv) j.        
*)


(*

Fixpoint active_sched_info_A (* (senv: Sched_envs) (renv: Res_envs) *)
         (t: time)
         (u: Sched_info) (vs: LKEnv LPPS) : Sched_info :=
  match vs with
  | nil => u
  | w :: ws => let F := fun s1 t1 => if eqb t1 t then
                                       active_sched_info_A t u ws
                                     else s1                       
    in match w with
               | (_, TMR _ s0 _ t0) => F s0 t0
               | (_, SCT _ _ s0 t0) => F s0 t0 end end.

Fixpoint current_affinity_A (a: aff_id) (vs: LKEnv LPPS) : aff_id :=
  match vs with
  | nil => a
  | w :: ws => let F := current_affinity_A a ws                   
    in match w with
               | (_, TMR _ s0 _ t0) => F 
               | (_, SCT _ x s0 t0) => match x with
                                       | Some y => y
                                       | _ => F end end end.

Definition current_affinity_B (u: Job_info) : aff_id := 
  current_affinity_A (J_affinity u) (J_csec u). 

Definition last_sched_info_B 
         (u: Job_info) : Sched_info := 
  last_sched_info_A (J_sched u) (J_csec u). 

Definition active_sched_info_B (tm: TimeMod)
           (u: Job_info) : Sched_info :=
  active_sched_info_A (TM_time tm) (J_sched u) (J_csec u). 



(*
Fixpoint last_sched_info_A (* (senv: Sched_envs) (renv: Res_envs) *)
         (u: Sched_info) (vs: LKEnv LPPS) : Sched_info :=
  match vs with
  | nil => u
  | w :: ws => let F := fun P =>
                          match P senv renv with
                          | Some x => x
                          | _ => last_sched_info_A senv renv u ws end
               in match w with
                  | (_, TMR P S _ _) => F P
                  | (_, SCT P S _) => F P end end.

Definition prec_sched_info_A (senv: Sched_envs) (renv: Res_envs)
         (u: Sched_info) (vs: LKEnv LPPS) : Sched_info :=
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

Definition last_sched_info (senv: Sched_envs) (penv: JEnv (LKEnv LPPS))
                  (j: job_id) : option Sched_info :=
  let sf := Sched_info_map senv
  in match (sf j, findE penv j) with
     | (Some x, Some y) => Some (last_sched_info_A x y)
     | _ => None end.                              
  
Definition active_sched_info (tm: TimeMod)
           (senv: Sched_envs) (penv: JEnv (LKEnv LPPS))  
                  (j: job_id) : option Sched_info :=
  let sf := Sched_info_map senv
  in match (sf j, findE penv j) with
     | (Some x, Some y) => Some (active_sched_info_A (TM_time tm) x y)
     | _ => None end.                              

Definition last_sched_info (senv: Sched_envs) (penv: JEnv (LKEnv LPPS))
                  (j: job_id) : option Sched_info :=
  let sf := Sched_info_map senv
  in match (sf j, findE penv j) with
     | (Some x, Some y) => Some (last_sched_info_A x y)
     | _ => None end.                              

Definition current_affinity (env: JEnv aff_id) (penv: JEnv (LKEnv LPPS))
                  (j: job_id) : option aff_id :=
     match (findE env j, findE penv j) with
     | (Some x, Some y) => Some (current_affinity_A x y)
     | _ => None end.                              

Definition activeSchedInfo (tm: TimeMod) (jenv: Job_envs)
                  (j: job_id) : option Sched_info :=
   active_sched_info tm (JE_sched jenv) (JE_csec jenv) j.        

Definition lastSchedInfo (jenv: Job_envs)
                  (j: job_id) : option Sched_info :=
   last_sched_info (JE_sched jenv) (JE_csec jenv) j.        

Definition currentAffinity (jenv: Job_envs)
                  (j: job_id) : option aff_id :=
   current_affinity (JE_affinity jenv) (JE_csec jenv) j.        

*)

(*
Definition currentSchedInfoB (tm: TimeMod) (jenv: Job_envs)
                  (ji: Job_info) : Sched_info :=
   current_sched_info_B tm (JE_sched jenv) ji.        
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
Definition last_ready (x: Job_info) : instant :=
  TJ_last (J_time x).

Definition rem_budget (x: Job_info) : duration :=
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
  md_job_arrivals : arvs_type ;

  (* 2: complete jobs *) 
  md_complete_jobs : compl_type ;
  
  (* 3: arriving lock requests *)
  md_req_int : entries_type ;

  (* 4: arriving release notifications *)
  md_not_int : exits_type ;
  
  (* 5: timer evens *)
(*  timer_int : tevents_type ; *)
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
  | SST _ x1 x2 x3 x4 x5 x6 =>
    let ys := tr rd
    in SST IM x1 (fst ys) (snd ys) x4 x5 x6 end.  

Definition SST_jenv_cenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: @State IM -> M (Job_envs * Core_envs))
      (rd: State) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr rd) (fun y => Ret (SST IM x1 (fst y) (snd y) x4 x5 x6)) end.  

Definition SST_lenv_cenv_UD IM (tr: State -> (Clus_envs * Core_envs))
      (rd: @State IM) : State :=
  match rd with                            
  | SST _ x1 x2 x3 x4 x5 x6 =>
    let ys := tr rd
    in SST IM x1 x2 (snd ys) (fst ys) x5 x6 end.  

Definition ST_jenv_cenv_MUD {M: Type -> Type} (K: Monad M) IM  
      (tr: Job_envs -> Core_envs -> M (Job_envs * Core_envs))
      (rd: @State IM) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr x2 x3) (fun y => Ret (SST IM x1 (fst y) (snd y) x4 x5 x6)) end.  

