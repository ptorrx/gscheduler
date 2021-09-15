Require Import Nat.
Require Import List.

Require Import utils_BaseAux2.
Require Import utils_DecEqAux2.
Require Import utils_EnvAux2.
Require Import input_ArrivalData2.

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

(* immutable data *)
Record ImmS : Type := IMM {
  (* 1 *)                                
  IArch :> Arch ;

  ITasks :> Tasks ; 
}.


Definition TC_env := list (task_id * core_id * nat).

Definition TC_full := TC_env.

Definition TC_used := TC_env.

(* cluster extended with mutable data: the active tasks and the
   remaining task budget (used in task budget-based policies such as
   TDMA). The budget is meant to be the same for all the active
   tasks. In the usual TDMA, there is a single active task at each
   time. *)
Record Clus_envs : Type := L_envs {
  (* 1 *)                                
  LE_active : LEnv TC_full ;
  (* 2 : task remaining budget *)
  LE_budget : LEnv TC_used ;
}.                            

Record Clus_info : Type := L_info {
  (* 1 *)                                
  L_active : TC_full ;
  (* 3 *)
  L_budget : TC_used ;
}.                            

(* core data: scheduled job and time is has been put on the core *)
Definition Core_info : Type := (job_id * time).
Definition Core_env : Type := CEnv Core_info.

(* task priority *)
Definition Task_info : Type := clus_id -> nat.
Definition Task_env : Type := TEnv Task_info.


(* JOB-RELATED DATA *)

(* job, sync arrival time *) 
Definition TJob : Type := (AJob * time).

Definition Job_env := JEnv TJob.


(* scheduling manager info *)
Record Sched_envs : Type := SJ_envs {
  (* 1: job priority, as used with job-based policies *)
  SJE_priority : JEnv nat ;
  
  (* 2: full job budget, as used with RR; initialised by task (or policy) *)
  SJE_budget : JEnv duration ;

  (* 3: NP tag: NP / P *)
  SJE_nptag : JEnv bool ;

  (* 4: blocked behaviour tag: spin / yield *)
(*  SJE_blocktag : JEnv bool ; *)
  }.                              

Record Sched_info : Type := SJ_info {
  SJ_priority : option nat ;
 
  SJ_budget : option duration ;

  SJ_nptag : option bool ;

(*  SJ_blocktag : bool ; *)
  }.                              

Definition Sched_empty : Sched_info := SJ_info None None None.

Record Sched_infod : Type := SJ_infod {
  SJd_priority : nat ;
 
  SJd_budget : option duration ;

  SJd_nptag : bool ;
  }.                              


Definition option_default_L {A} (p1 p2: option A) : option A :=
  match p2 with
  | Some _ => p2
  | _ => p1 end.              

Definition Sched_empty_d IM (j: job_id) (ji: Sched_info) :=
  let t := job_task IM j
  in SJ_infod (option_default (task_default_priority IM t) (SJ_priority ji))
           (option_default_L (task_default_budget IM t) (SJ_budget ji))                     (option_default (task_NP_bias IM t) (SJ_nptag ji)).


(* time manager info *)
Record Time_envs : Type := TJ_envs {
  (* 1: last enqueing time (to define priority in RR) *)
  TJE_last : JEnv instant ;

  (* 2: used budget (as in RR): cumulatively used and new consumption
        start time (None if not running) *)
  TJE_budget : JEnv (duration * option time) ;  
  
  (* 3: received service (used to define priority in LLF) *)
  TJE_service : JEnv duration ;
  }.

Record Time_info : Type := TJ_info {
  TJ_last : instant ;

  TJ_budget : (duration * option time) ;  
  
  TJ_service : duration ;
  }.

Definition Time_empty := TJ_info 0 (0, None) 0.


(* computed from local method, and stored *)
Record LPPS : Type := CS_info {
  (* 1: job priority, as used with job-based policies *)
  CS_task_priority : option nat ;

  CS_job_priority : option nat ;

  (* 2: NP tag *)
  CS_nptag : option bool ;
  }.                              

Definition LPPS_empty := CS_info None None None.


(* computed on the fly *)
Record Current_info : Type := CR_info {
  (* 1: task priority *)
  CR_task_priority : nat ;

  (* 2: job priority *)
  CR_job_priority : nat ;
  
  (* 3: budget variation. 0 for no variation. 
   'None' switches the budget off. *)
  CR_budget : option duration ;

  (* 4: NP tag *)
  CR_nptag : bool ;
}.


Record ECurrent_info : Type := ECR_info {
  base_info :> Current_info ;                                

  (* task and job priorities integrated with pre-locking protocol *)
  ECR_integrated_priority : (nat * nat) ;
}.


(* computed on the fly *)
Record RCSched_info : Type := RCS_info {
  RCS_task_priority : nat ;

  RCS_job_priority : nat ;
  
  RCS_nptag : bool ;
}.                              


(* Job extended with scheduling info *)
Record Job_envs : Type := J_envs {
  (* 1: cluster *)
  JE_cluster : JEnv clus_id ;                            

  (* 2: affinity *)
  JE_affinity : JEnv aff_id ;
  
  (* 3: SCHEDULING MANAGER *)
  JE_sched :> Sched_envs ;                            

  (* 4: TIME MANAGER *)
  JE_time :> Time_envs ; 
  
  (* 5: SECTION MANAGER *)
  JE_csec :> JEnv LPPS
}.                     


(* Job extended with scheduling info *)
Record Job_info : Type := J_info {
  J_cluster : option clus_id ;                            

  J_affinity : option aff_id ;

  J_sched :> Sched_info ;                            

  J_time :> Time_info ; 
  
  J_csec :> LPPS
}.                     

Definition JOb_empty := J_info None None Sched_empty Time_empty LPPS_empty.


Record TimeMod : Type := TM {
(* 1: clock *)
  TM_time : instant ;

(* 2: preceding slice duration *)
  TM_last : duration ;

(* 3: next activation (min and max bounds) *)
  TM_next : (duration * duration) ;

  (* previous activation *)
  TM_previous : instant := TM_time - TM_last ;
}.                             


(*************************************************************************)

(* local method to derive section scheduling information *)
Definition LocalPol : Type := TimeMod -> Job_envs -> LPPS.

(* time is granting time *)
Definition Lock :Type := (job_id * option res_id * (sec_id * time)).

(* spinning locks should not involve no migration (the core the job is
running on should be included in the target affinity). unconditional
locks should be spin locks. we treat an unconditional lock that has
spin to false, as one that simply falsifies spinning in presence of
other locks. *)

(* 1st option time: timer; 2nd option time: budget shift; bool for blocktag *)
Definition LockInfo : Type := (Lock * 
                                (option time *
                                 (option aff_id * option time * bool * 
                                  option LocalPol))).

(* conditional, untimed *)
Definition SecResLock (r: LockInfo) : bool :=
  match r with
  | (_, Some _, _, (None, _)) => true | _ => false end.

(* unconditional, untimed *)
Definition SecLock (r: LockInfo) : bool :=
  match r with
  | (_, None, _, (None, _)) => true | _ => false end.


(* conditional, timed *)
Definition TimedResLock (r: LockInfo) : bool :=
  match r with
  | (_, Some _, _, (Some _, _)) => true | _ => false end.

(* unconditional, timed *)
Definition TimedLock (r: LockInfo) : bool :=
  match r with
  | (_, None, _, (Some _, _)) => true | _ => false end.


(* resource data. access requests and granted access tokens *) 
Record Res_envs : Type := R_envs {
   RE_reqs : list ReqInfo ;
                              
   RE_locks : list LockInfo ;
 }.                             


(*************************************************************************)

Definition flatten_NotMs (rm: NotMs) : (option res_id * sec_id * time) :=
  match rm with | RNot x y z => (x, y, z) end.

(* the time tag is the scheduler time at which the resource became
locked (i.e. the granting time, needed to identify the lock) *)
Definition flatten_exit (e: SExit) : list Lock := 
  match e with
  | EXT _ j rns =>
    let ls := map flatten_NotMs rns
    in map (fun x => (j, fst (fst x), (snd (fst x), snd x))) ls
  end.

 
Definition input_Nots (es: exits_type) : list Lock  :=
  concat (map flatten_exit (concat (map snd es))).

(* t1 sys time, t2 sched time *)
Definition ReqContent : Type :=
  (time * (time * (option res_id * sec_id * option duration * bool))).

Definition RReqInfo : Type :=
  (core_id * (job_id * ReqContent)).

(* d is timer, t1 sys time, t2 sched time, b suspend tag *)
Definition reformat_ReqInfo (x: ReqInfo) : RReqInfo :=
  match x with | (j, r, d, (s, t1), (b, (t2, c))) =>
                 (c, (j, (t1, (t2, (r, s, d, b))))) end.

Definition reformat_ReqInfos (xs : list ReqInfo) : list RReqInfo :=
  map reformat_ReqInfo xs.


(**************************************************************************)

(* the scheduler state *)
Record State {IM: ImmS} := SST {
  ST_tenv   : Task_env ;  
  ST_cenv   : Core_env ;
  ST_jenv1  : Job_env ;
  ST_jenv   :> Job_envs ; 
  ST_lenv   :> Clus_envs ;  
  ST_renv   :> Res_envs ;  
  ST_tm     :> TimeMod ;
}.

(******************************************************************)

(*** Auxiliary basic functions for environments *)

(* job id list, without duplicates *)
Definition ST_present_jobs IM (sst: @State IM) : list job_id :=
  Keys _ (ST_jenv1 sst).

(* job id list, without duplicates *)
Definition present_jobs (jenv: Job_env) : list job_id :=
  Keys _ jenv.

Definition task2cores (lenv: LEnv TC_env)
           (t: task_id) (l: clus_id) : list core_id :=
  findEE1to2 (findL lenv l) t. 

Definition task2affinity_cores IM (lenv: LEnv TC_env)
           (t: task_id) (l: clus_id) (a: aff_id) : list core_id :=
  intersect (task2cores lenv t l) (A_affinity2cores IM a). 


(**************************************************************************)

(* Cluster env transformations *)

Definition LE_active_UD (tr: LEnv TC_env -> LEnv TC_env)
           (rd: Clus_envs) : Clus_envs :=
  match rd with
  | L_envs x1 x2 => L_envs (tr x1) x2 end.  

Definition LE_budget_UD
           (tr: LEnv TC_env -> LEnv TC_env)
           (rd: Clus_envs) : Clus_envs :=
  match rd with
  | L_envs x1 x2 => L_envs x1 (tr x2) end.  


Definition LE_active_MUD {M: Type -> Type} (K: Monad M)
           (tr: LEnv TC_env -> M (LEnv TC_env))
           (rd: Clus_envs) : M Clus_envs :=
  match rd with
  | L_envs x1 x2 =>
    Bind (tr x1) (fun y => Ret (L_envs y x2)) end.  

Definition LE_budget_MUD {M: Type -> Type} (K: Monad M)
           (tr: LEnv TC_env -> M (LEnv TC_env))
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

(* Sched env transformations *)

Definition SJE_priority_UD
  (tr: JEnv nat -> JEnv nat)
  (rd: Sched_envs) : Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 => SJ_envs (tr x1) x2 x3 end.  

Definition SJE_budget_UD
  (tr: JEnv duration -> JEnv duration)
  (rd: Sched_envs) : Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 => SJ_envs x1 (tr x2) x3 end.  

Definition SJE_nptag_UD
           (tr: JEnv bool -> JEnv bool)
           (rd: Sched_envs) : Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 => SJ_envs x1 x2 (tr x3) end.  

(*
Definition SJE_blocktag_UD (tr: JEnv bool -> JEnv bool)
           (rd: Sched_envs) : Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 => SJ_envs x1 x2 x3 (tr x4) end.  
*)

Definition SJE_priority_MUD {M: Type -> Type} (K: Monad M)
  (tr: JEnv nat -> M (JEnv nat))
  (rd: Sched_envs) : M Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 =>
    Bind (tr x1) (fun y => Ret (SJ_envs y x2 x3)) end.  

Definition SJE_budget_MUD {M: Type -> Type} (K: Monad M)
  (tr: JEnv duration -> M (JEnv duration))
  (rd: Sched_envs) : M Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 =>
    Bind (tr x2) (fun y => Ret (SJ_envs x1 y x3)) end.  

Definition SJE_nptag_MUD {M: Type -> Type} (K: Monad M)
           (tr: JEnv bool -> M (JEnv bool))
           (rd: Sched_envs) : M Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 =>
    Bind (tr x3) (fun y => Ret (SJ_envs x1 x2 y)) end.  

(*
Definition SJE_blocktag_MUD {M: Type -> Type} (K: Monad M)
           (tr: JEnv bool -> M (JEnv bool))
           (rd: Sched_envs) : M Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 =>
    Bind (tr x4) (fun y => Ret (SJ_envs x1 x2 x3 y)) end.  
*)

Definition Sched_info_map (rd: Sched_envs) (i: job_id) : Sched_info :=
    match rd with
    | SJ_envs x1 x2 x3 =>
      SJ_info (findE x1 i) (findE x2 i) (findE x3 i) end.          

Definition SJE_gen_update
           (F: forall K V, BDT K -> K -> (option V) -> Env K V -> Env K V)
           (j: job_id) (li: Sched_info) 
           (rd: Sched_envs) : Sched_envs :=
  match li with
  | SJ_info c1 c2 c3 =>
    match rd with
    | SJ_envs x1 x2 x3 => 
      SJ_envs (F _ _ _ j c1 x1)
              (F _ _ _ j c2 x2)
              (F _ _ _ j c3 x3)
    end
  end.  


Definition SJE_gen_updateM M (X: Monad M)
           (F: forall K V, BDT K -> K -> (option V) -> Env K V -> M (Env K V))
           (j: job_id) (li: Sched_info) 
           (rd: Sched_envs) : M Sched_envs :=
  match li with
  | SJ_info c1 c2 c3 =>
    match rd with
    | SJ_envs x1 x2 x3 => 
      Bind3 X SJ_envs (F _ _ _ j c1 x1)
                    (F _ _ _ j c2 x2)
                    (F _ _ _ j c3 x3)
    end
  end.  

(*
Definition SJE_gen_updateM M (X: Monad M)
           (F: forall K V, BDT K -> K -> V -> Env K V -> M (Env K V))
           (j: job_id) (li: Sched_infod) 
           (rd: Sched_envs) : M Sched_envs :=
  match li with
  | SJ_infod c1 c2 c3 =>
    match rd with
    | SJ_envs x1 x2 x3 => 
      Bind3 X SJ_envs (F _ _ _ j c1 x1)
                    (F _ _ _ j c2 x2)
                    (F _ _ _ j c3 x3)
    end
  end.  
*)
(*
Definition SJE_add_new :=
   SJE_gen_updateM RS _ (@env_add_new).


Definition Sched_info_env (rd: Sched_envs) (ls: list job_id) :
  JEnv Sched_info :=
   PMapToEnv (Sched_info_map rd) ls.

Definition Sched_info_env0 (rd: Sched_envs) :
  JEnv Sched_info := Sched_info_env rd (map fst (SJE_priority rd)).
*)

(************************************************************************)
(*



(* Sched info transformations *)

Definition SJ_priority_UD (tr: nat -> nat)
  (rd: Sched_info) : Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 => SJ_info (tr x1) x2 x3 end.  

Definition SJ_budget_UD
  (tr: option duration -> option duration)
  (rd: Sched_info) : Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 => SJ_info x1 (tr x2) x3 end.  

Definition SJ_nptag_UD
  (tr: bool -> bool)
  (rd: Sched_info) : Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 => SJ_info x1 x2 (tr x3) end.  

(*
Definition SJ_blocktag_UD
  (tr: bool -> bool)
  (rd: Sched_info) : Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 => SJ_info x1 x2 x3 (tr x4) end.  
 *)

Definition SJ_priority_MUD {M: Type -> Type} (K: Monad M)
  (tr: nat -> M nat)
  (rd: Sched_info) : M Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 =>
    Bind (tr x1) (fun y => Ret (SJ_info y x2 x3)) end.  

Definition SJ_budget_MUD {M: Type -> Type} (K: Monad M)
  (tr: option duration -> M (option duration))
  (rd: Sched_info) : M Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 =>
    Bind (tr x2) (fun y => Ret (SJ_info x1 y x3)) end.  

Definition SJ_nptag_MUD {M: Type -> Type} (K: Monad M)
  (tr: bool -> M bool)
  (rd: Sched_info) : M Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 =>
    Bind (tr x3) (fun y => Ret (SJ_info x1 x2 y)) end.  

(*
Definition SJ_blocktag_MUD {M: Type -> Type} (K: Monad M)
  (tr: bool -> M bool)
  (rd: Sched_info) : M Sched_info :=
  match rd with
  | SJ_info x1 x2 x3 x4 =>
    Bind (tr x4) (fun y => Ret (SJ_info x1 x2 x3 y)) end.  
*)

(************************************************************************)

(* Time env transformations *)

Definition TJE_last_UD (tr: JEnv instant -> JEnv instant)
           (rd: Time_envs) : Time_envs :=
  match rd with
  | TJ_envs x1 x2 x3 => TJ_envs (tr x1) x2 x3 end.  

Definition TJE_budget_UD
      (tr: JEnv (duration * option time) -> JEnv (duration * option time))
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
      (tr: JEnv (duration * option time) -> M (JEnv (duration * option time)))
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


(************************************************************************)

(* Job env update *)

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
      | (SJ_envs v1 v2 v3, TJ_envs w1 w2 w3) =>   
      J_envs (deleteE j x1) (deleteE j x2) (deleteE j x3)
             (SJ_envs (deleteE j v1) (deleteE j v2)
                      (deleteE j v3))
             (TJ_envs (deleteE j w1) (deleteE j w2)
                      (deleteE j w3))
             (deleteE j x6) end end.

Definition JE_delete (js: list job_id) (rd: Job_envs) : Job_envs := 
  fold_right JE_delete_one rd js.
  
Definition JE_filter0 (f: Job_envs -> job_id -> bool) (jenv: Job_envs) :
  Job_envs :=
  match jenv with
  | J_envs x1 x2 x3 (SJ_envs y1 y2 y3)
           (TJ_envs v1 v2 v3)
           x6 =>
    let g := filterE1 (f jenv)
    in J_envs (g _ x1) (g _ x2) (g _ x3)
              (SJ_envs (g _ y1) (g _ y2) (g _ y3))
              (TJ_envs (g _ v1) (g _ v2) (g _ v3))
              (g _ x6) end.                

Definition JE_filter IM (f: @State IM -> job_id -> bool) (sst: State) :
  Job_envs :=
  match (ST_jenv sst) with
  | J_envs x1 x2 x3
           (SJ_envs y1 y2 y3)
           (TJ_envs v1 v2 v3)
           x6 =>
    let g := filterE1 (f sst)
    in J_envs (g _ x1) (g _ x2) (g _ x3)
              (SJ_envs (g _ y1) (g _ y2) (g _ y3))
              (TJ_envs (g _ v1) (g _ v2) (g _ v3))
              (g _ x6) end.                

Definition AJE_filterFP {X: Type} (G: X -> Job_envs)
           (f: X -> job_id -> option bool) (sst: X) :
  Job_envs :=
  match (G sst) with
  | J_envs x1 x2 x3
           (SJ_envs y1 y2 y3)
           (TJ_envs v1 v2 v3)
           x6 =>
    let g := filterFPE1 (f sst)
    in J_envs (g _ x1) (g _ x2) (g _ x3)
              (SJ_envs (g _ y1) (g _ y2) (g _ y3))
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
           (SJ_envs y1 y2 y3)
           (TJ_envs v1 v2 v3)
           x6 =>
    let g := filterPE1 (f sst)
    in Bind6 _ J_envs (g _ x1) (g _ x2) (g _ x3)
              (Bind3 _ SJ_envs (g _ y1) (g _ y2) (g _ y3))
              (Bind3 _ TJ_envs (g _ v1) (g _ v2) (g _ v3))
              (g _ x6) end.                

Definition SST_filter IM (f: @State IM -> job_id -> bool) (sst: State) :
  State :=
  match sst with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM x1 x2 (JE_filter _ f sst) x4 x5 x6 end.  

Definition SST_filterFP IM (f: State -> job_id -> option bool) (sst: State) :
  State :=
  match sst with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    SST IM x1 x2 (JE_filterFP IM f sst) x4 x5 x6 end.  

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

Definition TM_next_UD (tr: duration * duration -> duration * duration)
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
      (tr: duration * duration -> M (duration * duration)%type)
      (rd: TimeMod) : M TimeMod :=
  match rd with
  | TM x1 x2 x3 =>
    Bind (tr x3) (fun y => Ret (TM x1 x2 y)) end.  


(************************************************************************)

(* Scheduler state transformations *)

Definition SST_tenv_UD IM (tr: @State IM -> Task_env)
           (rd: State) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM (tr rd) x2 x3 x4 x5 x6 end.  

Definition SST_cenv_UD IM (tr: @State IM -> Core_env)
      (rd: State) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM x1 (tr rd) x3 x4 x5 x6 end.  

Definition SST_jenv_UD IM (tr: @State IM -> Job_envs)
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
           (tr: @State IM -> M Task_env)
           (rd: State) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr rd) (fun y => Ret (SST IM y x2 x3 x4 x5 x6)) end.  

Definition SST_cenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: @State IM -> M Core_env)
      (rd: State) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr rd) (fun y => Ret (SST IM x1 y x3 x4 x5 x6)) end.  

Definition SST_jenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: @State IM -> M Job_envs)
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

Definition ST_tenv_UD IM (tr: Task_env -> Task_env)
           (rd: @State IM) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM (tr x1) x2 x3 x4 x5 x6 end.  

Definition ST_cenv_UD IM (tr: Core_env -> Core_env)
      (rd: @State IM) : State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 => SST IM x1 (tr x2) x3 x4 x5 x6 end.  

Definition ST_jenv_UD IM (tr: Job_envs -> Job_envs)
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
           (tr: Task_env -> M Task_env)
           (rd: @State IM) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr x1) (fun y => Ret (SST IM y x2 x3 x4 x5 x6)) end.  

Definition ST_cenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: Core_env -> M Core_env)
      (rd: @State IM) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr x2) (fun y => Ret (SST IM x1 y x3 x4 x5 x6)) end.  

Definition ST_jenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: Job_envs -> M Job_envs)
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

(************* Derived from Job_info ********************************)

Definition exact_arrival (j: TJob) : time := arrival_time (fst j).

Definition sync_arrival (j: TJob) : time := snd j. 

Definition job_deadline IM (j: job_id) : time :=
  let ti := job_task IM j
  in task_deadline IM ti.
  
Definition job_cost IM (j: job_id) : time :=
  let ti := job_task IM j
  in task_cost IM ti.
  
Definition abs_deadline IM (j: job_id) (tj: TJob) : time :=
  sync_arrival tj + job_deadline IM j.

Definition exact_deadline IM (j: job_id) (tj: TJob) : time :=
  exact_arrival tj + job_deadline IM j.
  
Definition jitter (tj: TJob) : time :=
  sync_arrival tj - exact_arrival tj.

Definition remaining_cost IM (j: job_id) (x: Job_info) :
  duration := job_cost IM j - TJ_service x.

Definition latency IM (tm: TimeMod) (j: job_id) (tj: TJob) : duration :=
  abs_deadline IM j tj - (TM_time tm).
  
Definition laxity IM (tm: TimeMod) (j: job_id) (x: Job_info) : duration :=
  latency IM tm j (J_job x) - remaining_cost IM j x.

Definition supp_pending IM (j: job_id) (x: Job_info) : bool :=
  Nat.ltb (TJ_service x) (job_cost IM j).

Definition supp_completed IM (j: job_id) (x: Job_info) : bool :=
  negb (supp_pending IM j x).

Definition just_arrived (x: Job_info) : bool :=
  Nat.eqb (TJ_service x) 0.

(**********************************************************************)

Definition completed (ls: compls_type) (x: job_id) : bool :=
  InList (map snd ls) x.

Definition weakly_completed IM (ls: compls_type) (env: Job_envs)
           (x: job_id) : bool :=
  orb (completed ls x) (match (Job_info_map env x) with
                        | Some b => supp_completed IM x b | _ => false end).   


(**********************************************************************)

(** ABSTRACT SYSTEM STATE *)
(* updated at each time unit *)
Record ModelData : Type := MD {
  (* 1: activation events *)                             
  md_acts : list time ;                             
                               
  (* 2: arriving jobs *)
  md_job_arrivals : arvs_type ;

  (* 3: complete jobs *) 
  md_complete_jobs : compls_type ;
  
  (* 4: arriving lock requests *)
  md_req_int : entries_type ;

  (* 5: arriving release notifications *)
  md_not_int : exits_type ;
  }.


(************************************************************************)

Definition RS0 {IM: ImmS} := RS (@State IM).
Definition OK0 {IM: ImmS} (s: @State IM) := OK _ s. 
Definition Error0 {IM: ImmS} : RS (@State IM) := Error State None.

Definition SM0 {IM: ImmS} := @State IM -> RS (unit * @State IM).

Notation "A >>>' B" := (Seq A B)
                        (at level 42, left associativity).

Notation "A .>>> B" := (Seq (Ret _ A) B)
                        (at level 42, left associativity).

Open Scope type_scope.

Definition SST_jenv_cenv_UD IM (tr: @State IM -> (Job_envs * Core_env))
      (rd: State) : State :=
  match rd with                            
  | SST _ x1 x2 x3 x4 x5 x6 =>
    let ys := tr rd
    in SST IM x1 (snd ys) (fst ys) x4 x5 x6 end.  

Definition SST_jenv_cenv_MUD {M: Type -> Type} (K: Monad M) IM
      (tr: @State IM -> M (Job_envs * Core_env))
      (rd: State) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr rd) (fun y => Ret (SST IM x1 (snd y) (fst y) x4 x5 x6)) end.  

Definition SST_lenv_cenv_UD IM (tr: State -> (Clus_envs * Core_env))
      (rd: @State IM) : State :=
  match rd with                            
  | SST _ x1 x2 x3 x4 x5 x6 =>
    let ys := tr rd
    in SST IM x1 (snd ys) x3 (fst ys) x5 x6 end.  

Definition ST_jenv_cenv_UD IM
      (tr: Job_envs -> Core_env -> (Job_envs * Core_env))
      (rd: @State IM) : State :=
  match rd with                            
  | SST _ x1 x2 x3 x4 x5 x6 =>
    let ys := tr x3 x2
    in SST IM x1 (snd ys) (fst ys) x4 x5 x6 end.  

Definition ST_jenv_cenv_MUD {M: Type -> Type} (K: Monad M) IM  
      (tr: Job_envs -> Core_env -> M (Job_envs * Core_env))
      (rd: @State IM) : M State :=
  match rd with
  | SST _ x1 x2 x3 x4 x5 x6 =>
    Bind (tr x3 x2) (fun y => Ret (SST IM x1 (snd y) (fst y) x4 x5 x6)) end.  



(*************************************************************************)
(*** SUPERSEDED **********************************************************)


Definition task2affinities' (lenv: LEnv (task_id -> list aff_id))
            (t: task_id) (l: clus_id) : list aff_id :=
  match findE lenv l with
  | Some f => f t
  | _ => nil end.                   

Definition task2cores' (A: Arch) (lenv: LEnv (task_id -> list aff_id))
           (t: task_id) (l: clus_id) : list core_id :=
  concat (map (fun x => A_location2cores A l x) (task2affinities' lenv t l)).

Definition TaskAffinities IM (lenv: LEnv (task_id -> list aff_id)) 
  : TEnv (clus_id -> list aff_id) :=
  MapToEnv (task2affinities' lenv) (present_tasks IM).

Definition TaskCores IM (A: Arch) (lenv: LEnv (task_id -> list aff_id)) 
  : TEnv (clus_id -> list core_id) :=
  MapToEnv (task2cores' A lenv) (present_tasks IM).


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

Definition entry_locks IM (ti: task_id) :
  sec_id -> list res_id := csec_to_locks (task_crt_secs (ITasks IM) ti).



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



*)
