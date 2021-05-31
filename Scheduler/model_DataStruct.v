Require Import Nat.
Require Import List.

Require Import utils_DecEqAux.
Require Import utils_EnvAux.
Require Import input_ArrivalData.

Import ListNotations.
Import Nat.

(* BASE STRUCTURES *)

(* the type of the lock request info of a job: that is, the request,
   the request time, and received service at request time (unvaried at
   granting time) *) 
Definition ReqInfo : Type := (list ReqMs * (time * duration)).

Definition JEnv : Type -> Type := Env job_id.
Definition TEnv : Type -> Type := Env task_id.
Definition CEnv : Type -> Type := Env core_id.
Definition LEnv : Type -> Type := Env clus_id.
Definition AEnv : Type -> Type := Env aff_id.
Definition SEnv : Type -> Type := Env sec_id.
Definition REnv : Type -> Type := Env res_id.


(* cluster extended with mutable data: the active tasks and the
   remaining task budget (used in task budget-based policies such as
   TDMA). The budget is meant to be the same for all the active
   tasks. In the usual TDMA, there is a single active task at each
   time. *)
Record Clus_Rcd : Type := L_Rcd {
  (* 1 *)                                
  LE_cluster : LEnv Cluster ;
  (* 2 *)
  LE_active : LEnv (list task_id) ;
  (* 3 *)
  LE_budget : LEnv (option duration) ;
}.                            

Record Clus_info : Type := L_info {
  (* 1 *)                                
  L_cluster : Cluster ;
  (* 2 *)
  L_active : list task_id ;
  (* 3 *)
  L_budget : option duration ;
}.                            

(* mutable core data: cluster; speed; exec data; locally received 
   service *)
Record Core_Rcd : Type := C_Rcd {
   CE_cluster : CEnv clus_id ;            (* 1 *)
   CE_task : CEnv (option task_id) ;       (* 2 *)
   CE_job : CEnv (option job_id) ;        (* 3 *)
   CE_service : CEnv duration ;          (* 4 *)                    
   CE_speed : CEnv nat ;                (* 5 *)                           
 }.

Record Core_info : Type := C_info {
   C_cluster : clus_id ;            (* 1 *)
   C_task : option task_id ;       (* 2 *)
   C_job : option job_id ;        (* 3 *)
   C_service : duration ;          (* 4 *)                    
   C_speed : nat ;                (* 5 *)                           
 }.


(* resource extended with mutable data. ri_locked: says whether the
   resource is locked and in case, by which job and from which time
   (lock request granting time). history (for trace consistency
   checking): list of relase notifications annotated with received
   service of the releasing job at release time. *)
Record Res_Rcd : Type := R_Rcd {
   RE_res : REnv Resource ;
                              
   RE_locked : REnv (option (job_id * time)) ;

   RE_hist : REnv (list (NotMs * duration)) ;
 }.                             

Record Res_info : Type := R_info {
   R_res : Resource ;
                              
   R_locked : option (job_id * time) ;

   R_hist : list (NotMs * duration) ;
 }.                             


(* task extended with mutable data *)
Record Task_Rcd : Type := T_Rcd {
  (* 1: the task *)                             
  TE_task : TEnv Task ;
                               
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
  T_task : Task ;
                               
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



(* JOB-RELATED DATA *)

(* lock manager info. *)
Record Lock_Rcd : Type := LK_Rcd {
  (* 1: notice, all access requests must come at the same time *)    
  LJE_reqs : JEnv (option ReqInfo) ; 

  (* 2: lock request history - needed for consistency checking *)
  LJE_hist : JEnv (list ReqInfo) ;

  (* 3: locked resources, with granting time *) 
  LJE_held : JEnv (list (res_id * time)) ;

  (* 4: concurrently blocked jobs; needed for priority inheritance
     protocols *)
  LJE_concur : JEnv (list job_id) ;
  }.                               

(* lock manager info. *)
Record Lock_info : Type := LK_info {
  (* 1: notice, all access requests must come at the same time *)    
  LJ_reqs : option ReqInfo ; 

  (* 2: lock request history - needed for consistency checking *)
  LJ_hist : list ReqInfo ;

  (* 3: locked resources, with granting time *) 
  LJ_held : list (res_id * time) ;

  (* 4: concurrently blocked jobs; needed for priority inheritance
     protocols *)
  LJ_concur : list job_id ;
  }.                               



(* scheduling manager info *)
Record Sched_Rcd : Type := SJ_Rcd {
  (* 1: core on which the job is either arrived, or on which it needs
        to start execution; only used to forbid job-level migration *)
  SJE_core : JEnv (option core_id) ;  

  (* 2 : affinity to which the job is assigned (notice: this needs to
         be unique and exclusive; given two jobs, either they can run
         on the same set of cores, or the sets they can run on are
         disjoint) *)
  SJE_affinity : JEnv aff_id ;

  (* 3: cluster to which the job is assigned *)
  SJE_cluster : JEnv clus_id ;
    
  (* 4: job priority, as used with job-based policies *)
  SJE_priority : JEnv (option nat) ;
  
  (* 5: full job budget, as used with RR *)
  SJE_budget : JEnv (option duration) ;  
  }.                              

Record Sched_info : Type := SJ_info {
  (* 1: core on which the job is either arrived, or on which it needs
        to start execution; only used to forbid job-level migration *)
  SJ_core : option core_id ;  

  (* 2 : affinity to which the job is assigned (notice: this needs to
         be unique and exclusive; given two jobs, either they can run
         on the same set of cores, or the sets they can run on are
         disjoint) *)
  SJ_affinity : aff_id ;

  (* 3: cluster to which the job is assigned *)
  SJ_cluster : clus_id ;
    
  (* 4: job priority, as used with job-based policies *)
  SJ_priority : option nat ;
  
  (* 5: full job budget, as used with RR *)
  SJ_budget : option duration ;  
  }.                              


(* time manager info *)
Record Time_Rcd : Type := TJ_Rcd {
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



(* Critical section priority, used in locking protocols *)
Variant LPPS := PSNil
                | NP (s: Sched_info) (b: bool)  
                | PSBoost (s: Sched_info) (b: bool) 
                | PSInherit (s: Sched_info) (b: bool)
                | PSMigr (s: Sched_info) (b: bool).


(* Job extended with scheduling info *)
Record Job_Rcd : Type := J_Rcd {
  (* 1: immutable job data *)
  JE_job : JEnv Job ;

  (* MUTABLE *)
  (* 2: SCHEDULING MANAGER *)
  JE_sched : Sched_Rcd ;                            

  (* 3: LOCK MANAGED *)
  JE_lock : Lock_Rcd ;
 
  (* 4: TIME MANAGER *)
  JE_time : Time_Rcd ; 
  
  (* 5: SCHEDULING AND LOCK MANAGER *)
  JE_csec : JEnv LPPS
}.                     

(* Job extended with scheduling info *)
Record Job_info : Type := J_info {
  (* 1: immutable job data *)
  J_job : Job ;

  (* MUTABLE *)
  (* 2: SCHEDULING MANAGER *)
  J_sched : Sched_info ;                            

  (* 4: LOCK MANAGED *)
  J_lock : Lock_info ;
 
  (* 5: TIME MANAGER *)
  J_time : Time_info ; 
  
  (* 7: SCHEDULING AND LOCK MANAGER *)
  J_csec : LPPS
}.                     


Record TimeMod : Type := TM {
(* 1: clock *)
  TM_time : instant ;

(* 2: preceeding slice duration *)
  TM_last : duration ;

(* 3: next activation *)
  TM_next : duration ;                         
}.                             


Record State_Rcd := SST {
  SST_tenv   : Task_Rcd ;  
  SST_jenv   : Job_Rcd ; 
  SST_cenv   : Core_Rcd ; 
  SST_lenv   : Clus_Rcd ;  
  SST_renv   : Res_Rcd ;  
  SST_tm     : TimeMod ;
}.


(**************************************************************************)
(*
(* Execution data: used to identify what is executing, job id and task
   id, both optional. With TDMA, the task id may be defined while the
   job id is not.  *)
Record TJ_info : Type := TJI {
   tj_job : option job_id ;
   tj_task : option task_id ;                          
 }.                            
*)
