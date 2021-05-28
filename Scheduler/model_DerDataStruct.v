Require Import Nat.
Require Import List.

Require Import utils_DecEqAux.
Require Import ArrivalData.

Import ListNotations.
Import Nat.

(* cluster extended with mutable data: the active tasks and the
   remaining task budget (used in task budget-based policies such as
   TDMA). The budget is meant to be the same for all the active
   tasks. In the usual TDMA, there is a single active task at each
   time. *)
Record Cluster_info : Type := CLS {
  (* 1 *)                                
  cluster : Cluster ;
  (* 2 *)
  active_tasks : list task_id ;
  (* 3 *)
  task_rem_budget : option duration ;
}.                            

(* Execution data: used to identify what is executing, job id and task
   id, both optional. With TDMA, the task id may be defined while the
   job id is not.  *)
Record TJ_info : Type := TJI {
   tj_job : option job_id ;
   tj_task : option task_id ;                          
 }.                            

(* mutable core data: cluster; speed; exec data; locally received 
   service *)
Record Core_info : Type := CFI {
   core_cluster : clus_id ;            (* 1 *)
   core_speed : nat ;                     (* 2 *)                           
   tjob : TJ_info ;                       (* 3 *)
   running_service : duration ;           (* 4 *)
 }.

(* resource extended with mutable data. ri_locked: says whether the
   resource is locked and in case, by which job and from which time
   (lock request granting time). history (for trace consistency
   checking): list of relase notifications annotated with received
   service of the releasing job at release time. *)
Record Res_info : Type := RFI {
   ri_res : Resource ;
                              
   ri_locked : option (job_id * time) ;

   release_history : list (NotMs * duration) ;
 }.                             

(* task extended with mutable data *)
Record Task_info : Type := TKI {
  (* 1: the task *)                             
  tk_task : Task ;
                               
  (* 2: affinities associated with the task (clusters can be derived,
      and so the cores on which the task can run) *)
  task_affinities : list affinity_id ;  

  (* 3: used for task-based policies; defined for the task clusters,
    to allow for partitioned TDMA *)
  task_priority : cluster_id -> option nat ; 

  (* 4: full budget (used in TDMA); defined for all and only the
     task clusters *)
  task_budget : cluster_id -> option duration ;   
  }.


(* JOB-RELATED DATA *)

(* the type of the lock request info of a job: that is, the request,
   the request time, and received service at request time (unvaried at
   granting time) *) 
Definition ReqInfo : Type := (list ReqMs * (time * duration)).

(* lock manager info. *)
Record Lock_info : Type := LFI {
  (* 1: notice, all access requests must come at the same time *)    
  li_lock_reqs : option ReqInfo ; 

  (* 2: lock request history - needed for consistency checking *)
  li_request_history : list ReqInfo ;

  (* 3: locked resources, with granting time *) 
  li_held_locks : list (res_id * time) ;

  (* 4: concurrently blocked jobs; needed for priority inheritance
     protocols *)
  li_concur_jobs : list job_id ;
  }.                               

(* scheduling manager info *)
Record Sched_info : Type := SFI {
  (* 1: core on which the job is either arrived, or on which it needs
        to start execution; only used to forbid job-level migration *)
  si_assigned_core : option core_id ;  

  (* 2 : affinity to which the job is assigned (notice: this needs to
         be unique and exclusive; given two jobs, either they can run
         on the same set of cores, or the sets they can run on are
         disjoint) *)
  si_affinity : aff_id ;

  (* 3: cluster to which the job is assigned *)
  si_designated_cluster : clus_id ;
    
  (* 4: job priority, as used with job-based policies *)
  si_job_priority : option nat ;
  
  (* 5: full job budget, as used with RR *)
  si_job_budget : option duration ;  
  }.                              

(* time manager info *)
Record Time_info : Type := TMI {
  (* 1: last enqueing time (to define priority in RR) *)
  tm_last_ready : option instant ;

  (* 2: remaining budget (used in RR) *)
  tm_rem_budget : option duration ;  
  
  (* 3: received service (used to define priority in LLF) *)
  tm_service : duration ;
  }.


(* Critical section priority, used in locking protocols *)
Variant LPPS := PSNil
                | NP (s: Sched_info) (b: bool)  
                | PSBoost (s: Sched_info) (b: bool) 
                | PSInherit (s: Sched_info) (b: bool).


(* Job extended with scheduling info *)
Record Job_info : Type := JFI {
  (* 1: immutable job data *)
  job : Job ;

  (* 2: job arrival synchronised with the scheduling cycle *) 
  sync_arrival : instant ;

  (* MUTABLE *)
  (* 3: SCHEDULING MANAGER *)
  sched_info : Sched_info ;                            

  (* 4: LOCK MANAGED *)
  lock_info : Lock_info ;
 
  (* 5: TIME MANAGER *)
  time_info : Time_info ; 
  
  (* 7: SCHEDULING AND LOCK MANAGER *)
  crs_sched_info : LPPS
}.                     

Record TimeMod : Type := TMM {
(* 1: clock *)
  tmm_SchedTime : instant ;

(* 2: preceeding slice duration *)
  tmm_LastSlice : duration ;

(* 3: next activation *)
  tmm_NextActBound : duration ;                         
}.                             
