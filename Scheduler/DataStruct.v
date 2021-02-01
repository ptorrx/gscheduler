Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Require Import AuxLib.

Definition time : Type := nat.
Definition instant : Type := time.
Definition duration : Type := time.

Definition cluster_id := nat.
Definition affinity_id := nat.
Definition core_id := nat.
Definition res_id := nat.
Definition task_id := nat.
Definition job_id := nat.
Definition sec_id := nat.

Import ListNotations.

(*******************************************************************)

(*** BASIC MODEL COMPONENTS *)

(* Definition of resource. the fields of this record are not currently
   used; 'local' is meant to be checked for consistency; for now, we
   only consider mutual exclusion (mutex true); we do not allow for
   spinning (direct_access false) *)
Record Resource : Type := {
  local : option (list core_id) ; (* if none, global *)
  mutex : bool ;          (* mutual exclusion: true by default *)
  direct_acccess : bool ;  (* preempt-resume: false by default *)
  }.

(* Critical sections - cs_locks: the locks that are needed to access
   the section; this is used in the scheduling. All the other
   information is only needed to check trace consistency. cs_start,
   cs_end: (earliest) start and (latest) end of the section relative
   to the job cost; min_cost, max_cost: minimum and maximum cost of
   the critical section. *)
Record CSec : Type := {
  cs_locks : list res_id ;
  cs_start : duration ;
  cs_end : duration ;
  min_cost : duration ;
  max_cost : duration ;
  }.

(* and-or list, to help represent branching control-flow points in a
   task or job *)
Inductive bunch (T: Type) : Type := BNil
                                    | AndCons (x: T) (y: bunch T)      
                                    | OrCons (x: T) (y: bunch T).

(* immutable task data; includes period, deadline, cost;
   non-preemptive sections; critical sections; a basic notion of
   critical section workflow *)
Record Task : Type := TK {
  period : duration ;         (* minimum inter-arrival time *) 
  
  task_deadline : duration ; (* relative deadline *)
  task_cost : duration ;   (* worst case execution time *)

  task_np_slices : list (duration * duration) ; (* non-preemptive segments;
                                  durations are relative to cost;  
                                  duration 1: from job start to slice start; 
                                  duration 2: slice duration *)
  task_crt_secs : list (sec_id * CSec) ;
  task_csec_flow : bunch sec_id ;
  }.

(* basic, immutable job data given to the scheduler; optional info can 
    override the corresponding task-related one *)
Record BaseJob : Type := BJ {
  job_task : task_id ;                         
  
  job_deadline : option duration ;   
  job_cost : option duration ;    

  job_np_slices : option (list (time * time)) ;
  job_crt_secs : option (list (sec_id * CSec)) ;
  job_csec_flow : option (bunch sec_id) ;
  }.

(* a cluster of cores, and the tasks that are allowed to run on those
   cores. Clusters are meant to partition the cores exhaustively (each
   core belongs to a single cluster). They can be further partitioned
   in affinities. *)
Record Cluster : Type := {
  cluster_cores : list core_id ;
  cluster_tasks : list task_id ;
  
  cluster_affinities : list affinity_id ;
  cluster_affinity_map : core_id -> affinity_id ;
  cluster_affinity_tasks : affinity_id -> list task_id ;
}.                            

(* NOTE: there are two variants of partitioned scheduling with respect
to global resources. One, based on clusters, requires an order on
cluster scheduling. The other one, requires a core-constrained form of
global scheduling: we introduce affinities for the latter. *)

(********************************************************************)

(* Auxiliary functions about critical sections *)

(* rerurns the locks required by a critical section (implicitly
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


(********************************************************************)
(*** ARRIVAL SEQUENCE COMPONENTS *)

(* Resource request message: it can be either a request of access to a
   critical section (locks can then be derived), or a requests of a
   set of locks (in this case, the critical section to access is only
   needed for consistency checking) *)
Variant ReqMs := AReq (z: sec_id) | LReq (rs: list res_id) (z: sec_id).

(* Release notification message. contains information only needed for
   consistency checking: releasing job, last critical section, and
   previous ones (in case the lock has been used for more) *)
Variant NotMs := RNot (j: job_id) (s: sec_id) (zs: list sec_id).

(* lock events: LR- lock request (or access requests): a job requests
         access to a critical section (explicitly or implicitly,
         requesting the corresponding locks). RN- unlocking
         notification: a resource is unlocked by a job, with a given
         use history (the critical sections the lock has been used to
         sequentially access), only needed for consistency
         checking. *)
Variant LEvent : Type := 
       | LR : forall (j: job_id) (rq: ReqMs), LEvent
       | RN : forall (r: res_id) (rn: NotMs), LEvent.

(* events: QI- activates the scheduler at given time; JA- job arrival
   (with data and id) on a core at given time; LE- timed lock event *)
Variant Event : Type := QI : forall (t: instant), Event
                      | JA : forall (t: instant) (c: core_id) (i: job_id)
                                    (j: BaseJob), Event
                      | LE : forall (t: instant) (le: LEvent), Event. 

(* job including arrival info (time and core, but not the id) *)
Record Job : Type := J3 {
  arrival_time : instant ;
  arrival_core : core_id ;
  base_job : BaseJob ;

  j_task_id : task_id := job_task base_job ;
}.

(* Prosa-style arrival sequence (enhanced with locking events) *)
Definition Arrival_seq : Type := time -> list Event.


(*** Type abbreviations ************************************************)

(* job arrivals at a given time *)
Definition arv_type : Type := (time * list (job_id * Job)).

(* incoming lock events at a given time *)
Definition larv_type : Type := (time * list LEvent).

(* list of job arrivals *)
Definition arvs_type : Type := list arv_type.

(* incoming lock events at a given time *)
Definition larvs_type : Type := list larv_type.


(*** partition lock envents *******************************************)

(* partitioning the lock events stored in the model frame *)

(* lock requests: job and critical section it wants to access *)
Definition lr_type : Type := job_id * ReqMs.
Definition lrs_type : Type := list lr_type.

(* release notifications: released lock, releasing job, and use
   history for that lock in that job (the latter for consistency
   checking, currently not maintained) *)
Definition rn_type : Type := res_id * NotMs.
Definition rns_type : Type := list rn_type.

(* discriminate over a lock event: either a lock request or a release
   notification *)
Definition discr_levent (l: LEvent) (ls: lrs_type * rns_type) :
  lrs_type * rns_type :=
  match l with
  | LR j rq => ((j, rq) :: (fst ls), snd ls)
  | RN r rn => (fst ls, ((r, rn) :: (snd ls))) end.                

(* partition a list of lock events *)
Definition part_levents (ls : list LEvent) : lrs_type * rns_type :=
  fold_right discr_levent (nil, nil) ls.

(** LOCK REQUESTS *)

(* gives the incoming lock requests at a given time *)
Definition LRs (ls: larvs_type) : list (time * lrs_type) :=
  map (fun x => (fst x, fst (part_levents (snd x)))) ls.

(* full information about LRs per job (to be composed with LRs) *)
Definition lrs_by_job (j: job_id) (tls: list (time * lrs_type)) :
  list (time * lrs_type) := 
  let f := (fun lrs => filter (fun x => Nat.eqb (fst x) j) lrs) in
  map (fun y => (fst y, f (snd y))) tls.

(* simplified lrs info; we can safely assume that for each incoming
   batch of events, all the lock requests from a job come at the same
   time (the job suspends as soon as it has issued a request) *)
Definition simpl_lrs_by_job (tls: list (time * lrs_type)) (j: job_id) :
  (job_id * option (time * list ReqMs)) :=
  let tls' := lrs_by_job j tls in 
  match tls' with
  | nil => (j, None)
  | w :: ws =>
    let t := fst w in
    let ls := concat (map (fun x => map snd (snd x)) tls') in
    (j, Some (t, ls)) end.

(** RELEASE NOTIFICATIONS *)

(* gives the incoming release notifications at a given time *)
Definition RNs (ls: larvs_type) : list (time * rns_type) :=
  map (fun x => (fst x, snd (part_levents (snd x)))) ls.

(* full information about RNs per resource (to be composed with RNs) *)
Definition rns_by_res (r: res_id) (tus: list (time * rns_type)) :
  list (time * rns_type) := 
  let f := (fun rns => filter (fun x => Nat.eqb (fst x) r) rns) in
  map (fun y => (fst y, f (snd y))) tus.

(* simplified rns info (recursive computation); we can assume there is
   at most a release notification for each resource (the resource
   cannot be reassigned until the scheduler can process the
   notification) *)
Fixpoint simpl_rns_by_res_R (tus: list (time * rns_type)) (r: res_id) :
  (res_id * option (time * NotMs)) :=
  match tus with
  | nil => (r, None)
  | w :: ws => match (snd w) with
               | nil => simpl_rns_by_res_R ws r
               | z :: zs => (r, Some (fst w, snd z)) end end.           

(* simplified rns info (top-level) *)
Definition simpl_rns_by_res (tus: list (time * rns_type)) (r: res_id) :
  (res_id * option (time * NotMs)) :=
  simpl_rns_by_res_R (rns_by_res r tus) r.   

(* gives the optional release notification for a resource, originating
   from the incoming lock events through RNs *)
Definition map_rns_by_res (larvs: larvs_type) (res: res_id) :
  (res_id * option (time * NotMs)) :=
  let ms := RNs larvs in
  let w := snd (simpl_rns_by_res ms res) in
  match w with
  | Some (a, b) => (res, Some (a, b))
  | _ => (res, None) end.                           


(** Local interface *)

(* gives the incoming access requests for a job, originating from the
   list of incoming lock events through LRs *)
Definition new_lock_reqs (larvs: larvs_type) (j: job_id) :
  option (time * list ReqMs) :=
  snd (simpl_lrs_by_job (LRs larvs) j).

(* all the release notifications, given a list of resources *)
Definition all_new_rel_notifs (larvs: larvs_type) (rs: list res_id) :
  list (res_id * option (time * NotMs)) :=
  map (map_rns_by_res larvs) rs.

Definition ReqMs2csec (r: ReqMs) : sec_id :=
  match r with
  | AReq z => z
  | LReq _ z => z end.

Definition map_ReqMs2csecs (rs: list ReqMs) : list sec_id :=
  map ReqMs2csec rs.

Definition extract_csecs (x: option (time * list ReqMs)) : list sec_id :=
  match x with
  | Some w => map_ReqMs2csecs (snd w)
  | _ => nil
  end.         
                                                                
Definition ReqMs2ress (css: list (sec_id * CSec)) (r: ReqMs) :
  list res_id :=
  match r with
  | AReq z => match (findE css z) with
              | Some x => cs_locks x
              | None => nil
              end            
  | LReq ls _ => ls end.

Definition map_ReqMs2ress (css: list (sec_id * CSec)) (rs: list ReqMs) :
  list res_id :=
  concat (map (ReqMs2ress css) rs).

Definition NotifExtract (x: option (time * NotMs)) :
  option (job_id * time) :=
  match x with
  | Some (t, RNot j _ _) => Some (j, t)
  | _ => None end.                               

Definition map_NotifExtract (ws: list (res_id * option (time * NotMs))) :
  list (res_id * option (job_id * time)) :=
  mapE NotifExtract ws.


(***********************************************************************)

(*** DATASTRUCTURES for the mutable information managed by the
     scheduler *)

(* CORE-RELATED DATA *)

(* cluster extended with mutable data: the active tasks and the
   remaining task budget (used in task budget-based policies such as
   TDMA). The budget is meant to be the same for all the active
   tasks. In TDMA, there is a single active task at each time. *)
Record Cluster_info : Type := CLS {
  cluster : Cluster ;

  active_tasks : list task_id ;
  task_rem_budget : option duration ;

  cls_cores : list core_id := cluster_cores cluster ;
  cls_tasks : list task_id := cluster_tasks cluster ;

  affinities : list affinity_id := cluster_affinities cluster ;
  affinity_map : core_id -> affinity_id := cluster_affinity_map cluster ;
  affinity_tasks : affinity_id -> list task_id :=
    cluster_affinity_tasks cluster ;
  
  affinity_cores : affinity_id -> list core_id :=
    fun a => filter (fun c => Nat.eqb (affinity_map c) a) cls_cores ;  
}.                            

(* exec data: used to identify what is executing, job id and task id,
   both optional. With TDMA, the task id may be defined while the job
   id is not.  *)
Record TJ_info : Type := TJI {
   tj_job : option job_id ;
   tj_task : option task_id ;                          
 }.                            

(* mutable core data: cluster; speed; exec data; locally received 
   service *)
Record Core_info : Type := CFI {
   core_cluster : cluster_id ;            (* 1 *)
   core_speed : nat ;                     (* 2 *)                           
   tjob : TJ_info ;                       (* 3 *)
   running_service : duration ;            (* 4 *)

   (* computed *)
   ci_job : option job_id := tj_job tjob ;
   ci_task : option task_id := tj_task tjob ;
   just_scheduled : bool := match running_service with
                            | 0 => true | _ => false end ;  
 }.

(* LOCK-RELATED DATA *)

(* resource extended with mutable data. ri_locked: says whether the
   resource is locked and in case, by which job and from which time
   (lock request granting time). history (for trace consistency
   checking): list of relase notifications annotated with received
   service of the releasing job at release time. *)
Record Res_info : Type := RFI {
   ri_res : Resource ;
                              
   ri_locked : option (job_id * time) ;

   release_history : list (NotMs * duration) ;
   
   (* computed *)
   locking_job : option job_id := match ri_locked with
                                  | Some x => Some (fst x)
                                  | _ => None end ;
   locking_time : option job_id := match ri_locked with
                                  | Some x => Some (snd x)
                                  | _ => None end ;
 }.                             

(* TASK-RELATED DATA *)

(* task extended with mutable data *)
Record Task_info : Type := TKI {
  (* 1 *)                             
  tk_task : Task ;
                               
  (* 2: clusters associated with the task (clusters in which the task
      is allowed to run). This is needed in cluster-based scheduling
      policies; in clusterless global scheduling, it defaults to the
      list of all cores *)
  clusters : list cluster_id ;  

  (* 3: used for task-based policies; only defined for the task
    clusters *)
  task_priority : cluster_id -> option nat ; 

  (* 4: full budget (used in TDMA); defined for all and only the
     task clusters *)
  task_budget : cluster_id -> option duration ;   
  
  (* computed *)
  blocked_task : cluster_id -> bool := fun c =>
    match (task_priority c) with
    | Some _ => false 
    | None => true end ;  
  }.


(* JOB-RELATED DATA *)

(* the type of the lock request info of a job: that is, the request,
   the request time, and received service at request time (unvaried at
   granting time) *) 
Definition ReqInfo : Type := (list ReqMs * (time * duration)).

(* lock manager info. TODO: need to extract lock requests from 
   access requests *)
Record Lock_info : Type := LFI {
  (* 1: notice that all access requests must come at the same time *)    
  li_lock_reqs : option ReqInfo ; 

  (* 2: lock request history - needed for consistency checking *)
  li_request_history : list ReqInfo ;
  }.                               

(* scheduling manager info *)
Record Sched_info : Type := SFI {
  (* 1: core on which the job is either arrived, or on which it needs
        to start execution; only used to forbid job-level migration *)
  si_assigned_core : core_id ;  

  (* 2 : affinity to which the job is assigned *)
  si_affinity : affinity_id ;

  (* 3: cluster to which the job is assigned *)
  si_designated_cluster : cluster_id ;
    
  (* 4: job priority, as used with job-based policies *)
  si_job_priority : option nat ;
  
  (* 5: full job budget, as used with RR *)
  si_job_budget : option duration ;  
  }.                              

(* time manager info *)
Record Time_info : Type := TMI {
  (* 1: last enqueing time (to define priority with RR) *)
  tm_last_ready : option instant ;

  (* 2: remaining budget (used with RR) *)
  tm_rem_budget : option duration ;  
  
  (* 3: received service (specifically used to define priority with
     LLF) *)
  tm_service : duration ;
  }.
                               
(* default info given by the task, possibly overridden by the job *)
Record Task_dep_info : Type := TDI { 
  td_deadline : duration ;              (* 1 *) 
  td_cost : duration ;                  (* 2 *) 

  td_np_slices : list (time * time) ;   (* 3 *)
  td_crt_secs : list (sec_id * CSec) ;  (* 4 *)
  }.


(* locking protocol priority stack *)
Inductive LPPS := PSNil
                  | PSBoost (s: Sched_info) (k: LPPS)
                  | PSInherit (js: list job_id) (s: Sched_info) (k: LPPS).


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
  
  (* 6: INFO DEPENDING ON TASK ENVIRONMENT *)
  td_info : Task_dep_info ;

  (* 7: SCHEDULING AND LOCK MANAGER *)
  crs_sched_info : LPPS ;
  
  (** DERIVED *)
  (* scheduling manager *)
  assigned_core : core_id := match crs_sched_info with
                             | PSBoost x _ => si_assigned_core x
                             | PSInherit _ x _ => si_assigned_core x   
                             | PSNil => si_assigned_core sched_info end ;  
  
  affinity : affinity_id := match crs_sched_info with
                            | PSBoost x _ => si_affinity x
                            | PSInherit _ x _ => si_affinity x
                            | PSNil => si_affinity sched_info end ;

  designated_cluster : cluster_id :=
    match crs_sched_info with
    | PSBoost x _ => si_designated_cluster x
    | PSInherit _ x _ => si_designated_cluster x   
    | PSNil => si_designated_cluster sched_info end ;
  
  job_priority : option nat := match crs_sched_info with
                               | PSBoost x _ => si_job_priority x
                               | PSInherit _ x _ => si_job_priority x
                               | PSNil => si_job_priority sched_info end; 

  job_budget : option duration := match crs_sched_info with
                                  | PSBoost x _ => si_job_budget x
                                  | PSInherit _ x _ => si_job_budget x
                                  | PSNil => si_job_budget sched_info end ;  

  (* time manager *)
  last_ready : option instant := tm_last_ready time_info ;

  rem_budget : option duration := tm_rem_budget time_info ; 

  service : duration := tm_service time_info ;      

  (* lock manager *)
  lock_reqs : option (list ReqMs * (time * duration)) :=
    li_lock_reqs lock_info ;
                               
  request_history : list ReqInfo := li_request_history lock_info;
    
(*  held_locks : list (res_id * time) :=
    li_held_locks lock_info ;  *)
(*  has_locks : bool := li_has_locks lock_info ; *)

  (* inherited job records *)
  incoming_core : core_id := arrival_core job ;

  ji_task_id : task_id := job_task (base_job job) ;

  (* task dependent *)
  deadline : duration := td_deadline td_info ;
  cost : duration := td_cost td_info ;

  np_slices : list (time * time) := td_np_slices td_info ;
  crt_secs : list (sec_id * CSec) := td_crt_secs td_info ; 

  (* computed *)
  blocked : bool := match (lock_reqs) with
            | None => false
            | _ => true end ;

  abs_deadline : nat := sync_arrival + deadline ;
  
  jitter := sync_arrival - arrival_time job ; 

  remaining_cost : duration := cost - service ;

  latency : time -> duration := fun t => abs_deadline - t ;
  
  laxity : time -> duration := fun t => latency t - remaining_cost ;

  pending : bool := Nat.ltb service cost ;

  completed : bool := negb pending ;

  just_arrived : bool := Nat.eqb service 0 ;

  resource_reqs : list res_id :=
    map_csec_to_locks crt_secs (match lock_reqs with
                                | None => nil
                                | Some rs =>             
                                   map_ReqMs2csecs (fst rs) end) ;

  entry_locks : sec_id -> list res_id :=
                    csec_to_locks crt_secs ;  
  }.

(*******************************************************************)

(** TYPE ABBREVIATIONS for environments *)

(* task environment *)
Definition TEnv : Type := list (task_id * Task_info).

(* job environment *)
Definition JEnv : Type := list (job_id * Job_info).

(* resource environment *)
Definition REnv : Type := list (res_id * Res_info).

(* core environment *)
Definition CEnv : Type := list (core_id * Core_info).

(* cluster environment *)
Definition LEnv : Type := list (cluster_id * Cluster_info).

(* pairing of job and task info *)
Record FInfo : Type := FI {
                            TInf : Task_info ;
                            JInf : Job_info ;
                         }.

(* full job environment, combining job and task info *)
Definition FEnv : Type := list (job_id * FInfo).

(* full core environment, combining core and cluster info *)
Definition PEnv : Type := list (core_id * (Cluster_info * Core_info)).

(******************************************************************)

(*** Auxiliary functions for environments *)

(* job id list, without duplicates *)
Definition job_id_list (env: JEnv) : list job_id :=
  nodupN (map fst env).

(*** Auxiliary functions for clusters and cores *)

(* return the cores in a given cluster *)
Definition cluster2cores (lenv: LEnv) (l: cluster_id) : list core_id :=
  match (findE lenv l) with
  | Some x => cls_cores x | _ => nil end.

Definition task_cores (lenv: LEnv) (ti: Task_info) : list core_id :=
  concat (map (cluster2cores lenv) (clusters ti)).

(* maps tasks to their clusters *)
Definition TaskClusters (tenv: TEnv) : list (task_id * list cluster_id) :=
  mapE clusters tenv.

(* maps tasks to their cores *)
Definition TaskCores (lenv: LEnv) (tenv: TEnv)  :
  list (task_id * list core_id) := mapE (task_cores lenv) tenv. 

(* plain association of jobs to targets, based on designation in
   Job_info *)
Definition TargetMap {T: Type} (ff: Job_info -> T) (env: JEnv) :
  list (T * (task_id * job_id)) :=
  map (fun x => (ff (snd x), (ji_task_id (snd x), fst x))) env.

(* current assignment of targets to job, based on designation in
   Job_info *)
Definition TargetAssgn {T: Type} (ff: Job_info -> T) (env: JEnv) :
  list (job_id * (task_id * T)) :=
  mapE (fun x => (ji_task_id x, ff x)) env.

(* gives the list of jobs of each tasks scheduled on a target (either
   cluster or core) *)
Definition TargetEnv (ff: Job_info -> nat)
           (env: JEnv) (cs: list nat) (ts: list task_id) : 
  list (cluster_id * list (task_id * list job_id)) :=
  collectE2 (collectE cs (TargetMap ff env)) ts.

(* gives the number of jobs of each tasks scheduled on a target *)
Definition TargetCount (ff: Job_info -> nat) (env: JEnv)
           (cs: list nat) (ts: list task_id) :
   list (nat * list (task_id * nat)) := countE2 (TargetEnv ff env cs ts).


(* defines the cores on which a job can run - determined by cluster
   and affinity *)
Definition job_target_cores (lenv: LEnv) (fenv: FEnv) 
           (j: job_id) : list core_id :=
  match (findE fenv j) with
  | Some fi => let ji := JInf fi
               in let a := affinity ji                
               in let l := designated_cluster ji                
                  in match (findE lenv l) with
                     | Some x => affinity_cores x a
                     | _ => nil end
  | _ => nil end.                     
                                              
(***** MODEL POLICIES *************************************************)

(*** TASK POLICIES AND JOB POLICIES *******************************)

(* task scheduling policies; TDMA requires clusters *)
Variant TPSpec := TDMA (bdg: cluster_id -> option duration)
                 | FP (prt: task_id -> cluster_id -> option nat)
                 | NoTP.

(* job scheduling policies *)
Variant JPSpec := FCFS | EDF
                 | LLF | RR (bdg: task_id -> cluster_id -> option duration). 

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


(*** CLUSTER PRIORITY POLICIES *****************************************)

(* needed in cluster-based partitioned scheduling with global
   resources *)
Definition ClusterPol : Type := cluster_id -> nat.


(*** CLUSTER AND CORE BALANCING POLICIES *******************************)

(* cluster balancing policy, mapping jobs to clusters, relying on TC
(env that associates each task with its cluster, derivable from TEnv)
and CC (associates each cluster with the number of scheduled jobs for
each task), and the current cluster assignment (derived from the
current core assignment). Similarly for cores. *)
Definition MigrPol (T: Type) : Type :=
  forall (TC: list (task_id * list T))
           (CC: list (T * list (task_id * nat)))
           (ls: list (job_id * (task_id * T))),
    job_id -> option T.

Definition ClusterMigrPol := MigrPol cluster_id.
Definition AffinityMigrPol := MigrPol affinity_id.
Definition CoreMigrPol := MigrPol core_id.

(* trivial core valancing policy *)
Definition noMigration T : MigrPol T := fun _ _ ls j => 
      findE (map (fun x => (fst x, snd (snd x))) ls) j.           

(* specialization of the target balancing policy *)
Definition TargetReAssgn (gg: TEnv -> list (task_id * list nat))
           (ff: Job_info -> nat)
           (P: MigrPol nat) (tenv: TEnv) (env: JEnv)
           (cs: list nat) (ts: list task_id) : job_id -> option nat :=
  P (gg tenv) (TargetCount ff env cs ts) (TargetAssgn ff env).

Definition SFI_cluster_update (si: Sched_info)
           (x: cluster_id) : Sched_info :=
  match si with
  | SFI z1 z2 z3 z4 z5 => SFI z1 z2 x z4 z5 end.

Definition SFI_core_update (si: Sched_info)
           (x: core_id) : Sched_info :=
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

Definition ClusterReAssgn := TargetReAssgn TaskClusters designated_cluster.

Definition CoreReAssgn (lenv: LEnv) :=
             TargetReAssgn (TaskCores lenv) assigned_core.

(* concrete application of the balancing policiy P *)
Definition ClusterMigrate (P: ClusterMigrPol) (tenv: TEnv) (env: JEnv)
           (cs: list cluster_id) (ts: list task_id) : JEnv :=
  AbsTargetMigrate SFI_cluster_update env (ClusterReAssgn P tenv env cs ts).

Definition CoreMigrate (P: CoreMigrPol) (lenv: LEnv)
           (tenv: TEnv) (env: JEnv)
           (cs: list core_id) (ts: list task_id) : JEnv :=
  AbsTargetMigrate SFI_core_update env (CoreReAssgn lenv P tenv env cs ts).


(***** THE MODEL including the static information **********************)

(* model providing the immutable information about the policies, and
   by associating identifiers with values (for clusters, tasks, and
   resources). environments are key-value association lists (we
   enforce no duplicates). *)
Record Model : Type := MM {
  (* 1 - 6: model policies *)                         
  model_task_pol : TPSpec ;
  model_job_pol : JPSpec ;                         
  model_cluster_migr_pol : ClusterMigrPol ;
  model_core_migr_pol : CoreMigrPol ;
  model_lock_protocol : bool ; 
(*  model_arch_pol : ArchPol ; *)
  model_cluster_pol : ClusterPol ;

  (* 7: core list *)
  model_core_list : list core_id ;
  
  (* 8 - 10: environments *)
  model_cluster_env : Envr Cluster ;
  model_task_env : Envr Task ;
  model_resource_env : Envr Resource ;

  (* 11 - 12: maps cores to clusters and affinities *)
  model_core2affinity : core_id -> affinity_id ;
  model_affinity2cluster : affinity_id -> cluster_id ;
  
  (* computed *)
  model_core2cluster : core_id -> cluster_id :=
    fun x => model_affinity2cluster (model_core2affinity x) ;
  
  model_cores : list core_id := nodupN model_core_list ;
  model_clusters : list cluster_id := nodupN (map fst model_cluster_env) ;
  model_tasks : list task_id := nodupN (map fst model_task_env) ;
  model_resources : list res_id := nodupN (map fst model_resource_env) ;
  
  tasks : task_id -> option Task := findE model_task_env ;
  resources : res_id -> option Resource := findE model_resource_env ;
  }. 

(**********************************************************************)

(* Auxiliary functions for environments *)

(* for each job id, combines job and task info; defined only if both
   are *)
Definition Full_info (tenv: TEnv) (env: JEnv) (j: job_id) :
  option (job_id * FInfo) :=
  match (findE env j) with
  | None => None
  | Some x => match findE tenv (ji_task_id x) with
              | None => None
              | Some y => Some (j, (FI y x)) end end.            

(* construct the full job environment; also removes duplicates from
   env (though there should be none) *)
Definition mkFEnv (tenv: TEnv) (env: JEnv) : FEnv :=
  unoptionL (map (Full_info tenv env) (job_id_list env)).

(* back from full environment to job and taks envs *)
Definition destFEnv (fenv: FEnv) : JEnv * TEnv :=
  (map (fun x => (fst x, JInf (snd x))) fenv,
  nodupE (map (fun x => (ji_task_id (JInf (snd x)), TInf (snd x))) fenv)).

(* for each core id, combines core and cluster info *)
Definition Proc_info (lenv: LEnv) (cenv: CEnv) (c: core_id) :
  option (core_id * (Cluster_info * Core_info)) :=
  match (findE cenv c) with
  | None => None
  | Some x => match findE lenv (core_cluster x) with
              | None => None
              | Some y => Some (c, (y, x)) end end.            

(* construct the full core environment; also removes duplicates from
   env (though there should be none) *)
Definition mkPEnv (lenv: LEnv) (env: CEnv) : PEnv :=
  unoptionL (map (Proc_info lenv env) (nodupN (map fst env))).

(* restrict core environment to cluster *)
Definition mkCEnvC (cenv: CEnv) (c: cluster_id) : CEnv :=
  filter (fun x => eqb c (core_cluster (snd x))) cenv.

(* restrict job environment to cluster *)
Definition mkJEnvC (env: JEnv) (c: cluster_id) : JEnv :=
  filter (fun x => eqb c (designated_cluster (snd x))) env.

(* restrict full job environment to cluster *)
Definition mkFEnvC (tenv: TEnv) (env: JEnv) (c: cluster_id) : FEnv :=
  unoptionL (map (Full_info tenv env) (job_id_list (mkJEnvC env c))).

(**********************************************************************)

(** TYPE ABBREVIATIONS for state data maps *)

(* executing job map type: optionally maps cores to executing jobs *)
Definition cex_type : Type := core_id -> option job_id.

(* locking map type: optionally maps each resource to locking
   job and granting time. None means the resource is available *)
Definition lckm_type : Type := res_id -> option (job_id * time).

(* lock request queue type: maps each resource to the list of the jobs
   requesting it with the request issue time *)
Definition lrqq_type : Type := res_id -> list (job_id * time).

(********************************************************************)

(* Auxiliary functions for state data maps *)

(* construct the executing job map *)
Definition mk_cur_executing (cenv: CEnv) : cex_type :=
  fun c => match (findE cenv c) with
             | Some x => ci_job x
             | _ => None end.

(* construct the executing task map *)
Definition mk_exec_tasks (cenv: CEnv) : core_id -> option task_id :=
    fun c => match (findE cenv c) with
             | Some x => ci_task x
             | _ => None end.

(* construct the locking map *)
Definition mk_locking_map (renv: REnv) : lckm_type :=
    fun r => match (findE renv r) with
             | Some x => ri_locked x
             | _ => None end.


(* construct the lock request queue - LockReqQs *)
(*
Definition mk_lock_req_queue (fenv: FEnv) : lrqq_type :=
  fun res => unoptionL
      (map (fun x => let ji := JInf (snd x) in 
                     let pp := lock_reqs ji in
                     let tm := fst pp in
                     let ks := map_ReqMs2ress (crt_secs ji) (snd pp)
                     let ls := map_csec_to_locks (crt_secs ji) (snd pp) in
                 match (tm, inList ls res) with
                  | (Some t, true) => Some (fst x, t)
                  | _ => None end) fenv).              
*)

(**********************************************************************)

(*** Boolean predicates on jobs (preemption, blocking, current execution) 
   and related auxiliary functions *)

(** Task-blocked jobs *)

(* the given task is not task-blocked in the given cluster *)
Definition task_not_blocked_in_cluster_info (ci: Cluster_info)
           (t: task_id) : bool :=
  inList (active_tasks ci) t.

Definition task_blocked_in_cluster_info (ci: Cluster_info)
           (t: task_id) : bool :=
  negb (task_not_blocked_in_cluster_info ci t).

(* the given task is not task-blocked in the given cluster, wrt the
   cluster environment*)
Definition task_not_blocked_in_cluster (lenv: LEnv) (i: cluster_id)
           (t: task_id) : bool :=
  match (findE lenv i) with
  | Some x => task_not_blocked_in_cluster_info x t
  | _ => false end.                                        

(* the given job is not task-blocked in the given cluster, wrt the
   cluster environment*)
Definition job_not_task_blocked_in_cluster (lenv: LEnv)
           (env: JEnv) (i: cluster_id) (j: job_id) : bool :=
  match (findE env j) with
  | Some x => task_not_blocked_in_cluster lenv i (ji_task_id x)
  | _ => false end.                                        

(* the given task is not task-blocked in the given core (notice:
   task-blocking still depends on the cluster environment) *)
Definition task_not_blocked_in_core_info (lenv: LEnv) (ci: Core_info)
           (t: task_id) : bool :=
  match (findE lenv (core_cluster ci)) with
  | Some li => inList (active_tasks li) t
  | _ => false end.                    

Definition task_blocked_in_core_info (lenv: LEnv) (ci: Core_info)
           (t: task_id) : bool :=
  negb (task_not_blocked_in_core_info lenv ci t).

(* the given job is not task-blocked in the given core, wrt the core
   environment*)
Definition task_not_blocked_on_core (cenv: CEnv) (lenv: LEnv)
           (i: core_id) (t: task_id) : bool :=
  match (findE cenv i) with
  | Some x => task_not_blocked_in_core_info lenv x t
  | _ => false end.                                        

Definition task_blocked_on_core (cenv: CEnv) (lenv: LEnv)
           (i: core_id) (t: task_id) : bool :=
  match (findE cenv i) with
  | Some x => task_blocked_in_core_info lenv x t
  | _ => false end.                                        

(* the given job is not task-blocked on the given core, wrt the
   core environment*)
Definition job_not_task_blocked_on_core (cenv: CEnv) (lenv: LEnv)
           (env: JEnv) (i: core_id) (j: job_id) : bool :=
  match (findE env j) with
  | Some x => task_not_blocked_on_core cenv lenv i (ji_task_id x)
  | _ => false end.                                        

Definition job_task_blocked_on_core (cenv: CEnv) (lenv: LEnv)
           (env: JEnv) 
           (i: core_id) (j: job_id) : bool :=
  match (findE env j) with
  | Some x => task_blocked_on_core cenv lenv i (ji_task_id x)
  | _ => false end.                                        

(* task-blocked core: the scheduled job task is not included in the
   cluster of the tasks allowed on the core *)
Definition task_blocked_core (lenv: LEnv) (ci: Core_info) : bool :=
  match (ci_task ci, findE lenv (core_cluster ci)) with
  | (Some ti, Some l) => task_blocked_in_cluster_info l ti
  | _ => false end.                  

Definition not_task_blocked_core (lenv: LEnv) (ci: Core_info) : bool :=
  negb (task_blocked_core lenv ci).


(** Preemptible jobs *)

(* strict preemptibility: being outside the non-preemptible
   sections. if executing, the job is currently (at the current point
   in service) outside all the non-preemptible sections *)
Definition not_non_preemptible (ji: Job_info) : bool :=
  let t := service ji in
  let ls := np_slices ji in
  outside_intvs t ls.

(* wider preemptibility: if executing, the job is either strictly
   preemptible, or blocked, or completed *)
Definition preemptible (x: Job_info) : bool :=
         orb (orb (not_non_preemptible x) (blocked x)) (negb (pending x)).


(** Executing jobs *)

(* the job is on the core, nominally executing. It may be either
   receiving service, blocked or task-blocked. In the latter case, it
   is just waiting for preemption. In case it is blocked, it is
   waiting either for resource allocation or preemption. *)
Definition on_core_jobs (cenv: CEnv) : list job_id :=
  mapP ci_job (map snd cenv).

(* the job is on the core, and it is not task-blocked *)
Definition executing_jobs (lenv: LEnv) (cenv: CEnv) : list job_id :=
  mapP ci_job (filter (not_task_blocked_core lenv) (map snd cenv)).

Definition on_core (cenv: CEnv) (j: job_id) : bool :=
  inList (on_core_jobs cenv) j.

Definition executing (lenv: LEnv) (cenv: CEnv) (j: job_id) : bool :=
  inList (executing_jobs lenv cenv) j.


(** Core-runnable jobs *)

Definition can_run_on_target (lenv: LEnv) (fenv: FEnv) 
           (j: job_id) (c: core_id) : bool :=
    match findE fenv j with
    | None => false
    | Some fi => inList (job_target_cores lenv fenv j) c end.

Definition can_run_on (lenv: LEnv) (fenv: FEnv) 
           (j: job_id) (c: core_id) : bool :=
  can_run_on_target lenv fenv j c. 

(*
Definition can_run_on_target (lenv: LEnv) (fenv: FEnv) 
           (j: job_id) (c: core_id) : bool :=
  match A with
  | AP b0 bN =>
    let f := fun x => inList (job_target_cores x lenv fenv j) c in
    match findE fenv j with
    | None => false
    | Some fi => if (just_arrived (JInf fi))
                 then f b0 else f bN end end.
*)

(** Schedulable jobs *)

(* the given job can run on the given core, is not task-blocked there,
   and it is not blocked (closely related to Prosa JobReady) *)
Definition finfo_schedulable_on_core (lenv: LEnv)
           (fenv: FEnv) (cenv: CEnv) (ci: core_id) 
           (x: job_id * FInfo) : bool := 
  andb (andb (can_run_on_target lenv fenv (fst x) ci)
             (task_not_blocked_on_core cenv lenv ci
                                         (ji_task_id (JInf (snd x)))))
             (negb (blocked (JInf (snd x)))).                
  
Definition fenv_schedulable_on_core (lenv: LEnv)
           (fenv: FEnv) (cenv: CEnv) (ci: core_id) 
           (i: job_id) : bool :=
  match (findE fenv i) with
  | Some x => finfo_schedulable_on_core lenv fenv cenv ci (i, x)
  | _ => false end.                                     

Definition schedulable_on_core 
           (tenv: TEnv) (env: JEnv) (lenv: LEnv) (cenv: CEnv) (ci: core_id)
           (x: job_id) : bool :=
  fenv_schedulable_on_core lenv (mkFEnv tenv env) cenv ci x.


(* SUPERSEDED 

(*** ARCHITECTURAL POLICIES ******************************************)

(* CLSTR: clustered - a generalisation of global and partitioned
(global: clusters include all cores; partitioned: clusters are
singletons). DSCAS (partitioned): designated core assignment, the core
is uniquely designed for each job. *)
Variant APol := CLSTR | DSCAS.

(* Architectural policy: ACPL (arrival core policy) determines whether
a job can only start executing on its arrival core (DSCAS) or not
(CLSTR); JMPL (job migration policy) determines whether a job cannot
migrate further in their execution (DSCAS) or else can (CLSTR).  *)
Record ArchPol : Type := AP { ACPL : APol ;
                              JMPL : APol ;
                             }.

(* defines the cores on which a job can run - either those determined 
   by the cluster information associated with the task, or the designated 
   core associated with the job *)
Definition arch_target_cores (A: APol) (lenv: LEnv) (fenv: FEnv) 
           (j: job_id) : list core_id :=
  match (findE fenv j) with
  | Some fi => match A with
               | CLSTR =>
                 concat (map (cluster2cores lenv) (clusters (TInf fi)))
               | DSCAS => [designated_core (JInf fi)] end 
                  (* match (designated_core (JInf fi)) with
                          | Some x => [x] | _ => nil end end *)
  | _ => nil end.               
*)


