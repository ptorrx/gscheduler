Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Require Import utils_BaseAux.
Require Import utils_DecEqAux.
Require Import utils_EnvAux.

Definition time : Type := nat.
Definition instant : Type := time.
Definition duration : Type := time.

(*
Definition cluster_id := nat.
Definition affinity_id := nat.
Definition core_id := nat.
Definition res_id := nat.
Definition task_id := nat.
Definition job_id := nat.
Definition sec_id := nat.
 *)

Import ListNotations.

(*******************************************************************)

(*** BASIC MODEL COMPONENTS *)

(* Definition of resource. the fields are not currently used; 'local'
   is meant to be checked for consistency; we only consider mutual
   exclusion (mutex true); we do not allow for spinning (direct_access
   false) *)
Record Resource : Type := {
  local : option (list core_id) ; (* if none, global *)
  mutex : bool ;          (* mutual exclusion: true by default *)
  direct_acccess : bool ;  (* preempt-resume: false by default *)
  }.

(* Critical sections - cs_locks: the locks that are needed to access
   the section; this is used in the scheduling. All the other
   information is only needed to check trace consistency. cs_earliest,
   cs_latest: earliest and latest start of the section relative to the
   job cost; min_cost, max_cost: minimum and maximum cost of the
   critical section. *)
Record CSec : Type := {
  cs_locks : list res_id ;
  cs_earliest : duration ;
  cs_latest : duration ;
  min_cost : duration ;
  max_cost : duration ;

  earliest_end := cs_earliest + min_cost ;
  latest_end := cs_latest + max_cost ;
  }.

(* immutable task data; includes period, deadline, cost;
   non-preemptive sections; critical sections; a basic notion of
   critical section workflow *)
Record Task : Type := TK {
  period : duration ;         (* minimum inter-arrival time *) 
  
  task_deadline : duration ; (* relative deadline *)
  task_cost : duration ;   (* worst case execution time *)

  task_np_slices : list (duration * duration) ; (* non-preemptive slices;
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
   core belongs to a single cluster). They are further partitioned by
   affinities, and the set of the cluster cores is defined so to
   ensure this.  *)
Record Cluster : Type := {
  cluster_affinities : list aff_id ;
  cluster_affinity_env : list (core_id * aff_id) ;
  cluster_affinity_tasks : aff_id -> list task_id ;

  (* ensures in the cluster each core has (at most) a single affinity
  *)
  cluster_affinity_map : core_id -> option aff_id :=
    findE cluster_affinity_env ;

  (* DOUBLE CHECK! returns the cores in each affinity *)
  cluster_affinity_cores : aff_id -> list core_id :=
    v_filter_ks cluster_affinity_env ;

  (* ensures that each core in the cluster is in one and only one
     affinity *)
  cluster_cores : list core_id :=
    concat (map cluster_affinity_cores cluster_affinities) ;

  cluster_tasks : list task_id :=
    concat (map cluster_affinity_tasks cluster_affinities) ;
}.                            

(********************************************************************)
(*** ARRIVAL SEQUENCE COMPONENTS *)

(* Purely dynamic events (advance notification, job termination,
scheduler activation): true -> to preemptible, false -> to
non-preemptible. (IAR:) job (non-)preemptible between d1 and d2, or
(IAR1:) after d1 (relative to global time t, i.e. after t+d1) *)
Variant AEvent := IAR (j: job_id) (d1 d2: duration) (b: bool) 
                  | IAR1 (j: job_id) (d1: duration) (b: bool) 
                  | JEND (j: job_id) 
                  | ACT.

(* Variant SEvent := SEnter (j: job_id) (z: sec_id) 
                  | SExit (j: job_id) (z: sec_id).
*)

(* Resource request message: requests set of locks (the critical
   section to access is only needed for consistency checking) *)
Variant ReqMs := LReq (rs: list res_id) (z: sec_id).

(* Release notification message. also contains information needed for
   consistency checking: releasing job, last critical section, and
   previous ones (in case the lock has been used for more) *)
Variant NotMs := RNot (j: job_id) (s: sec_id) (zs: list sec_id).

(* lock events: LR- lock request (or access requests): a job requests
         access to a critical section (implicitly, requesting the
         corresponding locks). RN- unlocking notification: a resource
         is unlocked by a job, with a given use history (the critical
         sections the lock has been used to sequentially access), only
         needed for consistency checking. 
         SEnter - enter a section. SExit - exit a section *)
Variant LEvent : Type := 
       | LR : forall (j: job_id) (rq: ReqMs), LEvent
       | RN : forall (r: res_id) (rn: NotMs), LEvent
       | SEnter : forall (j: job_id) (z: sec_id), LEvent 
       | SExit : forall (j: job_id) (z: sec_id), LEvent.

(* events: AE- can request the scheduler to activate in the future;
   AE- event-based activation request; 
   JA- job arrival (with data and id) on a core at given time; 
   LE- timed lock event 
   (NOTE: JA could be included in AEvent)
*)
Variant Event : Type := AE : forall (t: instant) (a: AEvent), Event 
                      | LE : forall (t: instant) (le: LEvent), Event
                      | JA : forall (t: instant) (c: core_id) (i: job_id)
                                    (j: BaseJob), Event.

(* job including arrival info (time and core, but not the id) *)
Record Job : Type := J3 {
  arrival_time : instant ;
  arrival_core : core_id ;
  base_job : BaseJob ;

  j_task_id : task_id := job_task base_job ;
}.

(*** Type abbreviations ************************************************)

(* job arrivals at a given time *)
Definition arv_type : Type := (time * list (job_id * Job)).

(* incoming lock events at a given time *)
Definition larv_type : Type := (time * list LEvent).

(* activation requests at a given time *)
Definition act_type : Type := (time * list AEvent).

(* lists of events *)
Definition arvs_type : Type := list arv_type.

Definition larvs_type : Type := list larv_type.

Definition acts_type : Type := list act_type.

(******** Handling Model-Frame Arrival Information ********************)

(*** Derive preemptive sections ***************************************)

(* Derive preemptive sections from activation requests stored in
   themodel frame *)
Definition mk_preempt_sections (ls: acts_type) (j: job_id) :
  list (time * time) :=
  fold_right (fun x xs => match x with
                          | IAR y d1 d2 true =>
                                if T_eqb y j then (d1,d2) :: xs else xs
                          | _ => xs    
                          end) nil (concat (map snd ls)).

Definition mk_npreempt_sections (ls: acts_type) (j: job_id) :
  list (time * time) :=
  fold_right (fun x xs => match x with
                          | IAR y d1 d2 false =>
                                if T_eqb y j then (d1,d2) :: xs else xs
                          | _ => xs    
                          end) nil (concat (map snd ls)).

Definition mk_toggle_points (ls: acts_type) (j: job_id) :
  list (time * bool) :=
  fold_right (fun x xs => match x with
                          | IAR1 y d1 b =>
                                if T_eqb y j then (d1,b) :: xs else xs
                          | _ => xs    
                          end) nil (concat (map snd ls)).


(*
  let ls1 := filter (fun x => match x with | IAR y _ _ true =>
                                             if eqb y j then true else false
                                           | _ => false    
                              end)
                    (concat (map snd ls))
  in map (fun x => match x with IAR _ d1 d2 true => (d1, d2) end) ls1.
*)

(*** Partition lock envents *******************************************)

(* partitioning the lock events stored in the model frame *)

(* lock requests: job and critical section it wants to access *)
Definition lr_type : Type := job_id * ReqMs.
Definition lrs_type : Type := list lr_type.

(* release notifications: released lock, releasing job, and use
   history for that lock in that job (the latter for consistency
   checking, currently not maintained) *)
Definition rn_type : Type := res_id * NotMs.
Definition rns_type : Type := list rn_type.
(* Definition acs_type : Type := list ActMs. *)

(* discriminate over a lock event: either a lock request or a release
   notification *)
Definition discr_levent (l: LEvent) (ls: lrs_type * rns_type) :
  lrs_type * rns_type :=
  match ls with
  | (ls1, ls2) =>   
    match l with
    | LR j rq => ((j, rq) :: ls1, ls2)
    | RN r rn => (ls1, (r, rn) :: ls2)
    | _ => ls
    end end.                

(* partition a list of lock events *)
Definition part_levents (ls : list LEvent) :
  lrs_type * rns_type :=
  fold_right discr_levent (nil, nil) ls.

Definition LR_levents (ls : list LEvent) :
  lrs_type := fst (part_levents ls).

Definition RN_levents (ls : list LEvent) :
  rns_type := snd (part_levents ls).


(** LOCK REQUESTS *)

(* gives the incoming lock requests at a given time *)
Definition LRs (ls: larvs_type) : list (time * lrs_type) :=
  map (fun x => (fst x, LR_levents (snd x))) ls.

(* full information about LRs per job (to be composed with LRs) *)
Definition lrs_by_job (j: job_id) (tls: list (time * lrs_type)) :
  list (time * lrs_type) := 
  let f := (fun lrs => filter (fun x => T_eqb (fst x) j) lrs) in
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
  map (fun x => (fst x, RN_levents (snd x))) ls.

(* full information about RNs per resource (to be composed with RNs) *)
Definition rns_by_res (r: res_id) (tus: list (time * rns_type)) :
  list (time * rns_type) := 
  let f := (fun rns => filter (fun x => T_eqb (fst x) r) rns) in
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


(** Interface functions *)

(* gives the incoming access requests for a job, originating from the
   list of incoming lock events through LRs *)
Definition new_lock_reqs (larvs: larvs_type) (j: job_id) :
  option (time * list ReqMs) :=
  snd (simpl_lrs_by_job (LRs larvs) j).

(* all the release notifications, given a list of resources *)
Definition all_new_rel_notifs (larvs: larvs_type) (rs: list res_id) :
  list (res_id * option (time * NotMs)) :=
  map (map_rns_by_res larvs) rs.


(*************************************************************************)

Definition ReqMs2csec (r: ReqMs) : sec_id :=
  match r with
(*  | AReq z => z *)
  | LReq _ z => z end.

Definition map_ReqMs2csecs (rs: list ReqMs) : list sec_id :=
  map ReqMs2csec rs.
                                                              
Definition ReqMs2ress (css: list (sec_id * CSec)) (r: ReqMs) :
  list res_id :=
  match r with
(*  | AReq z => match (findE css z) with
              | Some x => cs_locks x
              | None => nil
              end            *)
  | LReq ls _ => ls end.

Definition map_ReqMs2ress (css: list (sec_id * CSec)) (rs: list ReqMs) :
  list res_id :=
  concat (map (ReqMs2ress css) rs).

Definition TimedReqMs2ress (css: list (sec_id * CSec))
           (t: time) (r: ReqMs) :
  list (res_id * time) :=
  match r with
(*  | AReq z => match (findE css z) with
              | Some x => map (fun x => (x, t)) (cs_locks x)
              | None => nil
              end            *)
  | LReq ls _ => map (fun x => (x,t)) ls end.

Definition map_TimedReqMs2ress (css: list (sec_id * CSec))
           (w: option (list ReqMs * (time * duration))) :
  list (res_id * time) :=
  match w with
  | Some z =>
    let tm := fst (snd z)
    in let rs := fst z              
       in concat (map (TimedReqMs2ress css tm) rs)
  | _ => nil end.

Definition NotifExtract (x: option (time * NotMs)) :
  option (job_id * time) :=
  match x with
  | Some (t, RNot j _ _) => Some (j, t)
  | _ => None end.                               

Definition map_NotifExtract (ws: list (res_id * option (time * NotMs))) :
  list (res_id * option (job_id * time)) :=
  mapE NotifExtract ws.


