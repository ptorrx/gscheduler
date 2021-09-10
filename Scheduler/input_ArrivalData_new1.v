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

(*** ARCHITECTURE *****************************************************)

(** Multicore and scheduling architecture: cores, partitioned by
   affinities, partitioned by clusters. Clusters induce partitioned
   scheduling, affinities do not. NOTE: an affinity should be mapped
   to a list of clusters *)
Record Arch : Type := AA {
  (* 1: core list *)
  A_base_core_list : list core_id ;                        
  (* 2: maps cores to affinities *)
  A_core2affinities : core_id -> list aff_id ;
  (* 3: maps affinities to clusters *)
  A_core2cluster : core_id -> clus_id ;

  (* derived *)
  present_cores : list core_id :=
    nodupL _ A_base_core_list ;
(*  A_core_list : list core_id :=
    nodupL _ A_base_core_list ; *)
  
(*  A_core2cluster (c: core_id) : clus_id :=
    A_affinity2cluster (A_core2affinity c) ;
*)
  
  A_affinity_list_map (cs: list core_id) : list aff_id :=
    get_flat_image A_core2affinities cs ;
(*    concat (Map_image A_core2affinity cs) ; *)

  (* affinity list (without duplicates) *)
  A_affinity_list : list aff_id :=
    A_affinity_list_map present_cores ;
  
  A_cluster_list_map (bs: list core_id) : list clus_id :=
    get_image A_core2cluster bs ; 

  (* cluster list (without duplicates) *)
(*  A_cluster_list : list clus_id :=
    A_cluster_list_map A_core_list ; *)
  present_clusters : list clus_id :=
    A_cluster_list_map present_cores ;

  A_cluster2cores (l: clus_id) : list core_id :=
    get_ct_image A_core2cluster present_cores l ;
  
  A_affinity2cores (a: aff_id) : list core_id :=
    get_flat_ct_image A_core2affinities present_cores a ;

  A_location2cores (l: clus_id) (a: aff_id) : list core_id :=
    intersect (A_cluster2cores l) (A_affinity2cores a) ;
                               
(*  A_cluster2cores (l: clus_id) : list core_id :=
    concat (map A_affinity2cores (A_cluster2affinity l)) ; *)

  A_core_speed (c: clus_id) : nat ;

  A_affinity2ress (a: aff_id) : list res_id ;

(*  A_res_list : list res_id :=
    get_flat_image A_affinity2ress A_affinity_list ; *)
  present_ress : list res_id :=
    get_flat_image A_affinity2ress A_affinity_list ;
    
  A_res2affinities (r: res_id) : list aff_id :=
    get_flat_ct_image A_affinity2ress A_affinity_list r ;

  A_res_mutex (r: res_id) : option nat ;

  A_res_direct (r: res_id) : bool ;
  
(*  
  A_base_res_list : list res_id ;  

  A_res_list : list res_id :=
    nodupL _ A_base_res_list ;

  A_res2affinity (r: res_id) : list aff_id ;
*)  
}. 


(*** BASIC MODEL COMPONENTS *)

(* Definition of resource. the fields are not currently used; 'local'
   is meant to be checked for consistency; we only consider mutual
   exclusion (mutex true); we do not allow for spinning (direct_access
   false) *)
(*
Record Resource : Type := {
  local : option (list core_id) ; (* if none, global *)
  mutex : bool ;          (* mutual exclusion: true by default *)
  direct_acccess : bool ;  (* preempt-resume: false by default *)
  }.
*)

Variant CSTag := MutEx | NPreempt | Preempt | Reentrant (n: nat).

(* Critical sections - cs_locks: the locks that are needed to access
   the section; this is used in the scheduling. All the other
   information is only needed to check trace consistency. cs_earliest,
   cs_latest: earliest and latest start of the section relative to the
   job cost; min_cost, max_cost: minimum and maximum cost of the
   critical section. *)
Record CSec : Type := {
  cs_tags : CSTag ;
  cs_locks : list res_id ;
  cs_earliest : duration ;
  cs_latest : duration ;
  min_cost : duration ;
  max_cost : duration ;

  fully_NP : bool ;

  earliest_end := cs_earliest + min_cost ;
  latest_end := cs_latest + max_cost ;
  }.


(* Variant BlockBeh : Type := SpinT | SuspendT | PreemptT. *)

(* immutable task data; includes period, deadline, cost;
   non-preemptive sections; critical sections; a basic notion of
   critical section workflow *)
Record Tasks : Type := TK {
  task_base_list : list task_id ; 

(*  task_list : list task_id := nodupL _ task_base_list ; *)
  present_tasks : list task_id := nodupL _ task_base_list ;
                           
  period : task_id -> duration ;         (* minimum inter-arrival time *) 
  
  task_deadline : task_id -> duration ; (* relative deadline *)
  task_cost : task_id -> duration ;   (* worst case execution time *)

(*  task_np_slices : list (duration * duration) ; (* non-preemptive slices;
                                  durations are relative to cost;  
                                  duration 1: from job start to slice start; 
                                  duration 2: slice duration *)
*)
  task_NP_bias : task_id -> bool ;
  task_suspend_bias : task_id -> bool ;
  
  task_crt_secs : task_id -> list (sec_id * CSec) ;
  task_csec_flow : task_id -> bunch sec_id ;

  job_task : job_id -> task_id ;
  }.

(*
(* immutable task data; includes period, deadline, cost;
   non-preemptive sections; critical sections; a basic notion of
   critical section workflow *)
Record Task : Type := TK {
  period : duration ;         (* minimum inter-arrival time *) 
  
  task_deadline : duration ; (* relative deadline *)
  task_cost : duration ;   (* worst case execution time *)

(*  task_np_slices : list (duration * duration) ; (* non-preemptive slices;
                                  durations are relative to cost;  
                                  duration 1: from job start to slice start; 
                                  duration 2: slice duration *)
*)
  task_NP_bias : bool ;
  task_crt_secs : list (sec_id * CSec) ;
  task_csec_flow : bunch sec_id ;
  }.

*)
(*
(* basic, immutable job data given to the scheduler; optional info can 
    override the corresponding task-related one *)
Record BaseJob : Type := BJ {
  job_task : task_id ;                         
  
  job_deadline : option duration ;   
  job_cost : option duration ;    

(*  job_np_slices : option (list (time * time)) ; *)
  job_NP_bias : option bool ;
  job_crt_secs : option (list (sec_id * CSec)) ;
  job_csec_flow : option (bunch sec_id) ;
  }.
 *)
(*
(* NOTE: REDUNDANCIES. 
   a cluster of cores, and the tasks that are allowed to run on those
   cores. Clusters are meant to partition the cores exhaustively (each
   core belongs to a single cluster). They are further partitioned by
   affinities, and the set of the cluster cores is defined so to
   ensure this.  *)
Record Cluster : Type := {
  (*  cluster_affinities : list aff_id ;  (* NOT needed *) *)
  cluster_cores : list core_id ;
  cluster_affinity_map : core_id -> list aff_id ;
(*  cluster_affinity_tasks : aff_id -> list task_id ; (* NOT needed *) *)

  (* ensures in the cluster each core has (at most) a single affinity
   *)
(*
  (* Alternatively, store affinity information with the cores. *)
  cluster_affinity_map : core_id -> list aff_id :=
    findEL cluster_affinity_env ;
*)
  (* DOUBLE CHECK! returns the cores in each affinity *)
(*  cluster_affinity_cores : aff_id -> list core_id := 
    v_filter_ks cluster_affinity_env ;
*)

  (* ensures that each core in the cluster is in one and only one
     affinity *)
(*  cluster_cores : list core_id := (* WRONG *)
    concat (map cluster_affinity_cores cluster_affinities) ;
*)
(*
  cluster_tasks : list task_id :=  (* WRONG *)
    concat (map cluster_affinity_tasks cluster_affinities) ; *)
}.                            
*)

(*
Record Cluster : Type := {
  cluster_affinities : list aff_id ;  (* NOT needed *)
  cluster_affinity_env : list (core_id * aff_id) ;
  cluster_affinity_tasks : aff_id -> list task_id ; (* NOT needed *)

  (* ensures in the cluster each core has (at most) a single affinity
   *)
  (* Alternatively, store affinity information with the cores. *)
  cluster_affinity_map : core_id -> list aff_id :=
    findEL cluster_affinity_env ;

  (* DOUBLE CHECK! returns the cores in each affinity *)
  cluster_affinity_cores : aff_id -> list core_id := 
    v_filter_ks cluster_affinity_env ;

  (* ensures that each core in the cluster is in one and only one
     affinity *)
  cluster_cores : list core_id := (* WRONG *)
    concat (map cluster_affinity_cores cluster_affinities) ;

  cluster_tasks : list task_id :=  (* WRONG *)
    concat (map cluster_affinity_tasks cluster_affinities) ;
}.                            
*)

(*
Record Core : Type := {
  core_cluster : clus_id ;
  core_speed : nat ;
}.
*)

(********************************************************************)
(*** ARRIVAL SEQUENCE COMPONENTS *)

(* Timed events: timer-based, purely dynamic. Changes job sched state
for the next d time units, according to tag *)
Variant ReqMs := LReq (r: option res_id) 
                      (s: sec_id) (d: option duration).  
(*
(* Timed events: timer-based, purely dynamic. JobNPreempt: make job
non-preemptible for the next d time units *)
Variant TEvent := JobNPreempt (c: core_id) (j: job_id) (d: duration)  
               | JobPreempt (c: core_id) (j: job_id) (d: duration).   
*)
(*
(* Purely dynamic events (advance notification, job termination,
scheduler activation): true -> to preemptible, false -> to
non-preemptible. (IAR:) job (non-)preemptible between d1 and d2, or
(IAR1:) after d1 (relative to global time t, i.e. after t+d1) *)
Variant AEvent := IAR (j: job_id) (d1 d2: duration) (b: bool) 
                  | IAR1 (j: job_id) (d1: duration) (b: bool) 
                  | JEND (j: job_id) 
                  | ACT.
*)

(* Variant SEvent := SEnter (j: job_id) (z: sec_id) 
                  | SExit (j: job_id) (z: sec_id).
*)

(* Resource request message: requests to be granted access to
resources that are still nedded to enter a critical section (they
should be a subset of the resources which are associated with the
section) *)
(* Variant ReqMs := LReq (rs: list res_id) (z: sec_id). *)

(* Release notification message: exiting some critical sections, it
releases some of the resources which had been locked in those sections
(some locks might have been obtained, or may be retained, in
connection with other sections). Notice that a lock is identied by
section, resource and granting time. *)
Variant NotMs := RNot (r: option res_id) (z: sec_id) (t: time).

(* Section events: either entering or exiting a section. This may
involve requesting locks or releasing them. Reques/release become
effective at scheduler activation. Each event is associated with a
single section. There can be more events coming at the same time
(though this might not be the case if they are requests). *)
Variant SEntry := SENT (c: core_id) (j: job_id) (rqs: list ReqMs).     

Variant SExit := EXT (c: core_id) (j: job_id) (rns: list NotMs).

(*
lock events: LR- lock request (or access requests): a job requests
         access to a critical section (implicitly, requesting the
         corresponding locks). RN- unlocking notification: a resource
         is unlocked by a job, with a given use history (the critical
         sections the lock has been used to sequentially access), only
         needed for consistency checking.  SEnter - enter a
         section. SExit - exit a section 

 events: AE- can request the scheduler to activate in the future;
   AE- event-based activation request; 
   JA- job arrival (with data and id) on a core at given time; 
   LE- timed lock event 
   (NOTE: JA could be included in AEvent)
 *)
(*
   ACT- event-based scheduler activation;
   JA- job arrival (with data and id) on a core at given time; 
   JC- set job to complete;
   TE- timer events;
   SE- section events 
*)
Variant TEvent : Type :=  TACT : forall (t: instant), TEvent 
  | TJA : forall (t: instant) (c: core_id) (i: job_id), TEvent
  | TJC : forall (t: instant) (j: job_id), TEvent
(*  | TE : forall (t: instant) (e: TEvent), Event  *)
  | TEN : forall (t: instant) (le: list SEntry), TEvent
  | TEX : forall (t: instant) (le: list SExit), TEvent.  

Variant Event : Type :=  ACT : Event 
  | JA : forall (c: core_id) (i: job_id), Event
  | JC : forall (j: job_id), Event
(*  | TE : forall (t: instant) (e: TEvent), Event  *)
  | EN : forall (le: list SEntry), Event
  | EX : forall (le: list SExit), Event.  


(* job including arrival info (unsync time and core, but not the id) *)
Record AJob : Type := J2 {
  arrival_time : instant ;
  arrival_core : core_id ;
(*  base_job : BaseJob ;

  j_task_id : task_id := job_task base_job ; *)
}.

(*** Type abbreviations ************************************************)

(* job arrivals at a given time on a given core, with ids *)
Definition arv_type : Type := (job_id * AJob).

Definition compl_type : Type := (time * job_id).

(* incoming lock events at a given time (system time) *)
Definition entry_type : Type := (time * list SEntry).

Definition exit_type : Type := (time * list SExit). 

(* activation requests at a given time *)
(* Definition tevent_type : Type := (time * list SEntry). *)

(* lists of events *)
 (* Definition arvs_type : Type := list arv_type. *)

Definition arvs_type : Type := list arv_type.

Definition compls_type : Type := list compl_type.

Definition entries_type : Type := list entry_type.

Definition exits_type : Type := list exit_type.

(* Definition tevents_type : Type := list tevent_type. *)

(******** Handling Model-Frame Arrival Information ********************)

Definition JEnv : Type -> Type := Env job_id.
Definition TEnv : Type -> Type := Env task_id.
Definition CEnv : Type -> Type := Env core_id.
Definition LEnv : Type -> Type := Env clus_id.
Definition AEnv : Type -> Type := Env aff_id.
Definition SEnv : Type -> Type := Env sec_id.
Definition REnv : Type -> Type := Env res_id.

Definition Req : Type := (job_id * option res_id *
                               option duration * (sec_id * time)).

(* Definition LKEnv : Type -> Type := Env (option (sec_id * res_id)).  *)
Definition JRDSTEnv : Type -> Type := Env Req.

(* the type of the lock request info of a job: that is, the request,
   the request time, and received service at request time (unvaried at
   granting time) *) 
(* Definition ReqInfo : Type := (list ReqMs * (time * duration)). *)

(* 1st time: system time; 2nd time: scheduler time / timeout *)
Definition ReqInfo : Type := (Req * (time * core_id)).

(* 2nd time: scheduler time *)
Definition SecResReq (r: ReqInfo) : bool :=
  match r with
  | (_, Some _, None, _, _) => true | _ => false end.

Definition SecReq (r: ReqInfo) : bool :=
  match r with
  | (_, None, None, _, _) => true | _ => false end.

(* 2nd time: timeout *)
Definition TimedResReq (r: ReqInfo) : bool :=
  match r with
  | (_, Some _, Some _, _, _) => true | _ => false end.
                              
Definition TimedReq (r: ReqInfo) : bool :=
  match r with
  | (_, None, Some _, _, _) => true | _ => false end.


Definition CondReq (r: ReqInfo) : bool :=
  match r with
  | (_, _, Some _, _, _) => true | _ => false end.

Definition UncondReq (r: ReqInfo) : bool :=
  match r with
  | (_, _, None, _, _) => true | _ => false end.

(*
(* 1st time: system time; 2nd time: scheduler time *)
Definition ReqInfo : Type := ((job_id * res_id) *
                                      (core_id * sec_id * (time * time))).

(* Definition HeldInfos : Type := REnv (sec_id * time). *)

Definition LockInfo : Type := ((job_id * res_id) * (sec_id * time)).
*)
(*
Definition input_Reqs' : duration -> entries_type -> JEnv ReqInfos.
Admitted.
*)

(* t is the scheduler time *)
Definition flatten_ReqMs {A: Type} (t: time) (a: A)
           (c: core_id) (j: job_id) (rm: ReqMs) : (Req * (A * core_id)) :=
  match rm with
  | LReq r z d => (j, r, d, (z, t), (a, c)) end.

(*
    fold_right (fun x ys => (true, ((j, Some x), (z, t)), (a, c)) :: ys)
               [(true, ((j, None), (z, t)), (a, c))] rs
  end.  
*)
(*
Definition flatten_tevent (t: time) (tev: TEvent) :
  Req * (time * core_id)) :=
 (*  ((job_id * option res_id * sec_id * bool) * (A * time * core_id)) := *)
  match tev with
  | Timer c j d r z => (false, ((j, r), (z, t)), (d, c))
  end.  
*)

Definition flatten_entry (t: time) (a: time) (e: SEntry) :
   JRDSTEnv (time * core_id) :=
  match e with
  | SENT c j rqs => map (flatten_ReqMs t a c j) rqs 
  end.

(* t is the scheduler time;  
  (fst e) is the time at which the request has been delivered
(system time, not scheduler time) *)
Definition input_Reqs (t: time) (e: (time * list SEntry)) :
  list ReqInfo := concat (map (flatten_entry (fst e) t) (snd e)).

Definition input_SEntries (t: time) (es: entries_type) :
  list ReqInfo := concat (map (input_Reqs t) es).

(*
(* (fst e) is the time at which the request has been delivered
(system time, not scheduler time) *)
Definition input_TEvs (e: (time * list TEvent)) :
  list ReqInfo := map (flatten_tevent (fst e)) (snd e).

Definition input_TEvents (es: tevents_type) :
  list ReqInfo := concat (map input_TEvs es).
*)


(***************************************************************************)


(*

(****************************************************************************)

Definition LKEnv : Type -> Type := Env (option (sec_id * res_id)).
Definition BJRSEnv : Type -> Type :=
  Env (bool * ((job_id * option res_id) * (sec_id * time))).

(* the type of the lock request info of a job: that is, the request,
   the request time, and received service at request time (unvaried at
   granting time) *) 
(* Definition ReqInfo : Type := (list ReqMs * (time * duration)). *)

(* 1st time: system time; 2nd time: scheduler time / timeout *)
Definition ReqInfo : Type := (bool *
                              (job_id * option res_id *
                               (sec_id * time)) *
                              (time * core_id)).

(* 2nd time: scheduler time *)
Definition SecResReq (r: ReqInfo) : bool :=
  match r with
  | (true, ((_, Some _), _), _) => true | _ => false end.

Definition SecReq (r: ReqInfo) : bool :=
  match r with
  | (true, ((_, None), _), _) => true | _ => false end.

(* 2nd time: timeout *)
Definition TimedResReq (r: ReqInfo) : bool :=
  match r with
  | (false, ((_, Some _), _), _) => true | _ => false end.
                              
Definition TimedReq (r: ReqInfo) : bool :=
  match r with
  | (false, ((_, None), _), _) => true | _ => false end.

(*
(* 1st time: system time; 2nd time: scheduler time *)
Definition ReqInfo : Type := ((job_id * res_id) *
                                      (core_id * sec_id * (time * time))).

(* Definition HeldInfos : Type := REnv (sec_id * time). *)

Definition LockInfo : Type := ((job_id * res_id) * (sec_id * time)).
*)
(*
Definition input_Reqs' : duration -> entries_type -> JEnv ReqInfos.
Admitted.
*)

(* t is the interrupt arrival system time *)
Definition flatten_ReqMs {A: Type} (t: time) (a: A)
           (c: core_id) (j: job_id) (rm: ReqMs) :
  BJRSEnv (A * core_id) :=
  match rm with
  | LReq rs z =>
    fold_right (fun x ys => (true, ((j, Some x), (z, t)), (a, c)) :: ys)
               [(true, ((j, None), (z, t)), (a, c))] rs
  end.  

Definition flatten_entry {A: Type} (t: time) (a: A) (e: SEntry) :
  BJRSEnv (A * core_id) :=
  match e with
  | ENT c j rqs => flatten_ReqMs t a c j rqs end.

(* t is the scheduler time;  
  (fst e) is the time at which the request has been delivered
(system time, not scheduler time) *)
Definition input_Reqs (t: time) (e: (time * list SEntry)) :
  list ReqInfo := concat (map (flatten_entry (fst e) t) (snd e)).

Definition input_SEntries (t: time) (es: entries_type) :
  list ReqInfo := concat (map (input_Reqs t) es).


Definition flatten_tevent (t: time)
           (tev: TEvent) :
  (bool * (job_id * option res_id * (sec_id * time)) * (time * core_id)) :=
 (*  ((job_id * option res_id * sec_id * bool) * (A * time * core_id)) := *)
  match tev with
  | Timer c j d r z => (false, ((j, r), (z, t)), (d, c))
  end.  

(* (fst e) is the time at which the request has been delivered
(system time, not scheduler time) *)
Definition input_TEvs (e: (time * list TEvent)) :
  list ReqInfo := map (flatten_tevent (fst e)) (snd e).

Definition input_TEvents (es: tevents_type) :
  list ReqInfo := concat (map input_TEvs es).



(***************************************************************************)
*)

(*

(*
(* to be merged with previous env *)
Definition input_Reqs (serv: duration) (es: entries_type) :
  JEnv ReqInfos := concat (map (input_Req serv) es).
*)

(* Definition input_Req (serv: duration) (e: (time * list SEntry))
(jenv: JEnv ReqInfos) : JEnv ReqInfos := let t := fst e in let ls :=
snd e in let jenv1 := map (flatten_entry (serv, t)) ls in jenv1 ++
jenv.
  
Definition input_Reqs (serv: duration) (es: entries_type) : JEnv
  ReqInfos := fold_right (input_Req serv) nil es.  *) (* Definition
  input_Nots' : exits_type -> JEnv HeldInfos.  Admitted.  *)

Definition flatten_NotMs (rm: NotMs) : REnv (sec_id * time) :=
  match rm with | RNot rs => rs end.

(* the time tag is the scheduler time at which the resource became
locked (needed to identify the lock) *)
Definition flatten_exit (e: SExit) : JREnv (sec_id * time)
  := match e with | EXT _ j rns => let ls := flatten_NotMs rns
                                 in map (fun x => ((j, fst x), snd x)) ls end.
(*
Definition input_Not {A: Type} (e: A * list SExit) : JEnv HeldInfos :=
  map flatten_exit (snd e).
*)  
 
Definition input_Nots (es: exits_type) : list LockInfo :=
  concat (map flatten_exit (concat (map snd es))).
  
(*
Definition Held_convert (ns: job_id * HeldInfos) :
  REnv LockedInfos :=
  let j := fst ns
  in let ls := snd ns              
  in map (fun x => (fst x, (j, snd x))) ls.
*)


Definition ReqContent : Type := (time * (time * (res_id * sec_id))).

Definition RReqInfo : Type :=
  (core_id * (job_id * ReqContent)).

Definition reformat_ReqInfo (x: ReqInfo) : RReqInfo :=
  match x with | ((j, r), (c, s, (t1, t2))) =>
                 (c, (j, (t1, (t2, (r, s))))) end.

Definition reformat_ReqInfos (xs : list ReqInfo) : list RReqInfo :=
  map reformat_ReqInfo xs.


*)



(***********************************************************************)
(*************** OLD ****************************************************)
(*

Definition LKEnv : Type -> Type := Env (option (sec_id * res_id)).
Definition JREnv : Type -> Type := Env (job_id * res_id).

(* 1st time: system time; 2nd time: scheduler time *)
Definition ReqInfo : Type := ((job_id * res_id) *
                                      (core_id * sec_id * (time * time))).

(* Definition HeldInfos : Type := REnv (sec_id * time). *)

Definition LockInfo : Type := ((job_id * res_id) * (sec_id * time)).

(*
Definition input_Reqs' : duration -> entries_type -> JEnv ReqInfos.
Admitted.
*)

Definition flatten_ReqMs {A: Type} (a: A)
           (c: core_id) (j: job_id) (rm: ReqMs) :
  JREnv (core_id * sec_id * A) :=
  match rm with
  | LReq rs z =>
    fold_right (fun x ys => ((j, x), (c, z, a)) :: ys) nil rs end.  

Definition flatten_entry {A: Type} (a: A) (e: SEntry) :
  JREnv (core_id * sec_id * A) :=
  match e with
  | ENT c j rqs => flatten_ReqMs a c j rqs end.

(* the time tag is the time at which the request has been delivered
(system time, not scheduler time) *)
Definition input_Reqs (t: time) (e: (time * list SEntry)) :
  list ReqInfo := concat (map (flatten_entry (fst e, t)) (snd e)).

Definition input_SEntries (t: time) (es: entries_type) :
  list ReqInfo := concat (map (input_Reqs t) es).


(*
(* to be merged with previous env *)
Definition input_Reqs (serv: duration) (es: entries_type) :
  JEnv ReqInfos := concat (map (input_Req serv) es).
*)

(* Definition input_Req (serv: duration) (e: (time * list SEntry))
(jenv: JEnv ReqInfos) : JEnv ReqInfos := let t := fst e in let ls :=
snd e in let jenv1 := map (flatten_entry (serv, t)) ls in jenv1 ++
jenv.
  
Definition input_Reqs (serv: duration) (es: entries_type) : JEnv
  ReqInfos := fold_right (input_Req serv) nil es.  *) (* Definition
  input_Nots' : exits_type -> JEnv HeldInfos.  Admitted.  *)

Definition flatten_NotMs (rm: NotMs) : REnv (sec_id * time) :=
  match rm with | RNot rs => rs end.

(* the time tag is the scheduler time at which the resource became
locked (needed to identify the lock) *)
Definition flatten_exit (e: SExit) : JREnv (sec_id * time)
  := match e with | EXT _ j rns => let ls := flatten_NotMs rns
                                 in map (fun x => ((j, fst x), snd x)) ls end.
(*
Definition input_Not {A: Type} (e: A * list SExit) : JEnv HeldInfos :=
  map flatten_exit (snd e).
*)  
 
Definition input_Nots (es: exits_type) : list LockInfo :=
  concat (map flatten_exit (concat (map snd es))).
  
(*
Definition Held_convert (ns: job_id * HeldInfos) :
  REnv LockedInfos :=
  let j := fst ns
  in let ls := snd ns              
  in map (fun x => (fst x, (j, snd x))) ls.
*)


Definition ReqContent : Type := (time * (time * (res_id * sec_id))).

Definition RReqInfo : Type :=
  (core_id * (job_id * ReqContent)).

Definition reformat_ReqInfo (x: ReqInfo) : RReqInfo :=
  match x with | ((j, r), (c, s, (t1, t2))) =>
                 (c, (j, (t1, (t2, (r, s))))) end.

Definition reformat_ReqInfos (xs : list ReqInfo) : list RReqInfo :=
  map reformat_ReqInfo xs.


*)

(*************************************************************************)

(* SUPERSEDED: 

Definition ReqInfos : Type := REnv ((duration * time) * sec_id).

Definition HeldInfos : Type := REnv (sec_id * time).

Definition LockedInfos : Type := JEnv (sec_id * time).

(*
Definition input_Reqs' : duration -> entries_type -> JEnv ReqInfos.
Admitted.
*)

Definition flatten_ReqMs {A: Type} (a: A) (rm: ReqMs) :
  REnv (A * sec_id) :=
  match rm with
  | LReq rs z => fold_right (fun x ys => (x, (a, z)) :: ys) nil rs end.  

Definition flatten_entry {A: Type} (a: A) (e: SEntry) :
  (job_id * (REnv (A * sec_id))) :=
  match e with
  | ENT j rqs => (j, flatten_ReqMs a rqs) end.

(* the duration is the service received by the job at the moment the
scheduler reads the request; the time tag is the time at which the
request has been delivered (system time, not scheduler time) *)
Definition input_Req (serv: duration) (e: (time * list SEntry)) :
  JEnv ReqInfos := map (flatten_entry (serv, (fst e))) (snd e).
  
Definition input_Reqs (serv: duration) (es: entries_type) :
  JEnv ReqInfos := concat (map (input_Req serv) es).

(* Definition input_Req (serv: duration) (e: (time * list SEntry))
(jenv: JEnv ReqInfos) : JEnv ReqInfos := let t := fst e in let ls :=
snd e in let jenv1 := map (flatten_entry (serv, t)) ls in jenv1 ++
jenv.
  
Definition input_Reqs (serv: duration) (es: entries_type) : JEnv
  ReqInfos := fold_right (input_Req serv) nil es.  *) (* Definition
  input_Nots' : exits_type -> JEnv HeldInfos.  Admitted.  *)

Definition flatten_NotMs (rm: NotMs) : REnv (sec_id * time) :=
  match rm with | RNot rs => rs end.

(* the time tag is the scheduler time at which the resource became
locked (needed to identify the lock) *)
Definition flatten_exit (e: SExit) : (job_id * (REnv (sec_id * time)))
  := match e with | EXT j rns => (j, flatten_NotMs rns) end.

Definition input_Not {A: Type} (e: A * list SExit) : JEnv HeldInfos :=
  map flatten_exit (snd e).
   
Definition input_Nots (es: exits_type) : JEnv HeldInfos :=
  concat (map input_Not es).
  

Definition Held_convert (ns: job_id * HeldInfos) :
  REnv LockedInfos :=
  let j := fst ns
  in let ls := snd ns              
  in map (fun x => (fst x, (j, snd x))) ls.

*)




(* (*** Derive preemptive sections
***************************************)

(* Derive preemptive sections from activation requests stored in
   themodel frame *) Definition mk_preempt_sections (ls: acts_type)
   (j: job_id) : list (time * time) := fold_right (fun x xs => match x
   with | IAR y d1 d2 true => if T_eqb y j then (d1,d2) :: xs else xs
   | _ => xs end) nil (concat (map snd ls)).

Definition mk_npreempt_sections (ls: acts_type) (j: job_id) : list
  (time * time) := fold_right (fun x xs => match x with | IAR y d1 d2
  false => if T_eqb y j then (d1,d2) :: xs else xs | _ => xs end) nil
  (concat (map snd ls)).

Definition mk_toggle_points (ls: acts_type) (j: job_id) : list (time *
  bool) := fold_right (fun x xs => match x with | IAR1 y d1 b => if
  T_eqb y j then (d1,b) :: xs else xs | _ => xs end) nil (concat (map
  snd ls)).

*) (* let ls1 := filter (fun x => match x with | IAR y _ _ true => if
eqb y j then true else false | _ => false end) (concat (map snd ls))
in map (fun x => match x with IAR _ d1 d2 true => (d1, d2) end) ls1.
*) (* (*** Partition lock envents
*******************************************)

(* partitioning the lock events stored in the model frame *)

(* lock requests: job and critical section it wants to access *)
Definition lr_type : Type := job_id * ReqMs.  Definition lrs_type :
Type := list lr_type.

(* release notifications, with releasing job *) Definition rn_type :
Type := job_id * NotMs.  Definition rns_type : Type := list rn_type.
(* Definition acs_type : Type := list ActMs. *)

(* discriminate over a lock event: either a lock request or a release
   notification *) Definition discr_levent (l: SEvent) (ls: lrs_type *
   rns_type) : lrs_type * rns_type := match ls with | (ls1, ls2) =>
   match l with | SEntry j rq => ((j, rq) :: ls1, ls2) | SExit j rn =>
   (ls1, (j, rn) :: ls2) end end.

(* partition a list of lock events *) Definition part_levents (ls :
list SEvent) : lrs_type * rns_type := fold_right discr_levent (nil,
nil) ls.

Definition LR_levents (ls : list SEvent) : lrs_type := fst
  (part_levents ls).

Definition RN_levents (ls : list SEvent) : rns_type := snd
  (part_levents ls).  *)





(* (** LOCK REQUESTS *)

(* gives the incoming lock requests at a given time *) Definition LRs
(ls: larvs_type) : list (time * lrs_type) := map (fun x => (fst x,
LR_levents (snd x))) ls.

(* full information about LRs per job (to be composed with LRs) *)
Definition lrs_by_job (j: job_id) (tls: list (time * lrs_type)) : list
(time * lrs_type) := let f := (fun lrs => filter (fun x => T_eqb (fst
x) j) lrs) in map (fun y => (fst y, f (snd y))) tls.

(* simplified lrs info; we can safely assume that for each incoming
   batch of events, all the lock requests from a job come at the same
   time (the job suspends as soon as it has issued a request) *)
   Definition simpl_lrs_by_job (tls: list (time * lrs_type)) (j:
   job_id) : (job_id * option (time * list ReqMs)) := let tls' :=
   lrs_by_job j tls in match tls' with | nil => (j, None) | w :: ws =>
   let t := fst w in let ls := concat (map (fun x => map snd (snd x))
   tls') in (j, Some (t, ls)) end.

(** RELEASE NOTIFICATIONS *)

(* gives the incoming release notifications at a given time *)
Definition RNs (ls: larvs_type) : list (time * rns_type) := map (fun x
=> (fst x, RN_levents (snd x))) ls.

(* full information about RNs per resource (to be composed with RNs)
*) Definition rns_by_res (r: res_id) (tus: list (time * rns_type)) :
list (time * rns_type) := let f := (fun rns => filter (fun x => T_eqb
(fst x) r) rns) in map (fun y => (fst y, f (snd y))) tus.

(* simplified rns info (recursive computation); we can assume there is
   at most a release notification for each resource (the resource
   cannot be reassigned until the scheduler can process the
   notification) *) Fixpoint simpl_rns_by_res_R (tus: list (time *
   rns_type)) (r: res_id) : (res_id * option (time * NotMs)) := match
   tus with | nil => (r, None) | w :: ws => match (snd w) with | nil
   => simpl_rns_by_res_R ws r | z :: zs => (r, Some (fst w, snd z))
   end end.

(* simplified rns info (top-level) *) Definition simpl_rns_by_res
(tus: list (time * rns_type)) (r: res_id) : (res_id * option (time *
NotMs)) := simpl_rns_by_res_R (rns_by_res r tus) r.

(* gives the optional release notification for a resource, originating
   from the incoming lock events through RNs *) Definition
   map_rns_by_res (larvs: larvs_type) (res: res_id) : (res_id * option
   (time * NotMs)) := let ms := RNs larvs in let w := snd
   (simpl_rns_by_res ms res) in match w with | Some (a, b) => (res,
   Some (a, b)) | _ => (res, None) end.


(** Interface functions *)

(* gives the incoming access requests for a job, originating from the
   list of incoming lock events through LRs *) Definition
   new_lock_reqs (larvs: larvs_type) (j: job_id) : option (time * list
   ReqMs) := snd (simpl_lrs_by_job (LRs larvs) j).

(* all the release notifications, given a list of resources *)
Definition all_new_rel_notifs (larvs: larvs_type) (rs: list res_id) :
list (res_id * option (time * NotMs)) := map (map_rns_by_res larvs)
rs.


(*************************************************************************)

Definition ReqMs2csec (r: ReqMs) : sec_id := match r with (* | AReq z
  => z *) | LReq _ z => z end.

Definition map_ReqMs2csecs (rs: list ReqMs) : list sec_id := map
  ReqMs2csec rs.
                                                              
Definition ReqMs2ress (css: list (sec_id * CSec)) (r: ReqMs) : list
  res_id := match r with (* | AReq z => match (findE css z) with |
  Some x => cs_locks x | None => nil end *) | LReq ls _ => ls end.

Definition map_ReqMs2ress (css: list (sec_id * CSec)) (rs: list ReqMs)
  : list res_id := concat (map (ReqMs2ress css) rs).

Definition TimedReqMs2ress (css: list (sec_id * CSec)) (t: time) (r:
           ReqMs) : list (res_id * time) := match r with (* | AReq z
           => match (findE css z) with | Some x => map (fun x => (x,
           t)) (cs_locks x) | None => nil end *) | LReq ls _ => map
           (fun x => (x,t)) ls end.

Definition map_TimedReqMs2ress (css: list (sec_id * CSec)) (w: option
           (list ReqMs * (time * duration))) : list (res_id * time) :=
           match w with | Some z => let tm := fst (snd z) in let rs :=
           fst z in concat (map (TimedReqMs2ress css tm) rs) | _ =>
           nil end.

Definition NotifExtract (x: option (time * NotMs)) : option (job_id *
  time) := match x with | Some (t, RNot j _ _) => Some (j, t) | _ =>
  None end.

Definition map_NotifExtract (ws: list (res_id * option (time *
  NotMs))) : list (res_id * option (job_id * time)) := mapE
  NotifExtract ws.

*)
