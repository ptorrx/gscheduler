Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Require Import AuxLib.

Definition time : Type := nat.
Definition instant : Type := time.
Definition duration : Type := time.

Definition core_id := nat.
Definition res_id := nat.
Definition task_id := nat.
Definition job_id := nat.
Definition sec_id := nat.

Import ListNotations.

(*******************************************************************)

(*** BASIC MODEL COMPONENTS *)

Record Core : Type := {
  speed : time -> nat ;
  }.

Record Resource : Type := {
  local : option (list core_id) ; (* if none, global *)
  blocking_res : bool ;  (* write-access: true by default *)
  long_section : bool ;  (* preempt-resume: true by default *)
  }.

Record CSec : Type := {
  cs_locks : list res_id ;
  cs_start : duration ;
  cs_end : duration ;
  }.

Record Task : Type := XT {
  period : duration ;         (* minimum inter-arrival time *) 
  
  task_deadline : duration ; (* relative *)
  task_cost : duration ;   (* worst case execution time *)

  task_np_slices : list (duration * duration) ; (* non-preemptive segments;
                                      durations are relative to cost;  
                                  duration 1: from job start to slice start; 
                                  duration 2: slice duration *)
  task_cr_secs : list (sec_id * CSec) ;
  }.

(* 'external' definition of job (external w.r.t the scheduler);
    optional info can override the corresponding task info *)
Record XJob : Type := XJ {
  x_task : task_id ;                         
  
  x_deadline : option duration ;   
  x_cost : option duration ;    

  x_np_slices : option (list (time * time)) ;
  x_cr_secs : option (list (sec_id * CSec)) ;
}.


(***********************************************************************)
(*** ARRIVAL SEQUENCE COMPONENTS *)

(* job with id *)
Record IJob : Type := IJ {
  i_id : job_id ;
  i_xjob : XJob ;                            
  }.

(* locking events: LR- lock request: job locks resource; UN- unlocking
         notification: resource becomes unlocked (optionally, released
         by job) *)
Variant LEvent : Type := 
       | LR : forall (j: job_id) (z: sec_id), LEvent
       | UN : forall (r: res_id) (j: job_id) (zs: list sec_id), LEvent.

(* events: QI- activates the scheduler at time; JA- job arrival on
   core at time; LE- timed locking events for job *)
Variant Event : Type := QI : forall (t: instant), Event
              | JA : forall (t: instant) (c: core_id) (j: IJob), Event
              | LE : forall (le: (time * LEvent)), Event. 

(* job including arrival info (time and core) *)
Record TJob : Type := TJ {
  arrival_time : instant ;
  arrival_core : core_id ;
  xjob : XJob ;                            
  }.

(* Prosa-style arrival sequence (enhanced with locking events) *)
Definition Arrival_seq : Type := time -> list Event.

(*************************************************)
Record Core_info : Type := CFI {
   xcore : Core ;
   permitted_tasks : list task_id ;                           

   xjob_id : option job_id ;
   xtask_id : option task_id ;

(* 
   xtjob : option (job_id * task_id) ;
   xjob_id : option job_id := match xtjob with
                        | Some x => Some (fst x)
                        | _ => None end ;
   xtask_id : option task_id := match xtjob with
                        | Some x => Some (snd x)
                        | _ => None end ;
*)
   
   current_budget : option duration ;
 }.

Record Res_info : Type := RFI {
   xres : Resource ;

   xlocked : option (job_id * time) ;
   locking_job : option job_id := match xlocked with
                                  | Some x => Some (fst x)
                                  | _ => None end ;
   locking_time : option job_id := match xlocked with
                                  | Some x => Some (snd x)
                                  | _ => None end ;
 }.                             
                               
(* task extended with scheduling info *)
Record Task_info : Type := TFI {
  basic_task : Task ;

  (* core cluster associated with the task, 
      for cluster-based scheduling policies; 
      default (global scheduling), all cores *)
  cluster : list core_id ;

  (* currently not used.
   designated core can be overridden by job info *)
  task_designated_core : option core_id ;

  (* used for task-based policies *)
  task_priority : core_id -> option nat ; 

  (* full budget (for TDMA) *)
  task_budget : core_id -> option duration ;   

  (* remaining budget (for TDMA) *)
  task_rem_budget : core_id -> option duration ;
  }.

(* lock manager info *)
Record Lock_info : Type := LFI {
  li_lock_reqs : (option time * list sec_id) ; (* list (res_id * time) ; *)
                               
  li_has_locks : list (res_id * time) ;  

  li_crs_history : list (list res_id * time * time) ;
  
  li_blocked : bool := match (snd li_lock_reqs) with
            | nil => false
            | _ => true end ;
  
  li_blocking : bool := match li_has_locks with
            | nil => false
            | _ => true end ;
  }.                               

(* scheduling manager info *)
Record Sched_info : Type := SFI {
  (* core on which the job is either executing or due to execute *)
  si_designated_core : core_id ;
                                
  (* 5: used for job-based policies *)
  si_job_info_priority : option nat ; 

  (* 6: full budget (for RR) *)
  si_job_info_budget : option duration ;  
  }.                              

(* time manager info *)
Record Time_info : Type := MFI {
  (* 7: last enqueing time (for RR) *)
  ti_last_ready_enqueued : option instant ;

  (* 8: remaining budget (for RR) *)
  ti_rem_budget : option duration ;

  (* 9: received service (for LLF) *)
  ti_rec_service : duration ;      

  (* 10: currently, alias of the scheduler time *)
  ti_CurTime : instant ;
  }.
                               
(* default info provided by the task, possibly overridden by the job
*)
Record Task_dep_info : Type := TDI { 
  td_deadline : duration ;
  td_cost : duration ;

  td_np_slices : list (time * time) ;
  td_cr_secs : list (sec_id * CSec) ; 
  }.

(* Job extended with scheduling info *)
Record Job_info : Type := JFI {
  (* 1: the job as it arrived *)
  job : TJob ;

  (* 2: job arrival synchronised with scheduling cycle *) 
  sync_arrival : instant ;

  (* MUTABLE *)
  (* 3: SCHEDULING MANAGER *)
  sched_info : Sched_info ;                            

  (* 4: LOCK MANAGED *)
  locking_info : Lock_info ;
 
  (* 5: TIME MANAGER *)
  time_info : Time_info ; 
  
  (* 6:: INFO DEPENDING ON TASK ENVIRONMENT *)
  td_info : Task_dep_info ;
  
  (** DERIVED *)
  (* scheduling manager *)
  designated_core : core_id := si_designated_core sched_info ;
                                
  job_info_priority : option nat := si_job_info_priority sched_info ; 

  job_info_budget : option duration := si_job_info_budget sched_info ;  

  (* time manager *)
  last_ready_enqueued : option instant := ti_last_ready_enqueued time_info ;

  rem_budget : option duration := ti_rem_budget time_info ;

  rec_service : duration := ti_rec_service time_info ;      

  CurTime : instant := ti_CurTime time_info ;

  (* lock manager *)
  lock_reqs : (option time * list sec_id) := li_lock_reqs locking_info ;
                               
  has_locks : list (res_id * time) := li_has_locks locking_info ;  

  crs_history : list (list res_id * time * time) :=
    li_crs_history locking_info;
  
  blocked : bool := li_blocked locking_info ;
  
  blocking : bool := li_blocking locking_info ;

  (* inherited job records *)
  incoming_core : core_id := arrival_core job ;

  ji_task_id : task_id := x_task (xjob job) ;

  (* task dependent *)
  deadline : duration := td_deadline td_info ;
  cost : duration := td_cost td_info ;

  np_slices : list (time * time) := td_np_slices td_info ;
  cr_secs : list (sec_id * CSec) := td_cr_secs td_info ; 

  (* computed *)
  abs_deadline : nat := sync_arrival + deadline ;
  jitter := sync_arrival - arrival_time job ; 

  due_service : duration := cost - rec_service ;

  ended : bool := match due_service with
                  | 0 => true
                  | _ => false end ;           

  latency : duration := abs_deadline - CurTime ;
  laxity : duration := latency - due_service ;  
  }.


(*********************************************************************)

(* task scheduling policies *)
Variant TPSpec := TDMA (bdg: task_id -> core_id -> option duration)
                | FP (prt: task_id -> core_id -> option nat)
                | NoTP.

(* job scheduling policies *)
Variant JPSpec := FCFS | EDF
                   | LLF | RR (bdg: task_id -> core_id -> option duration). 

(* various wrappers and auxiliary definitions *)
Variant PSpec := TP (tp: TPSpec) | JP (jp: JPSpec).
  
Record TaskPolicy := TSP {
       task_priority_asgnm : task_id -> core_id -> option nat ;
       task_budget_asgnm : task_id -> core_id -> option nat ;
}.       

Record JobPolicy := JSP {
       job_priority_asgnm : job_id -> option nat ;
       job_budget_asgnm : job_id -> option nat ;
}.       

Definition No2Map : task_id -> core_id -> option nat := fun _ _ => None.

Definition NoMap : job_id -> option nat := fun _ => None.

Definition NoTaskPolicy : TaskPolicy := TSP No2Map No2Map.

(* core balancing policy, mapping jobs to cores, relying on TC (env
that associates each task with its cluster, derivable from TEnv) and
CC (associates each core with the number of scheduled jobs for each
task), and the current core assignment *)
Definition CorePol : Type := forall (TC: list (task_id * list core_id))
           (CC: list (core_id * list (task_id * nat)))
           (ls: list (job_id * (task_id * core_id))),
    job_id -> option core_id.

(* Architectural policy: Clustered is a generalisation of global 
   (when clusters include all cores). Partitioned requires that
   the core is designed just one for each job. *)
Variant ArchPol : Type := Clustered | Partitioned.

(* model providing the immutable information about the policies, and
   by associating identifiers with values (for cores, tasks, and
   resources). environments should be key-value association lists (we
   assume no duplicates). *)
Record Model : Type := MM {
  model_ts_policy : TPSpec ;
  model_js_policy : JPSpec ;                         
  model_core_pol : CorePol ;
  model_arch_pol : ArchPol ;
  
  model_core_env : Envr Core ;
  model_task_env : Envr Task ;
  model_resource_env : Envr Resource ;

  model_cores : list core_id := map fst model_core_env ;
  model_tasks : list task_id := map fst model_task_env ;
  model_resources : list res_id := map fst model_resource_env ;
  
  cores : core_id -> option Core := findE model_core_env ;
  tasks : task_id -> option Task := findE model_task_env ;
  resources : res_id -> option Resource := findE model_resource_env ;
  }. 

(********************************************************************)

(* job arrivals at a given time *)
Definition arv_type : Type :=
  (time * list (job_id * TJob)).

(* list of job arrivals *)
Definition arvs_type :=
  list arv_type.

(* lock events arrivals *)
Definition larvs_type :=
  list (time * list LEvent).

(* task environment *)
Definition TEnv : Type := list (task_id * Task_info).

(* job environment *)
Definition JEnv : Type := list (job_id * Job_info).

(* core environment *)
Definition CEnv : Type := list (core_id * Core_info).

(* resource environment *)
Definition REnv : Type := list (res_id * Res_info).


Record FInfo : Type := FI {
                            TInf : Task_info ;
                            JInf : Job_info ;
                         }.

(* full environment, conbining job and task info *)
Definition FEnv : Type := list (job_id * FInfo).

(* TDMA active task queue type *)
Definition taqs_type := core_id -> list task_id.

(* active job queue type *)
Definition jaqs_type := core_id -> task_id -> list job_id.

(* executing job array type *)
Definition cex_type := core_id -> option job_id.

(* Definition lrss_type := res_id -> option (job_id * list time). *)

(* locked resource array type *)
Definition lrss_type := res_id -> option (job_id * time).

(* lock request queue type *)
Definition lrqq_type := res_id -> list (job_id * time).

(* for each job id, combines job and task info *)
Definition Full_info (tenv: TEnv) (env: JEnv) (j: job_id) :
  option (job_id * FInfo) :=
  match (findE env j) with
  | None => None
  | Some x => match findE tenv (ji_task_id x) with
              | None => None
              | Some y => Some (j, (FI y x)) end end.            

 (* job id list, without duplicates *)
Definition job_id_list (env: JEnv) : list job_id :=
  nodupN (map fst env).

(* construct the full environment;
   (also removes duplicates from env, but there should be noone) *)
Definition mkFEnv (tenv: TEnv) (env: JEnv) : FEnv :=
  unoptionL (map (Full_info tenv env) (job_id_list env)).

(* back from full environment to job and taks envs *)
Definition destFEnv (fenv: FEnv) : JEnv * TEnv :=
  (map (fun x => (fst x, JInf (snd x))) fenv,
  nodupE (map (fun x => (ji_task_id (JInf (snd x)), TInf (snd x))) fenv)).

(* construct the active job queue *)
Definition ActJobQs (fenv: FEnv) : jaqs_type :=
  fun c tsk => map fst 
    (filter (fun x => andb (Nat.eqb (designated_core (JInf (snd x))) c)
                           (Nat.eqb (ji_task_id (JInf (snd x))) tsk)) fenv).

(* resources demanded by a job critical section *)
Definition csec_to_locks (ji: Job_info) (cc: sec_id) : list res_id :=
  let ls := cr_secs ji in
  match (findE ls cc) with
  | Some x => cs_locks x
  | None => nil
  end.            

(*
(* all the possible demanded resources - not useful *)
Definition map_csec_to_locksF (ji: Job_info) : list res_id := 
  concat (map (csec_to_locks ji) (map fst (cr_secs ji))).
*)

(* resources demanded by a list critical sections in a job *)
Definition map_csec_to_locks (ji: Job_info) (ls: list sec_id) :
  list res_id := 
  concat (map (csec_to_locks ji) ls).

(* construct the lock request queue *)
Definition LockReqQs (fenv: FEnv) : lrqq_type :=
  fun res => unoptionL
      (map (fun x => let ji := JInf (snd x) in 
                     let pp := lock_reqs ji in
                     let tm := fst pp in
                     let ls := map_csec_to_locks ji (snd pp) in
                 match (tm, inList ls res) with
                  | (Some t, true) => Some (fst x, t)
                  | _ => None end) fenv).              

(*
Definition LockReqQs (fenv: FEnv) : lrqq_type :=
  fun res => unoptionL
               (map (fun x => let ls := lock_reqs (JInf (snd x))
               in match findE ls res with
                  | Some t => Some (fst x, t)
                  | _ => None end) fenv).             
*) 

(* construct the TDMA active task queue *) 
Definition act_task_qs (tenv: TEnv) : taqs_type := fun c =>
     map fst (filter (fun x => inList (cluster (snd x)) c) tenv).

(* computes the TDMA priority from the active task array *)
Definition comp_TDMA_priority (g: core_id -> list task_id)
           (ata: core_id -> option task_id) 
  (k: task_id) (c: core_id) : option nat :=
  let m := ata c in
  let ls := g c in
  let nn := match m with
            | None => None
            | Some x => if (Nat.eqb x k) then (Some 0) else (Some 1)
            end
  in if (inList ls k) then nn else None.           


(* scheduler state type; updated at scheduler activation time *)
Record SchedState : Type := SST {
(* 1: task environment *)                                
  task_env : TEnv ; 

(* 2: job environment *)  
  job_env : JEnv ;
  
(* 3: core environment *)                                
  core_env : CEnv ; 

(* 4: resource environment *)  
  res_env : REnv ;
  
(* 5 3: clock *)
  SchedTime : instant ;

(* 6 4: preceeding slice duration *)
  LastSlice : duration ;

(*  
(* 5: active tasks (for TDMA) *)  
  active_tasks : core_id -> option task_id ;

(* 6: currently executing jobs *)  
  currently_executing : cex_type ;  
  
(* 7: locked resources *)  
  locked_res : lrss_type ;
*)
  
(* 7 8: task policy *)
  model : Model ;   

(* DERIVED *)  

  active_tasks : core_id -> option task_id :=
    fun c => match (findE core_env c) with
             | Some x => xtask_id x
             | _ => None end ;

  currently_executing : cex_type :=
    fun c => match (findE core_env c) with
             | Some x => xjob_id x
             | _ => None end ;

  locked_res : lrss_type :=
    fun r => match (findE res_env r) with
             | Some x => xlocked x
             | _ => None end ;
    
  task_pspec : TPSpec := model_ts_policy model ;   
  job_pspec : JPSpec := model_js_policy model ;   
  
  mcores : list core_id := nodupN (map fst (model_core_env model)) ;
  mtasks : list task_id := nodupN (map fst (model_task_env model)) ;
  mresources : list res_id := nodupN (map fst (model_resource_env model)) ;

(* full environment *)  
  full_env : FEnv := mkFEnv task_env job_env ;

(* active job queues *) 
  active_job_queues : jaqs_type := ActJobQs full_env ; 
  
(* active task queues (for TDMA) *)  
  active_task_queues : taqs_type := act_task_qs task_env ;

(* TDMA or FP task priority *)  
  tsk_priority : task_id -> core_id -> option nat :=
    match task_pspec with
    | TDMA _ => comp_TDMA_priority active_task_queues active_tasks
    | FP prt => prt
    | NoTP => No2Map end ;
    
(* lock requests *)  
  lock_req_queues : lrqq_type := LockReqQs full_env ; 

(* job id list *)
  job_ids : list job_id := nodupN (map fst job_env) ;
 
}.


(* system state *)
Record ModelFrame : Type := MF {
  (* Prosa time *)                                         
  ModelTime : instant ;

  (* for the scheduling manager *)
  job_arrivals : arvs_type ;

  (* for the lock manager *)
  res_int_arrivals : larvs_type ;

  (* scheduler state *)
  sched_state : SchedState ;
  }.

(***********************************************************************)

(*** Sequencing *)

Definition Seq (t1 t2: SchedState -> SchedState) :
  SchedState -> SchedState := fun s => t2 (t1 s).

Definition BindS {A: Type} (x: SchedState -> A)
           (t: A -> SchedState) :
  SchedState -> SchedState := fun s => t (x s).

(*** Auxiliary functions *)

Definition strict_asgnm (M: Model) (T: Type) (f: nat -> nat -> T) :
  core_id -> task_id -> option T :=
  fun c t => match (cores M c, tasks M t) with
             | (Some _, Some _) => Some (f c t)
             | _ => None
             end.         

Definition strict_global_asgnm (M: Model) (T: Type) (f: nat -> T) :
  core_id -> task_id -> option T :=
  fun c t => match (cores M c, tasks M t) with
             | (Some _, Some _) => Some (f t)
             | _ => None
             end.         

Definition strict_core_asgnm (M: Model) (T: Type) (f: nat -> T) :
  core_id -> task_id -> option T :=
  fun c t => match (cores M c, tasks M t) with
             | (Some _, Some _) => Some (f c)
             | _ => None
             end.         

Definition job_info_task_id (ji: Job_info) : task_id := 
           x_task (xjob (job ji)).

Definition tjob_task_id (ji: TJob) : task_id := 
           x_task (xjob ji).


(*****************************************************************)

Definition executing_job_infos (cs: list core_id)
           (cex: core_id -> option job_id) (env: JEnv) :
  list (core_id * Job_info) := mk_graph2 cs cex env.

Definition executing_task_ids (cs: list core_id)
           (cex: core_id -> option job_id) (env: JEnv) :
  list (core_id * task_id) :=
 mapE ji_task_id (executing_job_infos cs cex env).  

Definition executing_on_core_opt (cex: cex_type) (ji: job_id) (c: core_id) :
  option core_id := match (cex c) with
                    | Some x => if (Nat.eqb x ji) then (Some c) else None
                    | _ => None end.

Definition executing_on_core (cex: cex_type) (ji: job_id) (c: core_id) :
  bool := match (cex c) with
                    | Some x => if (Nat.eqb x ji) then true else false
                    | _ => false end.

Fixpoint is_executing (cex: cex_type) (cs: list core_id) (ji: job_id) :
  bool := match cs with
          | nil => false
          | x :: xs => if (executing_on_core cex ji x) then true
                       else is_executing cex xs ji end.

Fixpoint executing (cex: cex_type) (cs: list core_id) (ji: job_id) :
  option core_id := match cs with
                    | nil => None
                    | x :: xs => if (executing_on_core cex ji x) then (Some x)
                                 else executing cex xs ji end.

(* job j is waiting for resource res (the lock request is queuing) *)
Definition waiting (lqs: lrqq_type) (j: job_id) (res: res_id) : bool :=
  isInE (lqs res) j.

Fixpoint next_rec (ms: list nat) (k0 k1: nat) : nat :=
  match ms with
  | nil => k0 
  | x :: xs => if (Nat.eqb x k1) then (hd k0 xs) else (next_rec xs k0 k1)
  end.                                                        

(* return the element of the list that follows x, or else the first if
x is the last *)
Definition next (ls: list task_id) (x: task_id) : option task_id :=
  match ls with
  | y :: ys => Some (next_rec ls y x)
  | nil => None
  end.           

Definition select_C (ls: list (res_id * ((time * job_id) * core_id))) :
  list (res_id * job_id) :=
  map (fun x => (fst x, fst (fst (snd x)))) ls.  

Definition select_D (ls: list (res_id * ((time * job_id) * core_id))) :
  list (res_id * (time * job_id)) :=
  map (fun x => (fst x, fst (snd x))) ls.  


(**********************************************************************)

(* Boolean predicates on jobs *)

Definition executing_cond (cex: cex_type) (cs: list core_id)
           (j: job_id) : bool := is_executing cex cs j.

Definition blocked_cond (ji: Job_info) : bool :=
    blocked ji.

Definition completed_cond (ji: Job_info) : bool :=
    negb (Nat.ltb (rec_service ji) (cost ji)).
   
Fixpoint outside_intvs (t: nat) (ls: list (nat * nat)) : bool :=
  match ls with
  | nil => true
  | (x1, x2) :: xs => if (andb (Nat.leb x1 t) (Nat.leb t x2)) then false
                      else outside_intvs t xs end.                                                                                                     
Definition preemptible_cond (ji: Job_info) : bool :=
  let ls := np_slices ji in
  let t := rec_service ji in
  outside_intvs t ls.

(*******************************************************************)

Definition is_not_blocked (sst: SchedState) (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env sst) j = Some x ->
                      blocked x = false.

Definition is_blocked (sst: SchedState) (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env sst) j = Some x ->
                      blocked x = true.

Definition is_preemptible (sst: SchedState) (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env sst) j = Some x ->
                      preemptible_cond x = true.

(* partition events in job arrivals and lock events *)
Definition disc_event (l: Event) (ls: list (job_id * TJob) *
                                        list LEvent) :
  list (job_id * TJob) * list LEvent :=
  match l with
  | QI _ => ls  
  | JA t c (IJ i j) => ((i, TJ t c j) :: (fst ls), snd ls)
  | LE le => (fst ls, ((snd le) :: (snd ls))) end.                

Definition disc_events (ls: list Event) :
  list (job_id * TJob) * list LEvent :=
  fold_right disc_event (nil, nil) ls.

Definition timed_disc_events (arv: Arrival_seq) (t: time) :
  (time * list (job_id * TJob)) * (time * list LEvent) :=
  let pp := disc_events (arv t) in
  ((t, fst pp), (t, snd pp)).

Definition jobs_in (arv: Arrival_seq) (t: time) : 
  (time * list (job_id * TJob)) :=
  fst (timed_disc_events arv t).

Definition res_int_in  (arv: Arrival_seq) (t: time) : 
  (time * list LEvent) :=
  snd (timed_disc_events arv t).

Definition QI_in : Arrival_seq -> time -> Prop :=
  fun arv t => In (QI t) (arv t).

Definition no_QI_in : Arrival_seq -> time -> Prop :=
  fun arv t => not (QI_in arv t).


(********************************************************************)

Definition target_cores (A: ArchPol) (fenv: FEnv) 
           (j: job_id) : list core_id :=
  match (findE fenv j) with
  | Some fi => match A with
               | Clustered => cluster (TInf fi)
               | Partitioned => [designated_core (JInf fi)] end
  | _ => nil end.               

Definition can_run_on (M: Model) (fenv: FEnv) 
           (j: job_id) (c: core_id) : bool :=
  inList (target_cores (model_arch_pol M) fenv j) c.


(***** Scheduler INITIALISATION phase **********************************)

(* for FP, TDMA and RR: resets policy, budget and remaining budget *)
Definition init_task_info_policy
           (P: TaskPolicy)
           (tid: task_id) (tinf: Task_info) : Task_info := 
  match tinf with 
  TFI x1 x2 x3 x4 x5 x6 => TFI x1 x2 x3 (task_priority_asgnm P tid)  
                            (task_budget_asgnm P tid)
                            (task_budget_asgnm P tid) end.

Definition IMODEL_init_task_policy
           (P: TaskPolicy)
           (env: TEnv) : TEnv :=
    mapE2 (init_task_info_policy P) env. 

Definition IMODEL_init_TaskPolicy (sst : SchedState) (P: TPSpec) :
  TaskPolicy :=
  let tp := tsk_priority sst in 
  match P with
  | TDMA bdg => TSP tp bdg 
  | FP prt => TSP tp No2Map
  | _ => NoTaskPolicy                
  end.                           

(* MODEL: initialize the model with a task scheduling policy, by
  updating the task environment. Only needed for the initialisation
  of the scheduler with task policies *) 
Definition MODEL_init_task_policy :
  SchedState -> SchedState := fun sst =>
      let tp := IMODEL_init_TaskPolicy sst in
      let f := fun P => IMODEL_init_task_policy (tp P) in                           
      match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 =>
               SST (f (task_pspec sst) x1) x2 x3 x4 x5 x6 x7 end.    


(****** POST-INITIALISATION, arrival phase ****************************)

(******* Time manager *********************************************)

(* updates the scheduler clock, by the system given one, and computes
   the duration of the last slice *)
Definition TM_update_time (t: time) :
  SchedState -> SchedState :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 _ x7 =>
               SST x1 x2 x3 x4 t (t - x5) x7 end. 


(******** Job arrival manager ***************************************)

(* 1. add new arrivals to the job environment. 
   The active job queues is implcitly updated
*)

(* XT is the task constructor, TJ is the job constructor.
   Job values prevail, if defined. *)
Definition fill_in_td_info' (ti: Task_info) (ji: Job_info) : Job_info :=
  match (ti, ji) with
  | (TFI y1 y2 y3 y4 y5 y6, JFI x1 x2 x3 x4 x5 tdi) =>
    match (y1, x1) with
    | (XT w1 w2 w3 w4 w5, TJ z1 z2 (XJ v1 v2 v3 v4 v5)) => 
        let tdi' := TDI (ifdefelse v2 w2)
                        (ifdefelse v3 w3)
                        (ifdefelse v4 w4)
                        (ifdefelse v5 w5) in
        JFI x1 x2 x3 x4 x5 tdi' end end.

(* resolves the ambiguity between task and job settings (job bias). *)
Definition fill_in_td_info (tsk: Task) (j: XJob) : Task_dep_info :=
    match (tsk, j) with
    | (XT w1 w2 w3 w4 w5, XJ v1 v2 v3 v4 v5) => 
      TDI (ifdefelse v2 w2) (ifdefelse v3 w3)
          (ifdefelse v4 w4) (ifdefelse v5 w5) end.

(** Initial job environment update (add new arrivals) *)
(* Job_info initialisation for each job: arrival time is t (the
   activation time); SInfo: designated core is the arrival core, no
   priority, no budget; TInfo: enqueing time is t, remaining budget
   set to full if RR else none, 0 received service, current time is t;
   TDInfo: filled in from the task *)
Definition init_job_entry (P: JPSpec) (tenv: TEnv) (t: time) 
           (x: job_id * TJob) : option (job_id * Job_info) :=
  let tj := snd x in
  let tid := tjob_task_id tj in
  let c := arrival_core tj in
  let mt := findE tenv tid in
  let li := LFI (None, nil) nil nil in
  let fbf := match P with
            | RR bdg => bdg
            | _ => fun _ _ => None end in              
  match mt with
  | Some tsk => let tdi := fill_in_td_info (basic_task tsk) (xjob tj) in
                let fb := fbf tid c in  
         Some (fst x, JFI tj t (SFI c None fb) li (MFI (Some t) fb 0 t) tdi)
  | _ => None end.
                     
(* updates the job environment with the new arrivals;
   NOTE: needs to be checked that there are no id conflicts *)
Definition IAM_job_env_add_news (P: JPSpec) (t: time)
           (tenv: TEnv) (env: JEnv)
           (arvs: arvs_type) : JEnv :=
  let arvs1 := concat (map snd arvs) in
  let arvs2 := map (init_job_entry P tenv t) arvs1 in
  let arvs3 := unoptionL arvs2 in
  arvs3 ++ env.

(* Initial update of the job environment, by adding the freshly
   initialised new arrivals *)
Definition AM_job_env_add_news (P: JPSpec) (arvs: arvs_type) :
  SchedState -> SchedState :=
  fun sst => match sst with
       | SST x1 x2 x3 x4 x5 x6 x7 =>
         SST x1 (IAM_job_env_add_news P x5 x1 x2 arvs) x3 x4 x5 x6 x7 end. 


(******* Migration manager ******************************************)

(* not integrated yet *)

(* plain association of cores to jobs *)
Definition CoreMap (env: JEnv) :
  list (core_id * (task_id * job_id)) :=
  map (fun x =>
         (designated_core (snd x), (ji_task_id (snd x), fst x))) env.

(* gives the list of jobs of each tasks scheduled on a core *)
Definition SCoreEnv (env: JEnv) (cs: list core_id) (ts: list task_id) : 
  list (core_id * list (task_id * list job_id)) :=
  collectE2 (collectE cs (CoreMap env)) ts.

(* gives the number of jobs of each tasks scheduled on a core *)
Definition CoreCount (env: JEnv) (cs: list core_id) (ts: list task_id) :
   list (core_id * list (task_id * nat)) :=
  countE2 (SCoreEnv env cs ts).

(* maps tasks to their core clusters *)
Definition TaskCores (tenv: TEnv) : list (task_id * list core_id) :=
  mapE cluster tenv.

(* current assignment of cores to job *)
Definition CoreAssgn (env: JEnv) : list (job_id * (task_id * core_id)) :=
  mapE (fun x => (ji_task_id x, designated_core x)) env.

(* specialization of the core balancing policy *)
Definition CoreReAssgn (P: CorePol) (tenv: TEnv) (env: JEnv)
           (cs: list core_id) (ts: list task_id) :
  job_id -> option core_id :=
  P (TaskCores tenv) (CoreCount env cs ts) (CoreAssgn env).

(* migrate jobs according to partial policy f (currently not used) *)
Definition AbsCoreMigrate (env: JEnv)
           (f: job_id -> option core_id) : JEnv :=
  let g := (fun x => match (f x, findE env x) with
                    | (Some y, Some (JFI x1 x2 (SFI _ w1 w2) x4 x5 x6)) =>
                         Some (JFI x1 x2 (SFI y w1 w2) x4 x5 x6)
                    | _ => None end) in       
  opt_mapE g env.

(* concrete application of the balancing policiy P *)
Definition CoreMigrate (P: CorePol) (tenv: TEnv) (env: JEnv)
           (cs: list core_id) (ts: list task_id) : JEnv :=
  AbsCoreMigrate env (CoreReAssgn P tenv env cs ts).


(******** TDMA budget manager ***************************************)
(*
  updares the TDMA task budgets. 
  This involves three sequential actions.
  1. update remaining task budgets
  2. switch active tasks, if needed (for zeroed budgets)
  3. reset zeroed budgets
*)

(* update of the task remaining budget; only the budgets for the cores 
   in cs are decreased *)
Definition update_task_rem_budget (f: core_id -> option duration)
           (d: duration)
           (cs: list core_id) (c: core_id) : option duration :=
  update_partial_function f (inList cs c) d c. 
  
Definition TI_update_task_rem_budget 
           (d: duration) (ti: Task_info)
           (cs: list core_id) :
  Task_info := match ti with
               | TFI x1 x2 x3 x4 x5 x6 =>
                 TFI x1 x2 x3 x4 x5 
                     (update_task_rem_budget x5 d cs) end.

(* f, for each task, gives the cores it is executing on *)
Definition IAM_update_task_rem_budget (cs: list core_id)
           (lastSl: duration) (env: JEnv)
           (cex: core_id -> option job_id) (tenv: TEnv) : TEnv :=
  let f := v_filter_ks (executing_task_ids cs cex env) in
  mapE2 (fun tid tinf =>   
             TI_update_task_rem_budget lastSl tinf (f tid)) tenv. 


(* 1: TDMA-related: updates remaining task budgets, by subtracting the
  last slice duration.
  NOTE: the update needs to be done only for the currently executing 
  tasks; cs comes from Model 
*)
Definition AM_update_task_rem_budget (cs: list core_id) :
  SchedState -> SchedState :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 =>
               SST (IAM_update_task_rem_budget cs x6 x2
                               (currently_executing sst) x1)
                   x2 x3 x4 x5 x6 x7 end. 


(** Switch active task *)

Definition switch_act_task_fun (tenv: TEnv)
           (qs: taqs_type)
           (nts: core_id -> option task_id) :
  core_id -> option task_id := fun c =>
   match (nts c) with
   | Some x => let ls := qs c in next ls x
   | None => None end.                                   

Definition switch_act_task (tenv: TEnv)
           (qs: taqs_type)
           (nts: core_id -> option task_id) (c: core_id) (k: Core_info) :
  Core_info 
  := match k with CFI h1 h2 h3 h4 h5 =>
       match h4 with            
       | Some ti =>   
         match (findE tenv ti) with
         | Some x => let z := switch_act_task_fun tenv qs nts c in
                 match task_rem_budget x c with
                 | Some y => if eqb y 0 then (CFI h1 h2 h3 z h5) else k
                 | _ => k end
         | _ => k end
       | _ => k end end.              

(** 2: TDMA-related: 
  updates the scheduled task, switching when the current one has 0 
  remaining budget *)
Definition AM_switch_act_tasks : SchedState -> SchedState :=
  fun sst =>match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 =>
               SST x1 x2 
                   (map (fun x => (fst x,
                                   switch_act_task x1 (active_task_queues sst)
                           (currently_executing sst) (fst x) (snd x))) x3) 
                   x4 x5 x6 x7 end. 

(*
(** 2: TDMA-related: 
  updates the scheduled task, switching when the current one has 0 
  remaining budget *)
Definition AM_switch_act_tasks : SchedState -> SchedState :=
  fun sst =>match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               SST x1 x2 x3 x4
                   (IAM_switch_act_tasks x1 (active_task_queues sst) x5)
                   x6 x7 x8 end. 
*)

(** Initial reset of the task remaining budget *)

Definition reset_task_rem_budget (f1 f2: core_id -> option duration) :
  core_id -> option duration := fun c => match f2 c with
                                         | Some 0 => f1 c
                                         | _ => f2 c end.               

Definition IAM_reset_task_rem_budget (ti: Task_info) : Task_info :=
  match ti with TFI x1 x2 x3 x4 x5 x6 =>
                TFI x1 x2 x3 x4 x5 (reset_task_rem_budget x4 x5) end.  

(* 3: TDMA-related: after rotating the task queue, resets the remaining
   budget of the preempted tasks from 0 to full *)
Definition AM_reset_task_budget : SchedState -> SchedState :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 =>
               SST (mapE IAM_reset_task_rem_budget x1)
                   x2 x3 x4 x5 x6 x7 end. 


(************ Main arrival phase functions **************************)

Definition AM_main_seq (P: JPSpec) (arvs: arvs_type) (t: time) :
  SchedState -> SchedState :=
  Seq (TM_update_time t) (AM_job_env_add_news P arvs). 


Definition AM_TDMA_main_seq (cs: list core_id) :
  SchedState -> SchedState :=
  Seq (AM_update_task_rem_budget cs)
      (Seq (AM_switch_act_tasks)
           AM_reset_task_budget).


(*********** Queueing phase (computation of budgets and priorities) *****)

(******* update job remaining budget ************************************)

(* the remaining budget is decreased by the last slice duration *)
Definition update_job_rem_budget 
           (d: duration) (js: list job_id) 
           (j: job_id) (ji: Job_info) :
  Job_info := match ji with
               | JFI x1 x2 x3 x4 (MFI w1 w2 w3 w4) x6 =>
                 JFI x1 x2 x3 x4 (MFI w1  
                     (match w2 with
                                | Some y => match (inList js j) with
                                            | true => Some (y - d)
                                            | _ => Some y end
                                | _ => None end) w3 w4) x6 end.

(* the update is made only in the executing jobs *)
Definition IQM_update_rem_budget (cs: list core_id)
           (lastSl: duration) (env: JEnv)
           (cex: core_id -> option job_id) : JEnv :=
  let ls := map fst (mk_graph cs cex) in
  mapE2 (update_job_rem_budget lastSl ls) env. 

(* updates the job remaining budget in the currently executing jobs)*)
Definition QM_update_rem_budget (cs: list core_id) :
  SchedState -> SchedState :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 =>
               SST x1 (IQM_update_rem_budget cs x6 x2
                                (currently_executing sst))
                    x3 x4 x5 x6 x7 end. 


(***** Task prioriry update (for TDMA) ***********************************)

(* needed for TDMA: update task priority according to the pr parameter *)
Definition update_task_info_prior
           (pr: task_id -> core_id -> option nat)
           (tid: task_id) (tinf: Task_info) : Task_info := 
  match tinf with 
  TFI x1 x2 x3 x4 x5 x6 => TFI x1 x2 x3 (pr tid) x5 x6 end.

Definition IQM_task_env_update_prior
           (pr: task_id -> core_id -> option nat)
           (env: TEnv) : TEnv :=
  mapE2 (update_task_info_prior pr) env.                   

(* updates TDMA priorities in the task env *) 
Definition QM_update_task_priorities (P: TPSpec) :
  SchedState -> SchedState := fun sst =>
      let f := IQM_task_env_update_prior (tsk_priority sst) in  
      match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 =>
               SST (f x1) x2 x3 x4 x5 x6 x7 end.    


(***** Job priority update *********************************************)

(* defines a generic job policy based on Job_info information *)
Definition generic_job_policy (env: JEnv) (ff: Job_info -> option nat) :
  job_id -> option nat :=
     fun j: job_id => match findE env j with
                      | Some ji => ff ji
                      | None => None
                      end.                            

(* specializes the job policy to each sort *)
Definition Job_policy (JP: JPSpec) (env: JEnv) : job_id -> option nat :=
  match JP with
  | FCFS => generic_job_policy env (fun x => Some (sync_arrival x))
  | EDF => generic_job_policy env (fun x => Some (abs_deadline x))
  | LLF => generic_job_policy env (fun x => Some (laxity x))
  | RR _ => generic_job_policy env last_ready_enqueued
  end.                             

Definition IQM_update_job_priority (JP: JPSpec) (env: JEnv)
            (k: job_id) (ki: Job_info) : Job_info :=
  match ki with
  | JFI x1 x2 (SFI w1 w2 w3) x4 x5 x6 =>
     JFI x1 x2 (SFI w1 (Job_policy JP env k) w3) x4 x5 x6 
  end.

Definition IQM_update_job_priorities (JP: JPSpec) (env: JEnv) : JEnv :=
  mapE2 (IQM_update_job_priority JP env) env. 

(* updates job priorities in the job env *)
Definition QM_update_job_priorities (JP: JPSpec) :
  SchedState -> SchedState :=
  fun sst => match sst with
       | SST x1 x2 x3 x4 x5 x6 x7 =>
         SST x1 (IQM_update_job_priorities JP x2) x3 x4 x5 x6 x7 end. 


(***** Priority comparison ***********************************************)

Definition AbsP4Rel {A} (f1: option (A -> option nat))
           (f2: A -> option nat) (f3 f4: A -> nat)
           (x y: A) : comparison :=
  comparePP f1 x y (compareP f2 x y (compareF f3 x y (compareB f4 x y))). 

(* comparison function on full job infos.
   total lexicographic order defined on 
        1. optional task priority, 
        2. job priority, 
        3. arrival order, 
        4. job id order *)
Definition DPriorRel (TP: TPSpec)  
           (j1 j2: (job_id * FInfo)) : comparison :=
  AbsP4Rel (match TP with
            | NoTP => None  
            | _ => Some (fun x => task_priority (TInf (snd x))
                                   (designated_core (JInf (snd x)))) end) 
           (fun x => job_info_priority (JInf (snd x)))
           (fun x => arrival_time (job (JInf (snd x))))
           (fun x => fst x) j1 j2.

(* j1 has higher priority than j2 (higher priority = lower value) *)
Definition DHEqPrior (TP: TPSpec)    
           (j1 j2: (job_id * FInfo))  : bool :=
  match (DPriorRel TP j1 j2) with
  | Gt => false
  | _ => true               
  end.          

(* select job with highest proprity from list js *)
Fixpoint max_prior (TP: TPSpec)    
         (tenv: TEnv) (env: JEnv) (js: list job_id) :
  option (job_id * FInfo) := match js with
              | nil => None  
              | x :: xs => let q := Full_info tenv env x in
                           match (max_prior TP tenv env xs,
                                  q) with
                           | (None, Some y) => Some y 
                           | (Some p, None) => Some p
                           | (None, None) => None                         
                           | (Some p, Some z) =>
                             match (DHEqPrior TP p z) with
                             | true => Some p
                             | false => Some z end
                           end
             end.                


(**** Delete completed jobs ****************************************)

(* needs to be applied *after* received service update. 
   1. remove the completed jobs from the environment
   2. preempt them from the executing jobs 
*)


Definition IQM_delete_completed_jobs (env: JEnv) : JEnv :=
  filter (fun x => completed_cond (snd x)) env.  

Definition preempt_completed_jobs (env: JEnv)
           (cex: cex_type) : cex_type :=
  fun c => match (cex c) with
           | Some y => match (findE env y) with
                       | Some _ => Some y
                       | None => None end
           | None => None end.              

Definition update_core_info (cex: cex_type) (c: core_id) (k: Core_info) :
  Core_info := match k with
               | CFI h1 h2 h3 h4 h5 =>
                 CFI h1 h2 (cex c) h4 h5 end.

Definition update_core_env (cenv: CEnv) (cex: cex_type) : CEnv :=
  map (fun x => (fst x, update_core_info cex (fst x) (snd x))) cenv. 


(* 1: delete from env *)
Definition QM_delete_completed_jobs :
  SchedState -> SchedState :=
  fun sst => match sst with
       | SST x1 x2 x3 x4 x5 x6 x7 =>
         SST x1 (IQM_delete_completed_jobs x2) x3 x4 x5 x6 x7 end. 

(* 2: preempt *)
Definition QM_preempt_completed_jobs :
  SchedState -> SchedState :=
  fun sst => match sst with
       | SST x1 x2 x3 x4 x5 x6 x7 =>
         SST x1 x2 (update_core_env x3
                (preempt_completed_jobs x2 (currently_executing sst))) 
             x4 x5 x6 x7 end. 


(**** Auxiliary job partitioning functions  *************************)

(* partition the full environment btwn executing and not *)
Definition Part_exec 
           (fenv: FEnv)
           (cex: cex_type) (cs: list core_id) :
  FEnv * FEnv :=
  partition (fun x => is_executing cex cs (fst x)) fenv.

Definition Part_blocked 
           (fenv: FEnv) :
  FEnv * FEnv :=
  partition (fun x => blocked (JInf (snd x))) fenv.

Definition Part_preempt
           (fenv: FEnv) :
  FEnv * FEnv :=
  partition (fun x => preemptible_cond (JInf (snd x))) fenv.

(* blocked executing jobs that should be preempted *)
Definition must_preempt
           (fenv: FEnv)
           (cex: cex_type) (cs: list core_id) :
  FEnv :=  
  let fv := fst (Part_exec fenv cex cs) in
  fst (Part_blocked fv).

(* unblocked, executing jobs that may be preempted *)
Definition may_continue
           (fenv: FEnv)
           (cex: cex_type) (cs: list core_id) :
  FEnv :=  
  let fv := fst (Part_exec fenv cex cs) in
  fst (Part_preempt fv).

(* unblocked, executing jobs that cannot be preempted *)
Definition must_continue
           (fenv: FEnv)
           (cex: cex_type) (cs: list core_id) :
  FEnv :=  
  let fv := fst (Part_exec fenv cex cs) in
  snd (Part_preempt fv).

(* ready jobs (unblocked, on the ready queue) *)
Definition ready_to_exec
           (fenv: FEnv)
           (cex: cex_type) (cs: list core_id) :
  FEnv :=  
  let fv := snd (Part_exec fenv cex cs) in
  snd (Part_blocked fv).

Definition preemptible_jobs
           (fenv: FEnv)
           (cex: cex_type) (cs: list core_id) :
  FEnv :=  
  let ls1 := must_preempt fenv cex cs in
  let ls2 := may_continue fenv cex cs in
  ls1 ++ ls2.

Definition reschedulable_jobs
           (fenv: FEnv)
           (cex: cex_type) (cs: list core_id) :
  FEnv :=  
  let ls1 := ready_to_exec fenv cex cs in
  let ls2 := may_continue fenv cex cs in
  ls1 ++ ls2.


(**** Sorting jobs ***************************************************)

(* sorted full environment *)
Definition SortedFEnv (TP: TPSpec) (tenv: TEnv) (env: JEnv) : 
  FEnv :=
  qsort (DHEqPrior TP) (mkFEnv tenv env).

(* true of the cores that run jobs in xs 
   (in fact, xs will be used for those that must continue) *)
Definition job_continue_exec 
           (xs: FEnv)
           (cex: cex_type) (c: core_id) : bool :=
  match (cex c) with
  | Some j => match (findE xs j) with
              | Some _ => true
              | _ => false end
  | _ => false end.

(* used with appropriate xs, 
  for the list of the cores that cannot be preempted *)
Definition continue_cores (cs: list core_id)
           (xs: FEnv)
           (cex: cex_type) : list core_id :=
  filter (job_continue_exec xs cex) cs.

(* used with appropriate xs, 
   for the list of the cores that can switch *)
Definition switch_cores (cs: list core_id)
           (xs: FEnv)
           (cex: cex_type) : list core_id :=
  filter (fun x => negb (job_continue_exec xs cex x)) cs.


(******** Global scheduling *****************************************)

(* Global partitioning, each job can run on any core.  takes the
   sorted full environment and the currently executing, returns the
   updated executing and the list of the preempted jobs.  
NOTE: possible problem with zip, when the second list is too short *)
Definition globalScheduling (cs: list core_id)
           (fenv: FEnv)
           (cex: cex_type) : cex_type * (list job_id) := 
  let xs := must_continue fenv cex cs in
  let ys := map fst (may_continue fenv cex cs) in
  let ws := reschedulable_jobs fenv cex cs in
  let ss := map snd (zip (switch_cores cs xs cex)
     (map (fun x => fst x) ws)) in
  let pp := partition (fun x => inList ys x) ss in
  let pp1 := fst pp in
  let pp2 := snd pp in
  let ccex := PMapToEnv cex cs in
  let xx1 := filter (fun x => inList pp1 (snd x)) ccex in
  let xx2 := filter (fun x => inList pp2 (snd x)) ccex in
  let yy := zip (map fst xx2) (snd pp) in
  (fun c => findE (xx1 ++ yy) c, pp1).


(* applies global scheduling to the sorted environment *)
Definition ISM_global_ScheduleAndPreempt (TP: TPSpec) (cs: list core_id)
           (tenv: TEnv) (env: JEnv)
           (cex: cex_type) : cex_type * list job_id :=
  let fenv := SortedFEnv TP tenv env in
   globalScheduling cs fenv cex.


(****** time manager info update (for RR) *****************************)

(* updates enqueing time and remaining budget (for RR) *)                   
Definition update_et_and_rb (JP: JPSpec) (rb fb: option nat)
           (et0 et: option time) :
  option nat * option time :=
  match (JP, rb) with
  | (RR _, Some x) => if (Nat.eqb x 0) then (fb, et) else (rb, et0)
  | _ => (rb, et0) end.                                                      
                                                                 

Definition update_enq_time_and_rem_budg (JP: JPSpec) (t: time)
           (ji: Job_info) : Job_info :=
  match ji with
  | JFI x1 x2 (SFI w1 w2 fb) x4 (MFI et rb z1 z2) x6 =>
    let p := update_et_and_rb JP rb fb et (Some t) in
    let n_rb := fst p in
    let n_et := snd p in 
    JFI x1 x2 (SFI w1 w2 fb) x4 (MFI n_et n_rb z1 z2) x6 end.

Definition update_enq_time_and_rem_budg_A (JP: JPSpec) (t: time)
           (env: JEnv) (j: job_id) : option Job_info :=
  match (findE env j) with
  | Some x => Some (update_enq_time_and_rem_budg JP t x)
  | _ => None end.                                  

Definition ISM_update_info_preempted (JP: JPSpec) (t: time)
           (env: JEnv) (ls: list job_id) : JEnv :=
  map_updateEO env ls (update_enq_time_and_rem_budg_A JP t env). 


(****** Global scheduling top level *******************************)

(* applies global scheduling and updates RR-related time info *)
Definition ISM_global_schedule (TP: TPSpec) (JP: JPSpec)
           (cs: list core_id) (t: time)
           (tenv: TEnv) (env: JEnv)
           (cex: cex_type) : (cex_type * JEnv) :=
  let pp :=  ISM_global_ScheduleAndPreempt TP cs tenv env cex in
  let env1 := ISM_update_info_preempted JP t env (snd pp) in
  (fst pp, env1).

Definition SM_global_schedule (TP: TPSpec) (JP: JPSpec) (cs: list core_id) :
  SchedState -> SchedState :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 =>
               let pp := ISM_global_schedule TP JP cs x6 x1 x2
                                             (currently_executing sst) in
               SST x1 (snd pp) (update_core_env x3 (fst pp)) x4 x5 x6 x7 end. 


(********* Lock manager phase *********************************************)

(*
1. ok add lock requests
2. ok update service
3. ok unblock resources (cancel blockings)
4. ok select lock request
5. ok delete selected requests from queue
6. ok update block info (add blockings)
*)

(****** Update service ********************************************)

(* flatten lock requests to a list *)
Definition flatten_lock_reqs (lqs: lrqq_type) (rs: list res_id) :
  list (job_id * time) :=
  LMap_flatten lqs rs. 

(* computes the service received during the last slice; if the job has
   queued a request, we assume it has not been receiving service since
   then *)
Definition compute_rec_service (lqs: lrqq_type) 
           (rs: list res_id)
           (cur_t sl_dur: time) (j: job_id) : time :=
  match (findE (flatten_lock_reqs lqs rs) j) with
  | Some x => sl_dur - (cur_t - x)  
  | _ => sl_dur end.

(* updates the received service of an executing job *)
Definition update_rec_service (env: JEnv) (lqs: lrqq_type) (cex: cex_type)
           (rs: list res_id) (cs: list core_id)
           (sl_dur: time) (j: job_id) (ki: Job_info) : Job_info :=
  match (is_executing cex cs j) with
  | true => match ki with
            | JFI x1 x2 x3 x4 (MFI w1 w2 rcs ct) x6 =>
              let nrcs := rcs + (compute_rec_service lqs rs ct sl_dur j) in
                 JFI x1 x2 x3 x4 (MFI w1 w2 nrcs ct) x6 end
  | false => ki                    
  end.

Definition IQM_update_service (env: JEnv) (lqs: lrqq_type) (cex: cex_type)
           (cs: list core_id) (rs: list res_id)
           (sl_dur: time) : JEnv :=
  map (fun x => (fst x, update_rec_service
                          env lqs cex cs rs sl_dur (fst x) (snd x))) env.

(* 2. update received service *)
Definition QM_update_service (cs: list core_id) (rs: list res_id) 
                    : SchedState -> SchedState :=
  fun sst => match sst with
             | SST x1 env0 x3 x4 x5 x6 x7 =>
               let env := (IQM_update_service env0 (lock_req_queues sst)
                               (currently_executing sst) cs rs x6) in 
               SST x1 env x3 x4 x5 x6 x7 end. 

(*** partition lock envents *******************************************)

Definition lr_type : Type := job_id * sec_id.
Definition un_type : Type := res_id * (job_id * (list sec_id)).
Definition lrs_type : Type := list lr_type.
Definition uns_type : Type := list un_type.

(* partition lock events in lock requests and release notifications *)
Definition disc_levent (l: LEvent) (ls: lrs_type * uns_type) :
  lrs_type * uns_type :=
  match l with
  | LR j z => ((j, z) :: (fst ls), snd ls)
  | UN r j zs => (fst ls, ((r, (j, zs)) :: (snd ls))) end.                

Definition part_levent (ls : list LEvent) : lrs_type * uns_type :=
  fold_right disc_levent (nil, nil) ls.

Definition LRs (ls: larvs_type) : list (time * lrs_type) :=
  map (fun x => (fst x, fst (part_levent (snd x)))) ls.

Definition UNs (ls: larvs_type) : list (time * uns_type) :=
  map (fun x => (fst x, snd (part_levent (snd x)))) ls.

(* full information about lrs per job (apply to LRs) *)
Definition filter_lrs_by_job (j: job_id) (tls: list (time * lrs_type)) :
  list (time * lrs_type) := 
  let f := (fun lrs => filter (fun x => Nat.eqb (fst x) j) lrs) in
  map (fun y => (fst y, f (snd y))) tls.

(* reduced info; we can assume that all the lock requests from a job
come at the same time (apply to LRs) *)
Definition red_lrs_by_job (tls: list (time * lrs_type)) (j: job_id) :
  (job_id * (option time * list sec_id)) :=
  let tls' := filter_lrs_by_job j tls in 
  match tls' with
  | nil => (j, (None, nil))
  | w :: ws =>
    let t := fst w in
    let ls := concat (map (fun x => map snd (snd x)) tls') in
    (j, (Some t, ls)) end.

(* associates jobs to the critical sections it wants to access, 
  corresponding to a list of lock requests (apply to LRs) *)
Definition red_lrs_by_jobs (tls: list (time * lrs_type))
           (js: list job_id) : list (job_id * (option time * list sec_id)) :=
  map (red_lrs_by_job tls) js.

(* full info about nus per resource (apply to UNs) *)
Definition filter_uns_by_res (r: res_id) (tus: list (time * uns_type)) :
  list (time * uns_type) := 
  let f := (fun uns => filter (fun x => Nat.eqb (fst x) r) uns) in
  map (fun y => (fst y, f (snd y))) tus.

(* we can assume there is at most a release notification for each
resource *)
Fixpoint red_uns_by_res_R (tus: list (time * uns_type)) (r: res_id) :
  (res_id * option (time * (job_id * list sec_id))) :=
  match tus with
  | nil => (r, None)
  | w :: ws => match (snd w) with
               | nil => red_uns_by_res_R ws r
               | z :: zs => (r, Some (fst w, snd z)) end end.           

(* reduced info (apply to UNs) *)
Definition red_uns_by_ress (tus: list (time * uns_type)) (r: res_id) :
  (res_id * option (time * (job_id * list sec_id))) :=
  red_uns_by_res_R (filter_uns_by_res r tus) r.   


(*** adding lock requests *********************************************)

Definition all_new_lock_reqs (env: JEnv) (larvs: larvs_type) :
  list (job_id * (option time * list sec_id)) :=
  let js := job_id_list env in
  red_lrs_by_jobs (LRs larvs) js.

Definition new_lock_reqs (larvs: larvs_type) (j: job_id) :
  (option time * list sec_id) :=
  snd (red_lrs_by_job (LRs larvs) j).

Definition add_lock_reqs (larvs: larvs_type) 
           (j: job_id) (ji: Job_info) : Job_info :=
  match ji with 
  | JFI x1 x2 x3 (LFI _ w2 w3) x5 x6 =>
    let nlrs := new_lock_reqs larvs j in
    let rs := map_csec_to_locks ji (snd nlrs) in
         JFI x1 x2 x3 (LFI (fst nlrs, rs) w2 w3) x5 x6 end. 

Definition ILM_add_lock_reqs (env: JEnv) (larvs: larvs_type) :
  JEnv :=
  map (fun x => (fst x, add_lock_reqs larvs (fst x) (snd x))) env.


(* 1. adding new lock requests to the lock request queue *)
Definition LM_add_lock_reqs (larvs: larvs_type):
  SchedState -> SchedState :=
  fun sst => match sst with
         | SST x1 x2 x3 x4 x5 x6 x7 =>
           SST x1 (ILM_add_lock_reqs x2 larvs) x3 x4 x5 x6 x7 end. 


(******* Delete resource lockings ***************************************)


(* map res_ids to optional release notifications *)
Definition map_rel_notif (larvs: larvs_type) (res: res_id) :
  (res_id * option (job_id * time)) :=
  let ms := UNs larvs in
  let w := snd (red_uns_by_ress ms res) in
  match w with
  | Some (a, (b, c)) => (res, Some (b, a))
  | _ => (res, None) end.                           

(* NOTE: double check *)
Definition map_rel_notifs (larvs: larvs_type) (rs: list res_id) :
  list (res_id * option (job_id * time)) :=
  map (map_rel_notif larvs) rs.

(* delete a reling (resource locking) *) 
Definition delete_reling 
           (w: res_id * option (job_id * time))
           (rqs: lrss_type) :
  lrss_type :=
  fun res => match (Nat.eqb res (fst w)) with
             | true => None
             | false => rqs res end.            

Definition ILM_delete_relings (rs: list res_id)
           (larvs: larvs_type) (rqs: lrss_type) :
  lrss_type := let ws := map_rel_notifs larvs rs in
              fold_right delete_reling rqs ws.

Definition update_res_info (rqs: lrss_type) (r: res_id) (k: Res_info) :
  Res_info := match k with
               | RFI h1 h2 =>
                 RFI h1 (rqs r) end.

Definition update_res_env (renv: REnv) (rqs: lrss_type) : REnv :=
  map (fun x => (fst x, update_res_info rqs (fst x) (snd x))) renv. 


(* 3. delete resource lockings *)
Definition LM_delete_relings (rs: list res_id) (larvs: larvs_type) 
  : SchedState -> SchedState :=
  fun sst => match sst with
         | SST x1 x2 x3 x4 x5 x6 x7 =>
           let rqs := ILM_delete_relings rs larvs (locked_res sst) in     
           SST x1 x2 x3 (update_res_env x4 rqs) x5 x6 x7 end. 

(*
(***** select lock requests *****************************************)

(* given a list of requests (ls), select the first one from an
   executing job *)
Fixpoint selec_lock_req (cs: list core_id)
           (cex: cex_type) (ls: list (time * job_id)) :
  option ((time * job_id) * core_id) := match ls with
                   | nil => None  
                   | x :: xs => match (executing cex cs (snd x)) with
                                      | Some c => Some (x, c)
                                      | _ => selec_lock_req cs cex xs end end.

(* selects the lock request for res, checking that the resource is not
   locked *)
Definition selec_lock_reqs (cs: list core_id)
         (lqs: lqs_type) (rqs: rqs_type) (cex: cex_type) (res: res_id) :
  option ((time * job_id) * core_id) :=
  match (rqs res) with
  | Some _ => None
  | None => selec_lock_req cs cex (lqs res) end. 

Definition ILM_selec_lock_reqs (cs: list core_id)
           (lqs: lqs_type) (rqs: rqs_type) (cex: cex_type) (rs: list res_id) :
  list (res_id * ((time * job_id) * core_id)) :=
  PMapToEnv (selec_lock_reqs cs lqs rqs cex) rs. 

(* 4. select lock requests with highest FIFO priority *)
Definition LM_selec_lock_reqs (cs: list core_id) (rs: list res_id) :
  SchedState -> list (res_id * ((time * job_id) * core_id)) :=
  fun sst => match sst with
       | SST x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
           ILM_selec_lock_reqs cs x8 x9 x7 rs end.


(***** delete lock request *********************************************)

(* delates all the requests by job j from the list. we can assume
   there is at most a request by j for each resource *)
Definition delete_lr_entry (ls: list (time * job_id)) (j: job_id) :
  list (time * job_id) := v_delete_entry ls j.

(* deletes the lock request for res by j in the lock req queue *)
Definition delete_lock_req (res: res_id) (j: job_id) (lqs: lqs_type) :
  lqs_type := fun res' => match (Nat.eqb res res') with
                          | false => lqs res
                          | true => match (lqs res) with
                                    | ls => delete_lr_entry ls j end end.  

(* ls is given by LMI_selec_lock_reqs_C *)
Definition ILM_delete_lock_reqs (lqs: lqs_type)
           (ls: list (res_id * job_id))
           : lqs_type :=
  fold_right (uncurry2 delete_lock_req) lqs ls.   

(* 5. delete selected requests from the waiting queue *)
Definition LM_delete_lock_reqs
           (cs: list core_id) (rs: list res_id)
           (ls: list (res_id * ((time * job_id) * core_id)))
  : SchedState -> SchedState :=
  fun sst => match sst with
         | SST x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
           SST x1 x2 x3 x4 x5 x6 x7
               (ILM_delete_lock_reqs x8 (select_C ls)) x9 end. 


(******** Add resource lockings *************************************)

Definition add_reling (w: res_id * (time * job_id)) 
           (rqs: rqs_type) : rqs_type :=
  fun res => match (Nat.eqb res (fst w)) with
             | true => Some (snd w)
             | false => rqs res end.            

(* ls is given by LMI_selec_lock_reqs_D *)
Definition ILM_add_relings (rqs: rqs_type) 
           (ls: list (res_id * (time * job_id))) : rqs_type :=
  fold_right add_reling rqs ls.

(* 6. add reling (resource locking) *)
Definition LM_add_relings
           (cs: list core_id) (rs: list res_id)
           (ls: list (res_id * ((time * job_id) * core_id)))
  : SchedState -> SchedState :=
  fun sst => match sst with
         | SST x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
           SST x1 x2 x3 x4 x5 x6 x7 x8 
               (ILM_add_relings x9 (select_D ls)) end. 


(***** Lock manager main *****************************************)

Definition LM_main (cs: list core_id) (rs: list res_id) :
  SchedState -> SchedState := fun sst =>
    let xs := LM_selec_lock_reqs cs rs sst in
    (Seq (LM_delete_lock_reqs cs rs xs)
         (LM_add_relings cs rs xs)) sst.

*)

