Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Definition time : Type := nat.
Definition instant : Type := time.
Definition duration : Type := time.

Definition core_id := nat.
Definition res_id := nat.
Definition task_id := nat.
Definition job_id := nat.
Definition sec_id := nat.

(*******************************************************************)

Lemma lift_eq_Some {A: Type} (x y: A) : x = y -> Some x = Some y.
  intro H. rewrite H. reflexivity.
Defined.
  
Definition lift_eq {A: Type}
     : (forall x y : A, {x = y} + {x <> y}) -> 
       forall m m' : A, {Some m = Some m'} + {Some m <> Some m'}.
  intros. specialize (X m m'). destruct X.
  left. eapply lift_eq_Some; auto.
  right. injection. auto.
Defined.  

Lemma option_eq_dec {A: Type}
     : (forall x y : A, {x = y} + {x <> y}) ->
       forall m m' : option A, {m = m'} + {m <> m'}.
  intros.
  destruct m.
  destruct m'.
  eapply lift_eq; eauto.
  right; discriminate.
  destruct m'.
  right; discriminate.
  left; auto.
Defined.  

(***********************************************************************)
(** Environment type *)
Import ListNotations.

Definition GEnvr (K V: Type) : Type := list (K * V).

Definition Envr (V: Type) : Type := list (nat * V).

Definition emptyE {V: Type}: Envr V := nil.

Definition updateE {V: Type} (g: Envr V) (z: nat) (t: V) :
    Envr V := map (fun x => if (Nat.eqb (fst x) z) then (fst x, t) else x) g.

Definition updateEO {V: Type} (g: Envr V) (z: nat) (t: option V) :
  Envr V := map (fun x => match (Nat.eqb (fst x) z, t) with
                          | (true, Some v) => (fst x, v)
                          | _ => x end) g.                      

Definition singleE {V: Type} (z: nat) (t: V) : 
   Envr V := cons (z, t) emptyE. 

Fixpoint findE {V: Type} (m: Envr V) (k: nat) : option V :=
  match m with
     | nil => None
     | cons (k', x) ls => match (Nat.eqb k k') with
                            | true => Some x
                            | false => findE ls k
                            end               
    end.

Fixpoint findE' {V: Type} (m: Envr V) (k: nat) : option V :=
  match m with
     | nil => None
     | cons (k', x) ls => match (Nat.eq_dec k k') with
                            | left _ => Some x
                            | right _ => findE' ls k
                            end               
    end.

Fixpoint isInE {V: Type} (m: Envr V) (k: nat) : bool :=
  match m with
     | nil => false
     | cons (k', x) ls => match (Nat.eqb k k') with
                            | true => true
                            | false => isInE ls k
                            end               
    end.

Definition nodupN := nodup Nat.eq_dec. 

Definition map_updateE {V: Type} (g: Envr V) (zs: list nat) (f: nat -> V) :
  Envr V := fold_right (fun z env => updateE env z (f z)) g zs.    

Definition map_updateEO {V: Type} (g: Envr V) (zs: list nat)
           (f: nat -> option V) :
  Envr V := fold_right (fun z env => updateEO env z (f z)) g zs.    

Inductive disjoint {V: Type} (m1 m2: Envr V) : Prop :=
   disjoint1 : (forall x: nat, or (findE m1 x = None) (findE m2 x = None)) -> 
                   disjoint m1 m2.

Inductive includeEnv {V: Type} (m1 m2: Envr V) : Prop :=
  includeEnv1 : (forall x: nat, or (findE m1 x = None)
                                 (findE m1 x = findE m2 x)) -> 
                   includeEnv m1 m2.

(* Check list_eq_dec *)
Definition env_OK {V: Type} (m: Envr V) : bool :=
  let ls := map fst m in
  let ms := nodupN ls in
  match (list_eq_dec Nat.eq_dec ls ms) with
  | left _ => true
  | right _ => false
  end.             

Definition env_OK_prop {V: Type} (m: Envr V) : Prop :=
  let ls := map fst m in
  NoDup ls.

Definition mapE {A V1 V2: Type} (f: V1 -> V2) (m: GEnvr A V1) : GEnvr A V2 :=
  let f1 := fun x : A * V1 => (fst x, f (snd x)) in   
  map f1 m. 

Definition mapE2 {V1 V2: Type} (f: nat -> V1 -> V2) (m: Envr V1) : Envr V2 :=
  let f1 := fun x : nat * V1 => (fst x, f (fst x) (snd x)) in   
  map f1 m. 

Definition unoptionE {K V} (ls: GEnvr K (option V)) : GEnvr K V :=
  fold_right 
  (fun x k => match x with | (i, Some y) => (i, y) :: k | _ => k end) nil ls. 

Definition unoptionL {V: Type} (ls: list (option V)) : list V :=
  @fold_right (list V) (option V)
  (fun x k => match x with | Some y => y :: k | _ => k end) nil ls. 

Definition nodupE {A} (env: Envr A) : Envr A :=
  let ls := nodupN (map fst env) in
  unoptionE (map (fun x => (x, findE env x)) ls).

Definition opt_bind_env {V1 V2: Type} (env: Envr V1)
           (f: V1 -> option V2) : job_id -> (option V2) :=
  fun (j: nat) => match (findE env j) with
                   | Some ji => f ji
                   | None => None
                   end. 

Definition compare_option (m1 m2: option nat) :
  option comparison := match (m1, m2) with
                | (Some x1, Some x2) => Some (compare x1 x2)
                | _ => None
                end.         

Definition Map_permute {A B} (ls: list (A * B)) : list (B * A) :=
  map (fun x => (snd x, fst x)) ls.

Definition Map_flip {A B C} (f: A -> B -> C) : B -> A -> C :=
  fun y x => f x y.

Definition LMap_flatten {A B} (f: A -> list B) (ls: list A) : list B :=
  fold_right (fun x y => (f x) ++ y) nil ls.

Definition LMap2_flatten {A1 A2 B} (f: A1 -> A2 -> list B)
           (ls1: list A1) (ls2: list A2) : list B :=
  concat (map (fun f => LMap_flatten f ls2)
              (fold_right (fun x y => [f x] ++ y) nil ls1)).

Definition opt_map {A} (f: A -> option A) (ls: list A) : list A :=
  map (fun x => match (f x) with
                       | Some y => y
                       | _ => x end) ls.

Definition opt_mapE {A B} (f: A -> option B) (env: GEnvr A B) : GEnvr A B :=
  map (fun x => match (f (fst x)) with
                       | Some y => (fst x, y)
                       | _ => x end) env.

Definition PMapToEnv {A B} (f: A -> option B) (ls: list A) : GEnvr A B :=
  unoptionE (map (fun x => (x, f x)) ls). 

Definition LMapToLEnv {A B} (f: A -> list B) (ls: list A) :
  GEnvr A (list B) :=
  fold_right (fun x y => (x, f x) :: y) nil ls.

Definition LEnvToEnv {A B} (env: GEnvr A (list B)) : GEnvr A B :=
  concat (map (fun x => map (fun y => ((fst x), y)) (snd x)) env).

Definition LMapToEnv {A B} (f: A -> list B) (ls: list A) : GEnvr A B :=
  LEnvToEnv (LMapToLEnv f ls).

Definition Map2ToEnv2 {A1 A2 B} (f: A1 -> A2 -> B)
           (ls1: list A1) (ls2: list A2) : GEnvr A1 (GEnvr A2 B) :=
  map (fun x => (x, map (fun y => (y, f x y)) ls2)) ls1.

Definition findLMap {A B} (f: A -> Envr B) (x: A) (y: nat) : option B :=
  findE (f x) y.

Definition findE4PMap {A B} (f: A -> option nat) (env: Envr B) (x: A) :
  option B := match (f x) with
              | Some y => findE env y  
              | _ => None end.


Fixpoint zip {A B} (ls1: list A) (ls2: list B) : list (A * B) :=
  match (ls1, ls2) with
  | (x :: xs, y :: ys) => (x, y) :: zip xs ys
  | _ => nil
  end.         

(* quick sort *)
Fixpoint qsort {A} (f: A -> A -> bool) (ls: list A) : list A :=
  match ls with
  | nil => nil
  | x :: xs => let ys := qsort f xs in 
               let xs1 := filter (fun y => Bool.eqb (f x y) true) ys in
               let xs2 := filter (fun y => Bool.eqb (f x y) false) ys in
               xs1 ++ (x :: xs2) end.

Definition compareP {A} (f: A -> option nat) (x y: A)
           (k: comparison) : comparison :=
  match (f x, f y) with
  | (Some v, Some w) => compare v w
  | (Some v, None) => Lt
  | (None, Some w) => Gt
  | (None, None) => k
  end.                    
  
Definition comparePP {A} (ff: option (A -> option nat)) (x y: A)
           (k: comparison) : comparison :=
  match ff with
  | None => k
  | Some f => compareP f x y k
  end.                   

Definition compareB {A} (f: A -> nat) (x y: A) : comparison :=
  compare (f x) (f y).                    

Definition compareF {A} (f: A -> nat) (x y: A)
           (k: comparison) : comparison :=
  let v := compareB f x y in
  match v with
  | Eq => k
  | _ => v
  end.         

(*********************************************************************)

Variant Res (T: Type) := OK (t: T) | Error (s: option nat). 

Definition retR {T: Type} : T -> Res T := fun x => OK T x.

Definition bindR {T1 T2: Type} : Res T1 -> (T1 -> Res T2) -> Res T2 :=
  fun x f => match x with
             | OK _ y => f y
             | Error _ z => Error T2 z
             end.                     

Definition liftR {T1 T2 T3: Type} (f: T1 -> T2 -> T3)
           (a: Res T1) (b: Res T2) : Res T3 :=
  match (a, b) with
  | (OK _ x, OK _ y) => OK T3 (f x y)
  | _ => Error T3 None
  end.             

Fixpoint mapR {A B : Type} (f: A -> Res B) (ls: list A) : Res (list B) := 
  match ls with
  | nil => OK (list B) nil
  | x :: xs => liftR cons (f x) (mapR f xs)
  end.                   

(************************************************************************)

Definition in_dom {T1 T2} (x: T1) (f: T1 -> option T2) : bool :=
  match (f x) with
  | Some _ => true
  | None => false
  end.            

Definition InD {T} (x: nat) (f: nat -> option T) : Prop :=
  @in_dom nat T x f = true.
Fixpoint inList (ls: list nat) (n: nat) : bool :=
  match ls with
  | nil => false
  | x :: xs => match (Nat.eq_dec x n) with
               | left _ => true
               | _ => inList xs n end end.

(* turns partial function into a list of pairs (association list) *)
Fixpoint mk_graph {A B} (cs: list A) (cex: A -> option B) :
  list (A * B) :=
  match cs with
  | nil => nil
  | x :: xs => let ws := mk_graph xs cex in
               match (cex x) with
               | Some y => (x, y) :: ws
               | _ => ws end end.                   

(* turns partial function into an association list, while threading it
   through an environment *)
Fixpoint mk_graph2 {A B} (cs: list A) (cex: A -> option nat) (env: Envr B) :
  list (A * B) :=
  match cs with
  | nil => nil
  | x :: xs => let ws := mk_graph2 xs cex env in
               let v := cex x in 
               match v with
               | Some y => match (findE env y) with
                           | Some z => (x, z) :: ws
                           | _ => ws end                   
               | _ => ws end end.                   

(* given an association lists, returns the list of the values
   that have a given key *)
Definition k_filter_vs {A} (ws: list (nat * A)) (k: nat) : list A  :=
  map snd (filter (fun x => Nat.eqb (fst x) k) ws).

(* given an association lists, returns the list of the keys
   that have a given value *)
Definition v_filter_ks {A} (ws: list (A * nat)) (j: nat) : list A :=
  map fst (filter (fun x => Nat.eqb j (snd x)) ws).

(* delates all the entries with value j from the list *) 
Definition v_delete_entry {A} (ls: list (A * nat)) (j: job_id) :
  list (A * nat) :=
  filter (fun x => negb (Nat.eqb j (snd x))) ls.

Definition curry2 {A B C} (f: A * B -> C) : A -> B -> C :=
  fun x y => f (x, y).

Definition uncurry2 {A B C} (f: A -> B -> C) : A * B -> C :=
  fun x => f (fst x) (snd x).


(*******************************************************************)

Definition update_partial_function {A B: Type}
           (f: B -> option A) (b: bool) (d: A) (c: B) : option A :=
  match f c with
  | Some y => match b with
              | true => Some d
              | _ => Some y end
  | _ => None end.  

Definition add_1queue_entry {A}
           (qs: nat -> list A) (c1: nat) (j1: A) :
              nat -> list A := fun c =>
             match qs c with
             | js => match (Nat.eq_dec c c1) with
                         | left _ => j1 :: js
                         | _ => js
                         end 
             end.               

Definition add_2queue_entry {A}
           (qs: nat -> nat -> list A) (c1 k1: nat) (j1: A) :
              nat -> nat -> list A := fun c k =>
             match qs c k with
             | js => match (Nat.eq_dec c c1, Nat.eq_dec k k1) with
                         | (left _, left _) => j1 :: js
                         | _ => js
                         end 
             end.               

Definition ifdefelse {A} (p: option A) (y: A) : A :=
  match p with
    | Some x => x
    | None => y end.

(**********************************************************************)

Definition collectE {A} (cs: list nat) (ls: list (nat * A)) :
  list (nat * list A) :=
  map (fun x => (x, map snd (filter (fun y => Nat.eqb x (fst y)) ls))) cs.

Definition collectE2 {A B} (ls: list (A * list (nat * B)))
           (ts: list nat) : list (A * list (nat * list B)) :=
  mapE (collectE ts) ls.
(* map (fun x => (fst x, collectE ts (snd x))) ls. *)

Definition countE2 {A B} (ls: list (A * list (nat * list B))) :
             list (A * list (nat * nat)) :=
  mapE (mapE (fun zs => length zs)) ls.
(*
  map (fun x => (fst x, mapE (fun zs => length zs) (snd x))) ls.
  map (fun x => (fst x, map (fun y => (fst y, length (snd y))) (snd x))) ls.
*)

(******************************************************************************)
(******************************************************************************)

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

(* model providing the immutable information about the policies, and
   by associating identifiers with values (for cores, tasks, and
   resources). environments should be key-value association lists (we
   assume no duplicates). *)
Record Model : Type := MM {
  model_ts_policy : TPSpec ;
  model_js_policy : JPSpec ;                         
  model_core_pol : CorePol ;
  
  model_core_env : Envr Core ;
  model_task_env : Envr Task ;
  model_resource_env : Envr Resource ;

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


(******** Traces ***************************************************)

Definition SchedStateUpdate 
  (P: TPSpec) (JP: JPSpec) (cs: list core_id) (rs: list res_id) (t: time) 
  (arvs: arvs_type) (larvs: larvs_type) :
  SchedState -> SchedState := 
Seq 
  (Seq (Seq (AM_main_seq JP arvs t)
            (AM_TDMA_main_seq cs))
     (Seq (QM_update_task_priorities P) 
          (QM_update_rem_budget cs)))
(Seq (Seq (Seq (LM_add_lock_reqs larvs)
               (QM_update_service cs rs))
          (LM_delete_relings rs larvs))
(*          (Seq (LM_delete_relings rs larvs)
               (LM_main cs rs))) *)     
     (Seq (QM_update_job_priorities JP)
          (SM_global_schedule P JP cs))). 

Definition ModelFrameUpdate
           (M: Model) (F: ModelFrame) : ModelFrame :=
  match M with
  | MM tp jp cp ce te re =>
    let cs := map fst ce in
    let rs := map fst re in
    match F with
    | MF x1 x2 x3 x4 => let t := x1 + 1 in 
      MF t nil nil
          (SchedStateUpdate tp jp cs rs t x2 x3 x4) end end.

Variables jobs_in : 
  time -> list Event -> (time * list (job_id * TJob)).
Variables res_int_in : 
  time -> list Event -> (time * list LEvent).
Variable QI_in no_QI_in : list Event -> Prop.


Inductive BuildSlice (arv: Arrival_seq) : forall
    (n: duration) (mf1 mf2: ModelFrame), Prop :=
| StartState : forall scs t ls ls1 ls2 mf,
    t = SchedTime scs ->
    ls = arv t -> 
    QI_in ls ->
    ls1 = jobs_in t ls ->
    ls2 = res_int_in t ls -> 
    mf = MF t [ls1] [ls2] scs ->  
    BuildSlice arv 0 mf mf
| InnerState : forall n t ls ls1 ls2 mf mf1 mf2,
    t = ModelTime mf1 -> 
    ls = arv t -> 
    no_QI_in ls ->
    ls1 = jobs_in t ls ->
    ls2 = res_int_in t ls ->
    mf2 = MF (t + 1)
               (job_arrivals mf1 ++ [ls1])
               (res_int_arrivals mf1 ++ [ls2])
               (sched_state mf1) ->  
    BuildSlice arv n mf mf1 ->
    BuildSlice arv (n + 1) mf mf2.

Variant CompleteSlice 
        (M: Model) (arv: Arrival_seq) :   
  forall (s0 s2: ModelFrame), Prop :=
  Build : forall n (mf1 mf2 mf3: ModelFrame) ls1 ls2,
    BuildSlice arv n mf1 mf2 ->
    mf3 = ModelFrameUpdate M mf2 ->
    ls1 = job_arrivals mf2 ->
    ls2 = res_int_arrivals mf2 ->
    CompleteSlice M arv mf1 mf3.


Record Slice (M: Model) (arv: Arrival_seq) : Type := SL {
  slice_start : ModelFrame ;
  slice_end : ModelFrame ;
  slice_job_trace : arvs_type := job_arrivals slice_start ;
  slice_lock_trace : larvs_type := res_int_arrivals slice_end ;
  slice_sched_state : SchedState := sched_state slice_start ;
  slice : CompleteSlice M arv slice_start slice_end ;
}.

Inductive SliceSeq (M: Model) (arv: Arrival_seq) :  
  list (Slice M arv) -> Prop :=
| SliceSeqNil : forall sl, SliceSeq M arv [sl]
| SliceSeqCons : forall sl1 sl2 sls0 sls1 sls2 s,
    SliceSeq M arv sls1 ->
    sls1 = sls0 ++ [sl1] ->
    sls2 = sls1 ++ [sl2] ->
    s = slice_end M arv sl1 ->
    s = slice_start M arv sl2 ->
    SliceSeq M arv sls2.


(************************************************************************)
(*************************************************************************)
(**********************************************************************)

Definition SchedPolicy 
           (TP: TPSpec) (JP: JPSpec) :=
  (TaskPolicy * JobPolicy)%type.

(* defines the higher priority relation *)
Definition PriorRel (* (TP: TPSpec) (JP: JPSpec) *)
           (tenv: TEnv) (env: JEnv) (j1 j2: job_id) : option comparison :=
  let mj1 := findE env j1 in
  let mj2 := findE env j2 in
  match (mj1, mj2) with
  | (Some jb1, Some jb2) => let c1 := current_job_core jb1 in
                       let c2 := current_job_core jb2 in
                       let mjp1 := job_priority_info jb1 in
                       let mjp2 := job_priority_info jb2 in                     
                       let mtp1 := task_priority (task_info jb1) c1 in
                       let mtp2 := task_priority (task_info jb2) c2 in
                       let cj := compare_option mjp1 mjp2 in
                       match (mtp1, mtp2) with
                       | (Some tp1, Some tp2) =>   
                            let w := compare tp1 tp2 in
                            match w with
                            | Eq => cj
                            | _ => Some w
                            end
                       | _ => cj
                       end            
  | _ => None
  end.         

Definition HEqPrior  
           (tenv: TEnv) (env: JEnv) (j1 j2: job_id) : bool :=
  match (PriorRel tenv env j1 j2) with
  | Some Eq => true
  | Some Lt => true
  | Some Gt => false
  | None => false               
  end.          
  
Fixpoint max_prior' (tenv: TEnv) (env: JEnv) (js: list job_id) :
  option (job_id * Job_info) := match js with
              | nil => None  
              | x :: xs => match (max_prior' tenv env xs, findE env x) with
                           | (None, Some y) => Some (x, y) 
                           | (Some p, None) => Some p
                           | (None, None) => None                         
                           | (Some p, Some z) =>
                             match (HEqPrior tenv env (fst p) x) with
                             | true => Some p
                             | false => Some (x, z) end
                           end
             end.                


(************************************************************************)
(*************************************************************************)


Definition FCFS_job_policy (env: JEnv) :
  JobPolicy :=
  let f := generic_job_policy env last_ready_enqueued in
  JSP f NoMap.                            

Definition EDF_job_policy (env: JEnv) :
  JobPolicy := 
  let f := generic_job_policy env (fun x => Some (abs_deadline x)) in
  JSP f NoMap.                            

Definition LLF_job_policy (env: JEnv) :
  JobPolicy :=
  let f := generic_job_policy env (fun x => Some (laxity x)) in
  JSP f NoMap.                            

Definition RR_job_policy (env: JEnv) :
  JobPolicy :=
  let f := generic_job_policy env last_ready_enqueued in
  let g := generic_job_policy env rem_budget in
  JSP f g.                            

(*******)

Definition TDMA_budget (tenv: TEnv) 
  (k: task_id) : core_id -> option duration :=
  let mti := findE tenv k in
  match mti with
  | None => fun c => None
  | Some ti => task_rem_budget ti end.            

Definition FP_priority (tenv: TEnv) 
  (k: task_id) : core_id -> option nat :=
  let mti := findE tenv k in
  match mti with
  | None => fun c => None
  | Some ti => task_priority ti end.            


Definition TDMA_policy (sst : SchedState) :
  TaskPolicy :=
  let f := comp_TDMA_priority (active_task_queues sst) in
  let g := TDMA_budget (task_env sst) in 
  TSP f g.

Definition FP_policy (sst : SchedState) :
  TaskPolicy :=
  let f := FP_priority (task_env sst) in
  TSP f No2Map.



(*
  list LEvent ->
                                   list (res_id * option job_id) :=
  fun ls => concat (map filter_rel_notif ls).
*)
(*
Definition filter_rel_notifs_by_res_A (res: res_id) :
  list (res_id * option job_id) -> list (res_id * option job_id) :=
  fun ls => filter (fun x => Nat.eqb (fst x) res) ls.

Definition filter_rel_notifs_by_res_B (res: res_id) :
  list (res_id * option job_id) -> nat :=
  fun ls => let xs := filter_rel_notifs_by_res_A res ls in
            length xs.
*)
(*
1. ok add lock requests
2. ok update service
3. ok unblock resources (cancel blockings)
4. ok select lock request
5. ok delete selected requests from queue
6. ok update block info (add blockings)
*)


(*
Definition add_rel_notifs 
  (larvs: larvs_type) (res: res_id): list (list (res_id * option job_id)) :=
  fun res => map (filter_rel_notifs_by_res_A res) larvs.  



Definition filter_lock_reqs_by_res_B (res: res_id) 
  (tl: time * list LEvent): list (time * job_id) :=
  let tl1 := filter_lock_reqs_by_res_A res (filter_out_lock_reqs (snd tl)) in
  map (fun x => (fst tl, x)) tl1. 

Definition add_lock_reqs
  (larvs: larvs_type) : lqs_type :=
  fun res => concat (map (filter_lock_reqs_by_res_B res) larvs).  
*)
(*
Definition LMI__delete_lock_reqs 
           (larvs: larvs_type) (lqs: lqs_type) : lqs_type.
Admitted.


Definition LMI__update_locks 
            (larvs: larvs_type) (rqs: rqs_type) : rqs_type.
Admitted.
*)

(*
    Some (JFI (mutable_info kj)
              (current_job_core kj)
              (job_priority_asgnm M env JP w k)
              (task_priority_info kj)
              (job_budget_asgnm M env JP w k)
              (job_info_budget kj)
              (CurTime kj))
  | None => None
  end.            

Definition QM_update_job_info_job_priority (M: Model) (env: JEnv)
           (JP: JPolicy) (w: JobPolicy M env JP) (k: job_id) :
  option Job_info :=
  let ki := findE env k in
  match ki with
  | Some kj =>
    Some (JFI (mutable_info kj)
              (current_job_core kj)
              (job_priority_asgnm M env JP w k)
              (task_priority_info kj)
              (job_budget_asgnm M env JP w k)
              (job_info_budget kj)
              (CurTime kj))
  | None => None
  end.            
*)
(*
Definition SM_update_job_info_task_priority (M: Model)
           (tenv: TEnv) (env: JEnv) (j: job_id) :
  option Job_info := match (findE env j) with
  | Some ji =>
    let k := job_info_task_id ji in
    let c := current_job_core ji in
    match (findE tenv k) with
    | Some ki =>   
      let p := task_priority ki c in
      let b := task_budget ki c in
      Some (JFI (mutable_info ji)
                (current_job_core ji)
                (job_priority_info ji)
                p
                (job_info_budget ji)
                b
                (CurTime ji))
    | None => None end
  | None => None end.
*)


(* Definition SM_update_task_priorities (t: time) (tenv: TEnv) *) 
(*
Definition SM_update_priorities 
           (env: JEnv) (aqs: jaqs_type) (cex: cex_type)
           (arv: arvs_type) (lckb: lckb_type) (blck: blck_type) :
  JEnv.
Admitted.

Definition SM_update_queues (M: Model)
           (env: JEnv) (aqs: jaqs_type) (cex: cex_type) :
  (jaqs_type * cex_type).
Admitted.
*)

(*
Definition ordered_arrivals (arv: arvs_type)
           (c: core_id) (t: task_id) :
              list ((time * job_id) * Job_static_info).
Admitted.
*)
(*
Definition LM_update_lock_reqs (M: Model) (blck: blck_type)
           (lckb: lckb_type) (arv: larvs_type) : blck_type.
Admitted.
                                    
Definition LM_update_locks (M: Model) (blck: blck_type)
           (lckb: lckb_type) (arv: larvs_type) : lckb_type.
Admitted.
*)  
(***********************************************************************)


(*
Definition SchedStateUpdate (M: Model) (s: ModelFrame M) : SchedState :=
  let t := ModelTime M s + 1 in
  let arvs := job_arrivals M s in
  let lsR := res_int_arrivals M s in
  let scs := sched_state M s in
  let env0 := job_env scs in 
  let blck0 := locking_reqs scs in
  let lckb0 := locked_res scs in
  let taqs0 := active_task_queues scs in
  let aqs0 := active_job_queues scs in
  let cex0 := currently_executing scs in
  (**)
  let env1 := AM_update_env t env0 arvs in
  let (env2, aqs1) := AM_update_active_queues t env0 arvs aqs0 in
  (**)
  let blck1 := LM_update_lock_reqs M blck0 lckb0 lsR in
  let lckb1 := LM_update_locks M blck1 lckb0 lsR in
  (**)
  let env3 := SM_update_priorities env2 aqs1 cex0 arvs lckb1 blck1 in
  let (aqs2, cex1) := SM_update_queues M env3 aqs1 cex0 in 
  
  SST env3 t 0 0 taqs0 aqs2 cex1 blck1 lckb1. 
(*  MF M t nil nil (SST M env1 t sh1 aqs1 cex1 lckb1 blck1). *)
*)

(*
Variable SchedCycle : forall M: Model,
    ModelFrame M -> ModelFrame M -> Prop.

Variant STag := Start | Inner | Final.
*)

(*                                    
  | FinalState : forall scs s0 s1 s2 t ls ls1 ls2 g,
      t = ModelTime M (s1 scs) ->
      t > SchedTime scs ->
      arv t = ls -> 
      QI_in ls ->
      ls1 = jobs_in M t ls ->
      ls2 = res_int_in M t ls -> 
      g = Start \/ g = Inner ->
      BuildSlice M arv g scs s0 s1 ->
      s2 = (fun scs' => MF M (t + 1) (ls1 :: job_arrivals M (s1 scs'))
                (ls2 :: res_int_arrivals M (s1 scs'))
                scs') ->  
(*      s3 = SchedStateUpdate M s2 -> *)
      BuildSlice M arv Final scs s0 s2.


Inductive BuildSlice (M: Model) (arv: Arrival_seq) : forall
    (g: STag) (scs: SchedState)
    (s1 s2: SchedState -> ModelFrame M), Prop :=
  | StartState : forall scs s1 s2 t ls ls1 ls2,
      t = ModelTime M (s1 scs) ->
      t = SchedTime scs ->
      ls1 = jobs_in M t ls ->
      ls2 = res_int_in M t ls -> 
      s2 = MF M (t + 1) [ls1] [ls2] scs ->  
      BuildSlice M arv Start scs s1 s1
  | InnerState : forall scs s0 s1 s2 t ls ls1 ls2 g,
      t = ModelTime M (s1 scs) ->
      t > SchedTime scs ->
      arv t = ls -> 
      no_QI_in ls ->
      ls1 = jobs_in M t ls ->
      ls2 = res_int_in M t ls ->
      g = Start \/ g = Inner ->
      BuildSlice M arv g scs s0 s1 ->
      s2 = (fun scs' => MF M (t + 1) (ls1 :: job_arrivals M (s1 scs'))
                (ls2 :: res_int_arrivals M (s1 scs'))
                scs') ->  
      BuildSlice M arv Inner scs s0 s2
  | FinalState : forall scs s0 s1 s2 t ls ls1 ls2 g,
      t = ModelTime M (s1 scs) ->
      t > SchedTime scs ->
      arv t = ls -> 
      QI_in ls ->
      ls1 = jobs_in M t ls ->
      ls2 = res_int_in M t ls -> 
      g = Start \/ g = Inner ->
      BuildSlice M arv g scs s0 s1 ->
      s2 = (fun scs' => MF M (t + 1) (ls1 :: job_arrivals M (s1 scs'))
                (ls2 :: res_int_arrivals M (s1 scs'))
                scs') ->  
(*      s3 = SchedStateUpdate M s2 -> *)
      BuildSlice M arv Final scs s0 s2.

Variant CompleteSlice (M: Model) (arv: Arrival_seq) :   
  forall (s0 s2: ModelFrame M), Prop :=
  Build : forall scs0 scs1 s0 s1 (s2: ModelFrame M) t,
    BuildSlice M arv Final scs0 s0 s1 ->
    t = ModelTime M (s1 scs0) + 1 ->
    scs1 = SchedStateUpdate M (s1 scs0) ->
    let s2 := MF M t nil nil scs1 in
    CompleteSlice M arv (s0 scs0) s2.
*)

Record Slice (M: Model) (arv: Arrival_seq) : Type := SL {
  slice_start : ModelFrame M ;
  slice_end : ModelFrame M ;
  slice : CompleteSlice M arv slice_start slice_end ;
}.

Inductive RevSliceSeq (M: Model) (arv: Arrival_seq) :  
  list (Slice M arv) -> Prop :=
| RevSliceSeqNil : RevSliceSeq M arv nil
| RevSliceSeqCons : forall sl1 sl2 sls s,
    RevSliceSeq M arv (sl1 :: sls) ->
    s = slice_end M arv sl1 ->
    s = slice_start M arv sl2 ->
    RevSliceSeq M arv (sl2 :: sl1 :: sls).

Inductive SliceSeq (M: Model) (arv: Arrival_seq) :  
  list (Slice M arv) -> Prop :=
| SliceSeqNil : SliceSeq M arv nil
| SliceSeqCons : forall sl1 sl2 sls0 sls1 sls2 s,
    SliceSeq M arv sls1 ->
    sls1 = sls0 ++ [sl1] ->
    sls2 = sls1 ++ [sl2] ->
    s = slice_end M arv sl1 ->
    s = slice_start M arv sl2 ->
    SliceSeq M arv sls2.


CoInductive CoSliceTrace (M: Model) (arv: Arrival_seq) :
   forall (s0 s1: ModelFrame M), Prop :=  
  CoSliceTraceCons : forall s0 s1 s2,
    CoSliceTrace M arv s0 s1 ->
    CompleteSlice M arv s1 s2 ->
    CoSliceTrace M arv s0 s2.

Variable InitModelFrame : forall M: Model, ModelFrame M.

Inductive SliceTrace (M: Model) (arv: Arrival_seq) :
  forall (s0 s1: ModelFrame M), Prop :=
| SliceTraceNil : SliceTrace M arv (InitModelFrame M) (InitModelFrame M)   
| SliceTraceCons : forall s0 s1 s2,
    CoSliceTrace M arv s0 s1 ->
    CompleteSlice M arv s1 s2 ->
    SliceTrace M arv s0 s2.

Definition ProcessorExecState (t: time) : Type :=
  core_id -> option job_id.

Definition ServiceState (t: time) : Type :=
  job_id -> nat.

(* brings together ProcessorExecState and serviceState *)
Definition ProcessorState (t: time) : Type :=
  core_id -> option (job_id * nat).

Definition DetSched (s: SchedState) : larvs_type ->
              forall t: time, t >= SchedTime s -> ProcessorExecState t.
Admitted.

Definition DetSchedule (M: Model) (f: ModelFrame M) :
  forall t: time, t >= SchedTime (sched_state M f) ->
                  ProcessorExecState t := 
  let ls := res_int_arrivals M f in 
  let scs := sched_state M f in
  DetSched scs ls.    

(*
Definition DeriveService (M: Model) (res_arv: Arrival_seq) :
  forall t: time, ServiceState t. 
Admitted.

Definition DeriveProcessorState (M: Model) (res_arv: Arrival_seq) :
*)  

(*
t+1: unblocked t -> block t' -> blocked t, blocked (t + 1)
t+1: blocked t -> unblock t' < block t'' -> blocked t, blocked (t + 1)
t+1: blocked t -> unblock t' -> blocked t, unblocked (t + 1)
t+1: unblocked t -> block t' <= unblock t'' -> blocked t, unblocked (t + 1)
*)

(*
Definition first_assign_priority (M: Model)
           (j: Job_static_info M) (t: time) : Job_info M.
Admitted.

Definition active_enqueued_update_priority (M: Model)
           (j: Job_info M) (t: time) : Job_info M.
Admitted.

Definition running_enqueued_update_priority (M: Model)
           (j: Job_info M) (t: time) : Job_info M.
Admitted.

Definition reassign_priority (M: Model)
           (j: Job_info M) (t: time) : Job_info M.
Admitted.

*)  

(****************************************************************************)
(****************************************************************************)

Definition job_info_task_id (M: Model) (j: Job_info M) : task_id :=
  job_task (jobS (job M (static_info M (mutable_info M j)))).

Definition job_info_core_id (M: Model) (j: Job_info M) : core_id :=
  job_core M (mutable_info M j).

(* maps each core c and task t to a list of jobs which have 
   task t and core c (f1 f2 are used to access an environment) *)
Definition h_queues (f1: job_id -> option core_id)
                     (f2: job_id -> option task_id) : Type := 
  forall (n: core_id) (k: task_id), 
             sig (@Forall job_id (fun x => f1 x = Some n /\ f2 x = Some k)).

(* maps each core c and task t to a job which has task t and core c *)
Definition h_shape (f1: job_id -> option core_id)
                    (f2: job_id -> option task_id) : Type := 
  forall (n: core_id) (k: task_id), 
             option (sig (fun x => f1 x = Some n /\ f2 x = Some k)).

(**************************************************************************)
(*
Record SchedState (M: Model) : Type := SST {

  job_env : job_id -> option (Job_info M) ;
  
  Job_id_task_id : 
      job_id -> option task_id := fun j => match (job_env j) with
            | None => None
            | Some ji => Some (job_info_task_id M ji) end ;

  Job_id_core_id : 
      job_id -> option core_id := fun j => match (job_env j) with
            | None => None
            | Some ji => Some (job_info_core_id M ji) end ;

  (* Timer *)
  SchedTime : instant ;

  (* Arrival manager *)
  shape : h_shape Job_id_task_id Job_id_core_id ; 

(*  arrivals : list (list (job_id * Job_static_info M)) ; *)

  (* Scheduling manager *) 
  active_queues : h_queues Job_id_task_id Job_id_core_id ; 
  
  currently_executing : core_id -> option job_id ;  

  (* Lock manager *)
  locked_by : res_id -> option Locking ;

  blocking : res_id -> list job_id ; 

  }.
*)
  
Definition last_act_time (M: Model) (arv: Arrival_seq) : time -> time. 
Admitted.

(****************************************************************************)
(****************************************************************************)
(****************************************************************************)
(****************************************************************************)
(****************************************************************************)
(****************************************************************************)



(*
Inductive BuildSlice (M: Model) (arv: Arrival_seq) : forall
    (g: STag) (s1 s2: ModelFrame M), Prop :=
  | StartState : forall scs s1 s2 t ls ls1 ls2,
      t = ModelTime M s1 ->
      t = SchedTime M (sched_state M s1) + 1 ->
      ls1 = jobs_in M t ls ->
      ls2 = res_int_in M t ls -> 
      s2 = MF M (t + 1) [ls1] [ls2] scs ->  
      BuildSlice M arv Start s1 s1
  | InnerState : forall s0 s1 s2 t ls ls1 ls2 g,
      t = ModelTime M s1 ->
      t > SchedTime M (sched_state M s1) ->
      arv t = ls -> 
      no_QI_in ls ->
      ls1 = jobs_in M t ls ->
      ls2 = res_int_in M t ls ->
      g = Start \/ g = Inner ->
      BuildSlice M arv g s0 s1 ->
      s2 = MF M (t + 1) (ls1 :: job_arrivals M s1)
                (ls2 :: res_int_arrivals M s1)
                (sched_state M s1) ->  
      BuildSlice M arv Inner s0 s2
  | FinalState : forall s0 s1 s2 t ls ls1 ls2 g,
      t = ModelTime M s1 ->
      t > SchedTime M (sched_state M s1) ->
      arv t = ls -> 
      QI_in ls ->
      ls1 = jobs_in M t ls ->
      ls2 = res_int_in M t ls -> 
      g = Start \/ g = Inner ->
      BuildSlice M arv g s0 s1 ->
      s2 = MF M (t + 1) (ls1 :: job_arrivals M s1)
                (ls2 :: res_int_arrivals M s1)
                (sched_state M s1) ->  
(*      s3 = SchedStateUpdate M s2 -> *)
      BuildSlice M arv Final s0 s2.

Variant CompleteSlice (M: Model) (arv: Arrival_seq) :   
  forall (s0 s2: ModelFrame M), Prop :=
  Build : forall (s0 s1 s2: ModelFrame M),
    BuildSlice M arv Final s0 s1 ->
    s2 = SchedStateUpdate M s1 ->
    CompleteSlice M arv s0 s2.

Record Slice (M: Model) (arv: Arrival_seq) : Type := SL {
  slice_start : ModelFrame M ;
  slice_end : ModelFrame M ;
  slice : CompleteSlice M arv slice_start slice_end ;
}.
*)
(*
Variant SysStep (M: Model) (arv: Arrival_seq) : forall
    (g: STag) (s1 s2: ModelFrame M), Prop :=
  | StartStep : forall s1 s2 t ls ls1 ls2,
      t = ModelTime M s1 ->
      t = SchedTime M (sched_state M s1) ->
      ls1 = jobs_in M t ls ->
      ls2 = res_int_in M t ls -> 
      s2 = MF M (t + 1) [ls1] [ls2] (sched_state M s1) ->  
      SysStep M arv Start s1 s2
  | InnerStep : forall s1 s2 t ls ls1 ls2,
      t = ModelTime M s1 ->
      t > SchedTime M (sched_state M s1) ->
      arv t = ls -> 
      no_QI_in ls ->
      ls1 = jobs_in M t ls ->
      ls2 = res_int_in M t ls -> 
      s2 = MF M (t + 1) (ls1 :: job_arrivals M s1)
                (ls2 :: res_int_arrivals M s1)
                (sched_state M s1) ->  
      SysStep M arv Inner s1 s2
  | FinalStep : forall s1 s2 s3 t ls ls1 ls2,
      t = ModelTime M s1 ->
      t > SchedTime M (sched_state M s1) ->
      arv t = ls -> 
      QI_in ls ->
      ls1 = jobs_in M t ls ->
      ls2 = res_int_in M t ls -> 
      s2 = MF M (t + 1) (ls1 :: job_arrivals M s1)
                (ls2 :: res_int_arrivals M s1)
                (sched_state M s1) ->  
      s3 = SchedStateUpdate M s2 ->
      SysStep M arv Final s1 s3.


(* Reflexive-transitive closure *)
Inductive BuildSlice (M: Model) (arv: Arrival_seq) :  
     STag -> forall (s1 s2: ModelFrame M), Prop :=
| StartTrans : forall s1 s2,
                       SysStep M arv Start s1 s2 ->
                       BuildSlice M arv Start s1 s2  
| InnerTrans : forall s0 s1 s2 b,
                       b = Start \/ b = Inner ->
                       BuildSlice M arv b s0 s1 ->
                       SysStep M arv Inner s1 s2 ->
                       BuildSlice M arv Inner s0 s2
| FinalTrans : forall s0 s1 s2 b,
                       b = Start \/ b = Inner ->
                       BuildSlice M arv b s0 s1 ->
                       SysStep M arv Final s1 s2 ->
                       BuildSlice M arv Final s0 s2.
                                     
Record Slice (M: Model) (arv: Arrival_seq) : Type := SL {
  slice_start : ModelFrame M ;
  slice_end : ModelFrame M ;
  slice : BuildSlice M arv Final slice_start slice_end ;
}.
 *)


Inductive OuterRun (M: Model) (arv: Arrival_seq) :
  ModelFrame M -> Prop :=
| ZeroStep : forall s: SchedState M,
    OuterRun M arv (InitModelFrame M s)
| NextStep : forall s1 s2 t ls ls1 ls2,
    OuterRun M arv s1 ->
    t = ModelTime M s1 + 1 ->
    arv t = ls -> 
    no_QI_in ls ->
    ls1 = jobs_in M ls ->
    ls2 = res_int_in M ls -> 
    s2 = MF M t (ls1 ++ job_arrivals M s1)
                (ls2 ++ res_int_arrivals M s1)
                (sched_state M s1) ->  
    OuterRun M arv s2.



Variant IntraStep (M: Model) (arv: Arrival_seq) : forall
    (b: bool) (s1 s2: ModelFrame M), Prop :=
  | NoAct : forall s s0 t ls ls1 ls2,
        t = ModelTime M s ->
        arv t = ls -> 
        no_QI_in ls ->
        ls1 = jobs_in M ls ->
        ls2 = res_int_in M ls -> 
        s2 = MF M (t + 1) (ls1 ++ job_arrivals M s1)
                (ls2 ++ res_int_arrivals M s1)
                (sched_state M s1) ->  
        OuterStep M arv false s1 s2


  | NoAct : forall s1 s2 t ls ls1 ls2,
        t = ModelTime M s1 ->
        arv t = ls -> 
        no_QI_in ls ->
        ls1 = jobs_in M ls ->
        ls2 = res_int_in M ls -> 
        s2 = MF M (t + 1) (ls1 ++ job_arrivals M s1)
                (ls2 ++ res_int_arrivals M s1)
                (sched_state M s1) ->  
        OuterStep M arv false s1 s2
  | NewAct : forall s1 s2 t ls ls1 ls2,
        t = ModelTime M s1 ->
        arv t = ls -> 
        QI_in ls ->
        ls1 = jobs_in M ls ->
        ls2 = res_int_in M ls -> 
        s2 = MF M (t + 1) (ls1 ++ job_arrivals M s1)
                (ls2 ++ res_int_arrivals M s1)
                (sched_state M s1) ->
        OuterStep M arv true s1 s2.



Variant OuterStep (M: Model) (arv: Arrival_seq) : forall
    (b: bool) (s1 s2: ModelFrame M), Prop :=
  | NoAct : forall s1 s2 t ls ls1 ls2,
        t = ModelTime M s1 ->
        arv t = ls -> 
        no_QI_in ls ->
        ls1 = jobs_in M ls ->
        ls2 = res_int_in M ls -> 
        s2 = MF M (t + 1) (ls1 ++ job_arrivals M s1)
                (ls2 ++ res_int_arrivals M s1)
                (sched_state M s1) ->  
        OuterStep M arv false s1 s2
  | NewAct : forall s1 s2 t ls ls1 ls2,
        t = ModelTime M s1 ->
        arv t = ls -> 
        QI_in ls ->
        ls1 = jobs_in M ls ->
        ls2 = res_int_in M ls -> 
        s2 = MF M (t + 1) (ls1 ++ job_arrivals M s1)
                (ls2 ++ res_int_arrivals M s1)
                (sched_state M s1) ->
        OuterStep M arv true s1 s2.

(* Reflexive-transitive closure *)
Inductive OuterTrans (M: Model) (arv: Arrival_seq) :  
  bool -> forall (s1 s2: ModelFrame M), Prop :=
| ST_refl : forall b s, OuterTrans M arv b s s  
| ST_trans : forall b1 b2 s0 s1 s2,
                       OuterTrans M arv b1 s0 s1 ->
                       OuterStep M arv b2 s1 s2 ->
                       OuterTrans M arv b2 s0 s2.

Variant BigStep (M: Model) (arv: Arrival_seq) : forall
    (s1 s2: ModelFrame M), Prop :=
 | OStep : forall s1 s2 s3,
       ModelTime M s1 = SchedTime M (sched_state M s1) -> 
       OuterTrans M arv true s1 s2 ->
       SchedCycle M s2 s3 ->
       BigStep M arv s1 s3.



(*******************************************************************
****************************************************************
*******************************************************************)


Record Job_info_all (CurTime : instant) : Type := JIN {
(** INHERITED INFO *)
  job : Job ;

  (* incoming arrival time, inherited from the arrival sequence *)
  incoming_arrival := job_arrival_time job ; 
  incoming_core := job_arrival_core job ; 

  (* inherited from task and job records *)  
  deadline : instant ; (* relative, either task- or job-related *)
  cost : nat ;         (* either task- or job-related *)
  slice : nat ;       (* either ... *)
  budget : nat ;       (* either ... *)

(*******************)

(** SCHEDULER INFO: computer by the schedule manager *)
  (* scheduling policy: task and job priority, either statically
     inherited or dynamically set by the scheduler *)
  priority_info : nat * nat ; 

  core : core_id ;                            
  
(** ARRIVAL INFO, by the arrival manager *)  
  (* job arrival sync. with scheduling cycle *) 
  sync_arrival : instant ;
  
  abs_deadline : nat := sync_arrival + deadline ;
  jitter := sync_arrival - incoming_arrival ; (* quantum or event related *)

(** SHAPE INFO (PTM): computed by the shape manager *)
  being_delayed : bool ;
  
  present_arrival : option instant := match being_delayed with
         | true => None
         | false => Some sync_arrival end ;    

  (* 0 if the job hasn't been delayed *)
  shape_delay : option duration := match present_arrival with
                   | Some n => Some (n - sync_arrival)
                   | None => None end;

(*******************)

  last_ready_enqueued : option instant ;

  active_enqueued_since : option instant ;
  
  run_enqueued_since : option instant ;

  blocked_since : option instant ;

  ended : bool ;  
   
(** SERVICE INFO (PTM/DTM): computed by the service manager *)
  (* computation of the received service *)
  receiving_service : bool :=
    match (run_enqueued_since, blocked_since) with
    | (Some _, None) => true
    | _ => false end ;
  
  rec_service : duration ;      

  (* priority for LLF, computed at MSR (PTM); in general PTM/DTM *)
  due_service := cost - rec_service ;
  latency := abs_deadline - CurTime ;
  laxity := latency - due_service ;
  
(** BUDGET INFO (PTM/DTM): computed by the budget manager *)
  (* computation of the remaining budget (PTM/DTM) *)
  rem_budget : nat := match run_enqueued_since with
                      | Some n => n + budget - CurTime 
                      | None => 0 end ;

  (* held (reentrant) locks, if known *)  
  held_locks : option (list (Resource * nat)) ;

  (* resources needed for next execution slice, if known *)  
  next_needed_resources : option (list Resource) ;                       
  }.

(*********************************************************************)

Record Model : Type := {
  cores : core_id -> option Core ;
  resources : res_id -> option Resource ;
  tasks : task_id -> option Task ;
  }. 

Record SFrame (M: Model) : Type := {
  CurrentTime : instant ;
  jobs : job_id -> Job ;
  }.








(****************************************************************************)
(****************************************************************************)
(****************************************************************************)

Definition Core : Type := nat.
Definition Res_id : Type := nat.
Definition Job_id : Type := nat.
Definition Task_id : Type := nat.

(** TASKS, JOBS, RESOURCES *)

Record Resource : Type := {
  res_id : Res_id ;
  local : option Core ; (* if none, global *)
  }.

Record Locking : Type := {
  lock_owner : Job_id ;
  locking_start : instant ; (* locking start time *)
  max_locking : duration ; (* max cost of the critical section *)
  }.

Record Task : Type := {
  task_id : Task_id ;
  period : duration ;         (* minimum inter-arrival time *) 
  task_core : nat ;
  task_deadline : option duration ; 
  task_cost : option duration ;   (* worst case execution time, if given *)
  slice : option duration ;  (* None: non-preemtible task
                                Some: smallest non-preemptible slice *)
  task_priority : nat ; 
  }.

(* job as temporal event and task activation *)
Record Event : Type := EV {
  job_id : Job_id ;
  arrival : instant ;
  task_ref : Task_id ;                         
  }.

(* job as event extended with mutable data *)
Record Job : Type := JD {
  event : Event ;
  job_core : Core ;         (* core the job is assigned to *)
  job_deadline : option nat ; 
  job_cost : option nat ;    
  job_budget : option duration ; (* running time before self-suspension 
                                after release, if assigned *)
  job_priority : option nat ; 
  basic_jitter : duration ;
  }.

(* task activation request as job and associated task *)
Record TAct : Type := TA {                        
  jobA : Job ;
  taskA : Task ;
  }.

(** INTERRUPTS AND ARRIVAL SEQUENCES *)

(* interrupts: QI (quantum intr.) starts the scheduler; 
   Boolean parameter says whether the interrupt is maskable *)
Inductive IntrT : bool -> Type := QI : IntrT false
              | CSI (c: Core) (j: option TAct) : IntrT false
              | JTI: forall m (j: TAct), IntrT m
              | ATI: forall m (i: Job_id) (a: TAct -> list TAct), IntrT m
              | DI: forall m (r: Resource), IntrT m
              | IPI: forall m (c: Core) (ls: list (IntrT false)), IntrT m.   

Record Intr := IT {
                   intr_id : nat ;
                   masked : bool ;
                   intr_type : IntrT masked ;
                   isr_cost : duration ;
                   }.

(* Prosa-style arrival sequence *)
Definition Arrival_seq : Type := time -> list Intr.

(** TASK STATES *)

Variant TaskState := SchedTsk | UnschedTsk.

(** JOB STATES *)
(* Incoming is only for Job, all the others for Job_info *)

Variant Enq := RE | CE.

Variant Arrived := DELAYED | PRESENT | UNMASKED.

Variant Active : Enq -> Type :=
  | READY : Active RE
  | RESUMING : Active RE
  | WAITING : Active RE
  | YIELDING : Active CE
  | SWITCH : Active CE.

Variant Running := NORMAL | NONPREEMPT | INHERITING | BOOSTED.

Variant Blocked : Enq -> Type :=
  | SPINNING : Blocked CE
  | SUSPENDING : Blocked CE
  | PREEMPTED : Blocked RE.                                                

Variant Ended := COMPLETED | ABORTED.

Variant JobState := ARRIVED (x: Arrived)
                  | ACTIVE (y: Enq) (x: Active y)
                  | RUNNING (x: Running)
                  | BLOCKED (y: Enq) (x: Blocked y)
                  | ENDED (x: Ended).

Import ListNotations.

(* active-queue job states (ACTIVE and BLOCKED) *)
Definition REnqueuedL : list JobState := [ACTIVE RE READY;
                                         ACTIVE RE RESUMING; 
                                         ACTIVE RE WAITING;
                                         BLOCKED RE PREEMPTED].

(* currently executing-queue job states (RUNNING, BLOCKED and ENDED) *)
Definition CEnqueuedL : list JobState := [RUNNING NORMAL; RUNNING NONPREEMPT;
                                         RUNNING INHERITING; RUNNING BOOSTED;
                                         BLOCKED CE SPINNING;
                                         ACTIVE CE SWITCH; 
                                         ACTIVE CE YIELDING; 
                                         BLOCKED CE SUSPENDING;
                                         ENDED COMPLETED; ENDED ABORTED].


(* 
Variant Evn := A | I.

Definition SchedAction := [ARRIVED DELAYED; ARRIVED PRESENT; ACTIVE READY; 
                ACTIVE SWITCH; RUNNING _; BLOCKED PREEMPTED].

Definition IntAction := [ARRIVED UNMASKED; ACTIVE YIELDING; BLOCKED SPINNING;
              ENDED COMPLETED].

Definition ExtAction := [ACTIVE WAITING; ACTIVE RESUMING; 
              BLOCKED SUSPENDING; ENDED ABORTED].

(* ---------------------------------------------------------- *)

Definition Jitter := [ACTIVE CE YIELDING; BLOCKED CE SUSPENDING; 
                      ACTIVE CE SWITCH; ENDED COMPLETED; ENDED ABORTED]
*)
(*
signals

Arrived j | Locked r | Unlocked r | Yield j | Abort j 

scheduler actions

Start | Handle s | Add j | Delay j | Schedule (I/N) j | Preempt j | 
Suspend (A/B) j |  Resume j | Cancel j | Reorder (A/C) | Reschedule | 
Migrate j c | End  

*)

(** MODEL *)

Variable CurrentTime : instant.

Record Model : Type := {
  cores : set Core ;
  tasks : set Task ;
  resources : set Resource ;
  }. 

(** JOB INFO *)

(* jobs extended with dynamic and scheduluing info.
   'priority' will be set according to the policy.
    FP: priority = task_priority, present_arrival
    RM: priority = period taskI, present_arrival
    DM: priority = task_deadline taskI, present_arrival
    TDMA: priority = task_state, present_arrival 
    FIFO: priority = none, present_arrival
    RR: priority = none, last_enqueued 
    EDF: priority = none, abs_deadline  
    LLF: priority = none, laxity 
 *)

(*
From mathcomp Require Import ssreflect ssrbool eqtype ssrnat seq fintype bigop.

  Variable ProcessorState: Type.
  
  Definition arrival_sequence := time -> seq Job.
  
  Definition schedule := time -> ProcessorState.

  Definition TimedJobRel := time -> Job -> Job -> Prop.
  Variable job_priority_rel : TimedJobRel.

  Definition ModelRel := arrival_sequence -> schedule -> Prop.
  Variable ScheduleRespectJobPrior : ModelRel. 
*)

Record Job_info : Type := JI {
(** INHERITED INFO *)
  task : Task ;
  job : Job ;
  
  (* inherited from task and job records *)  
  core : nat ;                            
  deadline : instant ; (* relative, either task- or job-related *)
  cost : nat ;         (* either task- or job-related *)
  budget : nat ;       (* either job_budget or slice *)

  (* incoming arrival time, inherited from the arrival sequence *)
  incoming_arrival := arrival (event job) ; 

(** SCHEDULE INFO: computer by the schedule manager *)
  (* scheduling policy: task and job priority, either statically
     inherited or dynamically set by the scheduler *)
  priority_info : nat * nat ; 
  
(** PTM: PERSISTENT TIME INFO: computed by the time manager at 
       each scheduling quantum (main scheduling routine, MSR) *)
  CurTime : instant ; (* the schedulig cycle start time *)

(** DTM: DYNAMIC TIME INFO: computed by the time manager throughout
           a quantum (short scheduling routine, SSR) *)
(*  SE_time : instant ; (* last time unit for the scheduler time manager *)  
*)

(** TIME FRAME INFO: PTM or DTM, by the time manager *)   
  (* the current frame is a start cycle one iff SC_time >= SE_time *) 
(*  cycle_start_frame : bool := match (compare SC_time SE_time) with
                        | Lt => false
                        | _ => true end ;
*)
   (* frame current time *)
(*   CurTime : instant := max SC_time SE_time ; *)
  
(** ARRIVAL INFO (PTM/DTM), by the arrival manager *)  
  (* should historically agree with job_state *)
(*  just_arrived : bool ; *)
   
  (* job becomes ARRIVED.
         (PTM) PRESENT and DELAYED: arrival sync. with main scheduling cycle 
         (DTM) UNMASKED: incoming arrival + event jitter *) 
  sync_arrival : instant ;
(*
  := match just_arrived with
    | false => 0   (* dummy: until the job isn't ARRIVED, no job_info *)
    | true => CurTime end ;    
*)
  abs_deadline : nat := sync_arrival + deadline ;
  jitter := sync_arrival - incoming_arrival ; (* quantum or event related *)

  being_delayed : bool ;
  
(** SHAPE INFO (PTM): computed by the shape manager *)
  (* job PRESENT for the scheduler *)
  present_arrival : option instant := match being_delayed with
         | true => None
         | false => Some sync_arrival end ;    

  (* 0 if the job hasn't been delayed *)
  shape_delay : duration := match present_arrival with
                   | Some n => n - sync_arrival
                   | None => 0 end;

(************)

  last_ready_enqueued : option instant ;

  active_enqueued_since : option instant ;
  
  run_enqueued_since : option instant ;

  blocked_since : option instant ;

  ended : bool ;  
   
(*  
(** TASK/JOB GENERAL STATE INFO (PTM/DTM), by the job manager *)  
  (* current task and job state, according to scheduler *)  
  task_state : TaskState ;   (* PTM *)
  job_state : JobState ;     (* PTM/DTM *)
*)  

(** SERVICE INFO (PTM/DTM): computed by the service manager *)
  (* computation of the received service *)
  receiving_service : bool :=
    match (run_enqueued_since, blocked_since) with
    | (Some _, None) => true
    | _ => false end ;
  
  rec_service : duration ;       (* PTM/DTM *)

  (* priority for LLF, computed at MSR (PTM); in general PTM/DTM *)
  due_service := cost - rec_service ;
  latency := abs_deadline - CurTime ;
  laxity := latency - due_service ;
  
(** BUDGET INFO (PTM/DTM): computed by the budget manager *)
  (* computation of the remaining budget (PTM/DTM) *)
  rem_budget : nat := match run_enqueued_since with
                      | Some n => n + budget - CurTime 
                      | None => 0 end ;

(*  (* determined by the locking policy: whether suspension is needed or
     waiting suffices, with the last blocking *)
  suspension : option bool ; 
*)

  (* held (reentrant) locks, if known *)  
  held_locks : option (list (Resource * nat)) ;

  (* resources needed for next execution slice, if known *)  
  next_needed_resources : option (list Resource) ;                       
  }.

(*****************************************************************)

Definition eq_dec A : forall n m : A, {n = m} + {n <> m}.
Admitted.

Definition in_set A : A -> set A -> bool := set_mem (eq_dec A).
Definition ins {B} A n : Prop := in_set B n A = true.

Definition h_queues (C: set Core) (T: set Task) : Type := 
  forall n: nat, ins C n -> forall m: Task, ins T m ->
             sig (@Forall Job_info (fun x => task x = m
                  /\ core x = n)).

Definition h_shape (C: set Core) (T: set Task) : Type := 
  forall n: nat, ins C n -> forall m: Task, ins T m ->
             sig (fun x => task x = m
                  /\ core x = n).

Definition h_map {A: Type} (P: set A) (B: Type) : Type :=
  forall n: A, ins P n -> B.

(***************************************************************)

(** SCHEDULER STATE *)

(*
Record SchedCycle : Type := SC {
  active : bool ;  (* true during the scheduling cycle; 
                      false otherwise *)
  cycle_start : option instant ;  (* last cycle start *)
  cycle_cost : option duration ;  (* max cycle duration *)
}.
*)

Record SchedState (M : Model) : Type := SST {
(*  sched_act : SchedCycle ; (* true during the scheduling cycle; 
                           false otherwise *)
*)
  act_time : instant ;  (* last cycle start *)
  act_cost : duration ;  (* max cycle duration *)

  arrivals : list Intr ; (* arrivals that need immediate service *)

  shape : h_shape (cores M) (tasks M) ; (* used to enforce minimum 
                                         inter-arrival times *)
  delayed_jobs : list Job_info ; (* delayed to next cycle (by the shaper) *)
  
  present_jobs : list Job_info ; (* active jobs at cycle start *)
    
  ready_queues : h_queues (cores M) (tasks M) ; (* ready etc. *)
  
  currently_executing : h_map (cores M) Job_id ; (* currently running etc. *) 
  
  locked_by : h_map (resources M) (option Locking) ;  (* locked resources *)

  blocking : h_map (resources M) (list Job_id) ; 
 }. 

(***************************************************************)

Lemma h_queues_nil (C: set nat) (T: set Task) : h_queues C T.
  unfold h_queues.
  intros.
  eexists nil.
  eauto.
Defined.

(*
Variant JobState := ARRIVED | DELAYED | PRESENT
                    | READY | RUNNING 
                    | PREEMPTING | SPINNING | SUSPENDING 
                    | BLOCKED | RESUMING | NEEDY 
                    | ENDED | ABORTED.
*)
(*
Import ListNotations.

(* not yet on the r-queues:
   ARRIVED: just arrived ;
   DELAYED: arrived, but delayed by the shaper ;
   PRESENT: arrived for the scheduler (scheduling cycle start) 
*) 
Definition PreEnqueuingStates := [ARRIVED; DELAYED; PRESENT].

(* on the r-queues:
   BLOCKED: it has been blocked while running 
   NEEDY: it has not been blocked, but some resources it needs to run
          are locked 
   RESUMED: it has been unblocked, but still waits for the scheduler 
            to wake up
   READY: ready to execute if scheduled
*)
Definition EnqueuingStates := [BLOCKED; NEEDY; RESUMING; READY].

(* active on the currently executing list: 
   SPINNING: busy-waiting (spinning) for a resource 
   RUNNING: receiving service
   SUSPENDING: waiting for the scheduler to preempt it 
               as it is blocked
   PREEMPTING: waiting for the scheduler to preempt it 
               without being blocked
*)
Definition ActiveStates := [SPINNING; RUNNING; SUSPENDING; PREEMPTING].

(* no more active, on the executing list *)
(* ENDED: need no more service, waiting for the scheduler to delete it
   ABORTED: will receive no more service, 
            waiting for the scheduler to delete it 
*)
Definition PostActiveStates := [ENDED; ABORTED].
*)

(*  
  block_queues : h_queues (cores M) (tasks M) ; 
  unblock_queues : h_queues (cores M) (tasks M) ;
*) (* just unblocked, 
     before rescheduling, which may take place by merging either with 
     internal_queue or ready_queue *)
(*
  ready_job : option time := match blocked with
                             | Some _ => None
                             | None => match release with
                                       | Some _ => None
                                       | None =>
                                         match (r_queuing, unblocking) with
                                         | (Some m, Some n) => Some (max m n)
                                         | (Some m, None) => Some m
                                         | (None, _) => None
                                         end end end ;
  
  (* last spinning start time, if waiting *)
  waiting : option (instant * Resource) := match suspension with
                              | None => None
                              | Some true => None
                              | Some false => blocked
                              end ;
  
  (* last waking time, if running (first waking is release) *)
  waking : option instant := match released with
                             | None => None
                             | Some _ => match blocked with
                                       | None => None  
                                       | Some true => None
                                       | Some false => unblocking
                                       end end ;


  waking : option instant := match blocked with
                             | Some _ => None
                             | None => match suspension with
                                       | None => None  
                                       | Some true => None
                                       | Some false => unblocking
                                       end end ;
  }.
*)

(*
Inductive Intr := QI (t: duration)
                | CSI (t: duration) (c: Core) (j: option Job)
                | JTI (m: bool) (t: duration) (j: Job)
                | ATI (m: bool) (t: duration) (i: Job_id)
                      (a: Job -> list Job)
                | DI (m: bool) (t: duration) (r: Resource)
                | IPI (m: bool) (t: duration) (c: Core) (i: option Job).   
*)  
(*
Definition job_array {A: Type} (P: set A) : Type :=
  h_array P (option Job_info).
*)

(*
Lemma job_queue_nil {A: Type} (P: set A) : job_array P.
  unfold job_array.
  unfold h_array.
  intros.
  exact None.
Defined.
*)

(*  arrival_queue := {| event := j; release := None ;
                      service := cost (task j) ;
                      job_priority := None ;
                      core := core_orig j |} :: arrival_queue M s ;
*)

(*********************************************************************)

Variable M : Model.

(* job is in the h_queues *)
Definition inQ (ls: h_queues (cores M) (tasks M)) (j: job_data) : bool.
Admitted.

(* updates ready_queues, adding a job, checking block and unblock queues *)  
Definition add_ready_job (j: job_data)
           (rq bq uq: h_queues (cores M) (tasks M))
           : h_queues (cores M) (tasks M).
Admitted.

(* updates block queue, in presence of a blocking event *)
Definition block_event_update (j: job) (l: lock) 
           (bq: h_queues (cores M) (tasks M)) :
                    h_queues (cores M) (tasks M).
Admitted.

(* updates block queue and unblock queue, in presence of a unblocking
   event *)
Definition unblock_event_update (l: lock) 
           (bq: h_queues (cores M) (tasks M)) (uq: h_queues (cores M) (tasks M)) : 
  h_queues (cores M) (tasks M) *
  h_queues (cores M) (tasks M).
Admitted.

(* updates ready_queues, canceling a job *)  
Definition cancel_ready_job (j: job_data)
           (rq: h_queues (cores M) (tasks M))
           : h_queues (cores M) (tasks M).
Admitted.

(* updates block_queues, canceling a job *)  
Definition cancel_blocked_job (j: job_data)
           (bq: h_queues (cores M) (locks M))
           : h_queues (cores M) (tasks M).
Admitted.

(* updates unblock_queues, canceling a job *)  
Definition cancel_unblocked_job (j: job_data)
           (rq: h_queues (cores M) (tasks M))
           : h_queues (cores M) (tasks M).
Admitted.

(*****************************************************)

(* filter scheduling_queue by the start_queue, put the leftover back in
  arrival_queue *)
Definition filter_arrival_queue (aq: list job) 
           (sa: job_array (tasks M)) : (list job * list job_data).
Admitted.

Definition start_sched :
  SchedState M -> time -> time -> SchedState M := fun s t d => match s with     
  | SST _ sa aq iq sh rj rq bq uq => match sa.(active) with
     | true => s
     | false => let (aq', iq') := filter_arrival_queue aq sh in 
                let sa' := SAC true (Some t) (Some d) in
                SST M sa' aq' iq' sh rj rq bq uq
     end
  end.                                     

Definition update_arrival_queue :
  SchedState M -> job -> SchedState M := fun s j => match s with
  | SST _ sa aq iq sh rj rq bq uq => let aq' := j :: aq in
     SST M sa aq' iq sh rj rq bq uq end.

Definition update_block_event :
  SchedState M -> job -> lock -> SchedState M := fun s j l => match s with
  | SST _ sa aq iq sh rj rq bq uq => let bq' := block_event_update j l bq in
     SST M sa aq iq sh rj rq bq' uq end.
   
Definition update_unblock_event :
  SchedState M -> lock -> SchedState M := fun s l => match s with
  | SST _ sa aq iq sh rj rq bq uq =>
     let (bq', uq') := unblock_event_update l bq uq in
     SST M sa aq iq sh rj rq bq' uq' end.
   

(******************************************************)

Variable SPolicy : Type.

(* assigns priorities and preemption times to the internal queue,
   based on a scheduling policy and a preemption one *) 
Definition assign_priorities (S: SPolicy) (iq: list job_data) :
  list job_data.
Admitted.

(* updates the running jobs, removing them from the ready queues,
   depending on a policy *)
Definition schedule_jobs (S: SPolicy) (iq: list job_data)
           (aj: job_array (cores M))
           (rq: h_queues (cores M) (tasks M)) :
  job_array (cores M) * h_queues (cores M) (tasks M).
Admitted.

(**************************************************************)

(* TODO (the actual DSL): MORE TO ADD ...

    SYNTAX: scheduling steps, corresponding to atomic instructions
    carried out by the scheduler, external instructions (interrupts)
    processed by the scheduler, and recursive programming constructs
    (for sequencing and parallelizing). In general, each instruction
    comes with a timer value and an arriving job (which may an actual
    job or an interrupt).  *)
Inductive Exp : Type :=
                      (* external instructions *)
                      | StartSCycle (j: job) (t: time)
                      | NewJobI (j: job) (t: time)
                      | BlockI (j: job) (l: lock) (t: time)              
                      | UnblockI (l: lock) (t: time)              
                      | EndI (j: job) (t: time)              
                      | CancelI (j: job) (t: time)              
                      (* internal instructions *)
                      | Preempt (j: job_data)  
                      | Sched (c: nat) (j: job_data) (t: time)
                      (* language constructs *)        
                      | Seq (i1 i2: Exp)
                      | Multi (f: h_array (cores M) Exp).

Definition ExpS := list Exp.

Variable SchedStart : task_type -> Prop.

Variable BlockIV : job -> lock -> task_type.

Variable UnblockIV : lock -> task_type.

Variable CancelIV EndIV : task_type.
(* Parameter TimerAx : ins (intrps M) Timer. *)

(* SMALL STEP SEMANTICS *)
Inductive SchedStep :
  forall (s1 s2: SchedState M) (es1 es2: ExpS), Prop :=
| NewSCycle_rule : forall s1 s2 es j t, 
    s2 = start_sched s1 t (cost (task j)) -> 
    SchedStep s1 s2 (StartSCycle j t :: es) es
| NewJobI_rule : forall s1 s2 es j t,
    s2 = update_arrival_queue s1 j ->
    SchedStep s1 s2 (NewJobI j t :: es) es 
| BlockI_rule : forall s1 s2 es j l t,
    s2 = update_block_event s1 j l ->
    SchedStep s1 s2 (BlockI j l t :: es) es 
| UnblockI_rule : forall s1 s2 es l t,
    s2 = update_unblock_event s1 l ->
    SchedStep s1 s2 (UnblockI l t :: es) es. 


(* TODO: all the other cases *)

(* Reflexive-transitive closure *)
Inductive SchedTrans :  
  forall (s1 s2: SchedState M) (es1 es2: ExpS), Prop :=
| ST_refl : forall s es, SchedTrans s s es es 
| ST_trans : forall s0 s1 s2 es0 es1 es2,
                       SchedStep s0 s1 es0 es1 ->
                       SchedTrans s1 s2 es1 es2 ->
                       SchedTrans s0 s2 es0 es2.

(* Labelled transition system: notion of step, e0 is the policy *)
Variant OuterStep (e0: Exp) : forall
    (s1 s2: SchedState M) (t: time) (e: option job), Prop :=
    | NoEvent : forall s1 s2 t es1 es2,
        SchedTrans s1 s2 es1 es2 -> 
        OuterStep e0 s1 s2 t None
    | NewSCycle : forall s1 s2 t j es1 es2,
        SchedStart (task j) ->
        SchedTrans s1 s2 (StartSCycle j t :: e0 :: es1) es2 ->           
        OuterStep e0 s1 s2 t (Some j)        
    | NewJob : forall s1 s2 t j es,
        ins (tasks M) (task j) ->
        SchedTrans s1 s2 (NewJobI j t :: es) es -> 
        OuterStep e0 s1 s2 t (Some j) 
    | Block : forall s1 s2 t j j' l es,
        task j = BlockIV j' l ->
        SchedTrans s1 s2 (BlockI j' l t :: es) es -> 
        OuterStep e0 s1 s2 t (Some j) 
    | Unblock : forall s1 s2 t j l es,
        task j = UnblockIV l ->
        SchedTrans s1 s2 (UnblockI l t :: es) es -> 
        OuterStep e0 s1 s2 t (Some j)
    | EndJob : forall s1 s2 t j es,
        task j = EndIV ->
        SchedTrans s1 s2 (EndI j t :: es) es -> 
        OuterStep e0 s1 s2 t (Some j)
    | CancelJob : forall s1 s2 t j es,
        task j = CancelIV ->
        SchedTrans s1 s2 (CancelI j t :: es) es -> 
        OuterStep e0 s1 s2 t (Some j).

(* initial scheduler state *)
Definition InitSchedState := {|
  sched_act := SAC false None None ;

  arrival_queue := nil ;
  internal_queue := nil ; 
  
  shape_array := job_queue_nil (tasks M) ;
  running_jobs := job_queue_nil (cores M) ;

  ready_queues := h_queues_nil (cores M) (tasks M) ;
  block_queues := h_queues_nil (cores M) (tasks M) ;  
  unblock_queues := h_queues_nil (cores M) (tasks M) ;  
 |}. 

(* the scheduler state at time t, starting from the initial state, given 
   the Prosa-style arrival sequence (monocore, here) *)
Inductive OuterRun (e: Exp) (aa: arrival_seq) :
  time -> SchedState M -> Prop :=
| ZeroStep : OuterRun e aa 0 InitSchedState
| NextStep : forall n s1 s2, OuterRun e aa n s1 ->
                       let j := aa n in       
                       OuterStep e s1 s2 n j ->
                       OuterRun e aa (S n) s2.


(*
Inductive SchedOuterStep : forall
    (s1 s2: SchedState M) (es: ExpS) (t: time) (e: option job), Prop :=
    | NoEvent : forall s1 s2 t es,
        SchedInnerStep s1 s2 es -> 
        SchedOuterStep s1 s2 es t None
    | NewJob : forall s1 s2 t j es,
        ins (tasks M) (task j) ->
        SchedInnerStep s1 s2 (NewJobI j t :: es) -> 
        SchedOuterStep s1 s2 es t (Some j) 
    | TimerInt : forall s1 s2 t j es,
        ins (intrps M) (task j) ->
        SchedInnerStep s1 s2 (StartSCycle t :: es) ->           
        SchedOuterStep s1 s2 es t (Some j)        
    | Block : forall s1 s2 t j es,
        ins (intrps M) (task j) ->
        SchedInnerStep s1 s2 (BlockI j t :: es) -> 
        SchedOuterStep s1 s2 es t (Some j) 
    | Unblock : forall s1 s2 t j es,
        ins (intrps M) (task j) ->
        SchedInnerStep s1 s2 (UnblockI j t :: es) -> 
        SchedOuterStep s1 s2 es t (Some j)
    | ECancel : forall s1 s2 t j es,
        ins (intrps M) (task j) ->
        SchedInnerStep s1 s2 (CancelI j t :: es) -> 
        SchedOuterStep s1 s2 es t (Some j).
*)

(*        let s3 := update_arrival_queue s1 j in  
        SchedOuterStep s1 s3 es t (Some j).*)
(*        let s3 := start_sched s1 in 
        SchedInnerStep s3 s2 ->           
        SchedOuterStep s1 s2 t (Some j) *)

(*
Definition SchedInnerStep (s1 s2: SchedState M) : Prop.
Admitted.

Inductive SchedOuterStep : forall
    (s1 s2: SchedState M) (t: time) (e: option job), Prop :=
    | NoEvent : forall s1 s2 t,
        SchedInnerStep s1 s2 -> 
        SchedOuterStep s1 s2 t None
    | NewJob : forall s1 s2 t j,
        ins (tasks M) (task j) ->
        SchedInnerStep s1 s2 -> 
        let s3 := update_arrival_queue s1 j in 
        SchedOuterStep s1 s3 t (Some j)
    | TimerInt : forall s1 s2 t j,
        ins (intrps M) (task j) ->
        let s3 := start_sched s1 in 
        SchedInnerStep s3 s2 ->           
        SchedOuterStep s1 s2 t (Some j)
    | Block : forall s1 s2 t j,
        ins (intrps M) (task j) ->
        SchedOuterStep s1 s2 t (Some j)
    | Unblock : forall s1 s2 t j,
        ins (intrps M) (task j) ->
        SchedOuterStep s1 s2 t (Some j)
    | ECancel : forall s1 s2 t j,
        ins (intrps M) (task j) ->
        SchedOuterStep s1 s2 t (Some j).
*)                       


(**********************************************************************)

(*  
Lemma lift_neq1 {A: Type} (x: A) : Some x <> None.
  discriminate.
Defined.

Lemma lift_neq2 {A: Type} (x: A) : None <> Some x.
  discriminate.
Defined.

  fun fq m m' => match (m, m') return {_ = _} + {_ <> _} with
                 | (Some z, Some z') => lift_eq fq z z' 
                 | (None, None) => left eq_refl
                 | (Some x, None) => right (lift_neq1 x)
                 | (None, Some x) => right (lift_neq2 x) 

Definition option_eq_dec {A: Type}
     : (forall x y : A, {x = y} + {x <> y}) ->
       forall m m' : option A, {m = m'} + {m <> m'} :=
  fun fq m m' => match (m, m') return {_ = _} + {_ <> _} with
                 | (Some z, Some z') => lift_eq fq z z' 
                 | (None, None) => left eq_refl
                 | (Some x, None) => right (lift_neq1 x)
                 | (None, Some x) => right (lift_neq2 x)                        
                 end.             
*)


(*
Definition update_rem_task_budget (w: Task_info) : Task_info :=
  match w with TFI x1 x2 x3 x4 x5 =>
               TFI x1 x2 x3 x4
                   (fun c => match (option_eq_dec Nat.eq_dec (Some c) x2) with
                             | left _ => x4 c
                             | right _ => x5 c end) end.
    
Definition IAM_update_active_task_queues_plus (env: TEnv)
           (qs: taqs_type) : core_id -> option (task_id * Task_info) *
                                        list task_id := fun c => 
  let ls := qs c in 
  match ls with
  | nil => (None, nil)
  | x :: xs => match (findE env x) with
               | Some y => match (task_rem_budget y c) with
                           | (Some 0) => match xs with
                              | nil =>
                               (Some (x, update_rem_task_budget y), [x])
                              | z :: zs =>
                                (Some (z, update_rem_task_budget y),
                                 ls ++ [x])
                                   end                              
                           | (Some _) => (None, ls)
                           | None => (None, xs) end
               | None => (None, nil) end
  end.               

Definition reset_task_rem_budget_aux (env: TEnv)
           (qs: taqs_type) : core_id -> option (task_id * Task_info) :=
  fun c => fst (IAM_update_active_task_queues_plus env qs c).

Definition IAM_reset_task_rem_budget (env: TEnv)
           (qs: taqs_type) : TEnv :=
  let f := reset_task_rem_budget_aux env qs in
  let g := fun x => match (current_task_core x) with
                    | Some c => match (f c) with
                                | Some w => snd w
                                | None => x end
                    | None => x end in             
  mapE g env.  
*)  
(*
Definition IAM_update_active_task_queues_aux' (env: TEnv)
           (qs: taqs_type) : core_id -> TEnv * list task_id := fun c => 
  let ls := qs c in 
  match ls with
  | nil => (env, nil)
  | x :: xs => match (findE env x) with
               | Some y => match (task_rem_budget y c) with
                           | (Some 0) => match xs with
                              | nil =>
                               (map_updateE env x update_rem_task_budget, [x])
                              | z :: zs =>
                                (map_updateE env z update_rem_task_budget,
                                 ls ++ [x])
                                   end                              
                           | (Some _) => (env, ls)
                           | None => (env, xs) end
               | None => (env, nil) end
  end.               
*)
(*
Definition IAM_update_task_rem_budget (env: TEnv)
           (qs: taqs_type) : TEnv := fun c => 
  let ls := qs c in 
  match ls with
  | nil => (env, nil)
  | x :: xs => match (findE env x) with
               | Some y => match (task_rem_budget y c) with
                           | (Some 0) => match xs with
                              | nil =>
                               (map_updateE env x update_rem_task_budget, [x])
                              | z :: zs =>
                                (map_updateE env z update_rem_task_budget,
                                 ls ++ [x])
                                   end                              
                           | (Some _) => (env, ls)
                           | None => (env, xs) end
               | None => (env, nil) end
  end.               
*)

(*
Definition IQM_job_policy (env: JEnv)
           (prt: Job_info -> option nat)
           (bdg: Job_info -> option duration) :
     job_id -> option nat * option duration := fun j => 
  let f := opt_bind_env env prt in
  let g := opt_bind_env env bdg in
  (f j, g j).                            
*)  
