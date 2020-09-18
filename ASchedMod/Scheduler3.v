Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Definition time : Type := nat.
Definition instant : Type := time.
Definition duration : Type := time.

Record task_type : Type := {
  task_id : nat ;
  task_priority : nat ; 
  period : duration ;
  rel_deadline : duration ;
  cost : duration ;   (* worst case execution time *)
  slice : option duration ;  (* None: non-preemtible task
                                Some: smallest non-preemptible slice *)
  }.

Record job : Type := {
  id : nat ;
  task : task_type ;
  arrival : instant ;
  core_orig : nat ;  (* core the job arrives on *)
  }.

(* Prosa-style arrival sequence *)
Definition arrival_seq : Type := time -> option job.

(* job extended with mutable info *)
Record job_data : Type := {
  event : job ;
  release : option instant ;  (* None: not yet released
                                 Some: last release/unblocking *)
  service : duration ; (* service still needed *)
  job_priority : option nat ; 
  core : nat ;         (* core the job is assigned to *) 
  }.


Definition eq_dec A : forall n m : A, {n = m} + {n <> m}.
Admitted.

Definition in_set A : A -> set A -> bool := set_mem (eq_dec A).
Definition ins {B} A n : Prop := in_set B n A = true.

Definition h_queues (C: set nat) (T: set task_type) : Type := 
  forall n: nat, ins C n -> forall m: task_type, ins T m ->
    sig (@Forall job_data (fun x => task (event x) = m /\ core x = n)).

Definition job_queue {A: Type} (P: set A) : Type :=
  forall n: A, ins P n -> option job_data.

Record Model : Type := {
  cores : set nat ;
  tasks : set task_type ;
  intrps : set task_type ;
  }. 

Record SchedState (M : Model) : Type := {
  arrival_queue : list job_data ;
  
  run_queues : h_queues (cores M) (tasks M) ;
  active_queue : job_queue (cores M) ;
  start_queue : job_queue (tasks M) ;
  }.

Lemma h_queues_nil (C: set nat) (T: set task_type) : h_queues C T.
  unfold h_queues.
  intros.
  eexists nil.
  eauto.
Defined.

Lemma job_queue_nil {A: Type} (P: set A) : job_queue P.
  unfold job_queue.
  intros.
  exact None.
Defined.

Definition update_arrival_queue (M: Model) :
  SchedState M -> job -> SchedState M :=
fun s j => 
  {|
(*  is_core := is_core s ;
  is_task := is_task s ;
*)
  arrival_queue := {| event := j; release := None ;
                      service := cost (task j) ;
                      job_priority := None ;
                     core := core_orig j |} :: arrival_queue M s ;
  
  run_queues := run_queues M s ;
  active_queue := active_queue M s ;
  start_queue := start_queue M s ;
  |}.



(*********************************************************************)
(*
Variable Is_core : nat -> Prop.
Variable Is_task : task_type -> Prop.
Variable Is_timer : task_type -> Prop.
 *)

Variable M : Model.

(* TODO (the actual DSL): scheduling step, corresponding to an atomic 
    instruction carried out by the scheduler, given a timer value and 
    an optional arriving job.
 *)
Definition SchedInnerStep (s1 s2: SchedState M) : Prop.
Admitted.

Inductive SchedOuterStep : forall
    (s1 s2: SchedState M) (t: time) (e: option job), Prop :=
    | NoEvent : forall s1 s2 t, SchedOuterStep s1 s2 t None
    | NewJob : forall s1 s2 t j,
        ins (tasks M) (task j) ->
        s2 = update_arrival_queue M s1 j -> 
        SchedOuterStep s1 s2 t (Some j)
    | TimerInt : forall s1 s2 t j,
        ins (intrps M) (task j) ->
        SchedInnerStep s1 s2 ->
        SchedOuterStep s1 s2 t (Some j).

Definition InitSchedState := {|
  arrival_queue := nil ;
  
  run_queues := h_queues_nil (cores M) (tasks M) ;

  active_queue := job_queue_nil (cores M) ;
  start_queue := job_queue_nil (tasks M) ;  
  |}. 

(* the scheduler state at time t, starting from the initial state, given 
   the Prosa-style arrival sequence *)
Inductive SchedRun (aa: arrival_seq) : time -> SchedState M -> Prop :=
| ZeroStep : SchedRun aa 0 InitSchedState
| NextStep : forall n s1 s2, SchedRun aa n s1 ->
                       let e := aa n in       
                       SchedOuterStep s1 s2 n e ->
                       SchedRun aa (S n) s2.


(**********************************************************************)

Section Refinement.
(* REFINEMENT *)
(* Require Import MSetGenTree. NOT YET *)

(* filtered lists.
   a list of A is filtered by a condition P that depends on an object of 
  type B and a function that maps A to B *)
Inductive F_list (A B: Type) (P: (A -> B) -> B -> A -> Prop) 
                  (f: A -> B) (m: B) :=
| F_nil
| F_cons : forall (x: A) (ls: F_list A B P f m),
                  P f m x -> F_list A B P f m.

(* homogeneous job_data lists.
   c is the core; the condition requires that all the jobs in the list
   belong to the same core and to the same task.
   we can take them to be ordered by arrival (equivalently, by deadline, 
   since they are all jobs from the same task). 
 *)
Definition H_list (c: nat) (m: task_type) :=
  F_list job_data (task_type * nat)
         (fun f y x => fst (f x) = fst y /\ snd (f x) = snd y)
         (fun x => (task (event x), core x)) (m, c). 

(* P is a predicate that defines a subset on A (used as filter), 
   K is a function that produces a type depending on A (typing the nodes),
   M defines a measure on A *)
Inductive F_tree (A: Type) (K: A -> Type) (M: A -> nat)
                  (P: set A) : Type := 
| F_leaf  
| F_node : forall (m: A),
    ins P m -> K m -> 
    let P1 := fun x => ins P x /\ M x < M m in
    let P2 := fun x => ins P x /\ M x > M m in
    forall (t1: F_tree A K M P1) (t2: F_tree A K M P2),
    F_tree A K M P.    

(* run-queue as tree of lists.
   F_tree of H_lists of a core (each node depends on a task) *)
Definition RQ_tree (T: set task_type) (c: nat) : Type :=
  F_tree task_type (H_list c) task_priority T.

(* multi-core run-queue as tree of run-queues.
   F_tree of RQ_trees (each node depends on a core) *)
Definition MCRQ_tree (C: set nat)
                      (T: set task_type) : Type :=
  F_tree nat (RQ_tree T) (fun x => x) C.

(* every multi-core run-queue list *)
Lemma refinement (C: set nat) (T: set task_type) (w: MCRQ_tree C T) :
  h_queues C T.
  unfold h_queues.
  unfold MCRQ_tree in w.
  
  induction w.
  intros.
  eexists nil; eauto.

  unfold RQ_tree in k.

  induction k.
  intros n H m0 H0.

  assert (sum (n = m) (sum (n < m) (n > m))) as K1.
  admit.

  destruct K1.
  inversion e; subst. clear H1.
  eexists nil; eauto.

  destruct s.
  assert (P1 n) as K1.
  subst P1.
  simpl.
  intuition.
  specialize (IHw1 n K1 m0 H0).
  exact IHw1.

  assert (P2 n) as K2.
  subst P2.
  simpl.
  intuition.
  specialize (IHw2 n K2 m0 H0).
  exact IHw2.
Admitted.


Definition InitSchedState' := {|
  is_core := Is_core;
  is_task := Is_task;

  arrival_queue := nil ;
    
  run_queues := refinement Is_core Is_task (F_leaf _ _ _ _);

  active_queue := job_queue_nil Is_core ;
  start_queue := job_queue_nil Is_task ;  
  |}. 

End Refinement.

(** weaker version *)
(*
Inductive F_list (A B: Type) (P: A -> A -> Prop) (f: B -> A) (m: A) :=
| F_nil
| F_cons : forall (x: A) (y: B) (ls: F_list A B P f m),
                  P x (f y) -> F_list A B P f m.

Definition H_list (m: task_type) :=
  F_list task_type job_data eq (fun x => task (event x)) m. 

Inductive F_tree (A: Type) (P: A -> Prop) (K: A -> Type) : Type := 
| F_leaf  
| F_node : forall (t1 t2: F_tree A P K) (m: A),
                  P m -> K m -> F_tree A P K.    

Definition T_tree (T: task_type -> Prop) (K: task_type -> Type) : Type :=  
 F_tree task_type T K.

Definition C_tree (C: nat -> Prop) (K: nat -> Type) : Type :=
  F_tree nat C K.

Definition RQ_tree (T: task_type -> Prop) : Type :=
  T_tree T H_list.

Definition MCRQ_tree (C: nat -> Prop) (T: task_type -> Prop) : Type :=
  C_tree C (fun _ => RQ_tree T).
*)

(*
Inductive F_list (A: Type) (P: A -> Prop) :=
| F_nil
| F_cons : forall (x: A) (ls: F_list A P), P x -> F_list A P.

Definition H_list (A B: Type) (f: A -> B) (m: B) :=
  F_list A (fun x => f x = m). 

Definition T_list (m: task_type) :=
  H_list job_data task_type (fun x => task (event x)) m. 

Definition T_list' (m: task_type) :=
  F_list job_data (fun x => task (event x) = m). 

Inductive T_tree' (T: task_type -> Prop) : Type := 
| T_leaf
| T_node : forall (t1 t2: T_tree' T) (m: task_type),
                  T m -> T_list m -> T_tree' T.    

Inductive F_tree (A: Type) (P: A -> Prop)
                  (K: forall m: A, P m -> Type) : Type := 
| F_leaf  
| F_node : forall (t1 t2: F_tree A P K) (m: A) (g: P m),
                  K m g -> F_tree A P K.    

Definition T_tree (T: task_type -> Prop) : Type :=  
 F_tree task_type T ().

Inductive H_queues (C: nat -> Prop) (T: task_type -> Prop) : Type :=
| nil
|     

  
  forall n: nat, C n -> forall m: task_type, T m ->
    sig (@Forall job_data (fun x => task (event x) = m)).

Definition job_queue (A: Type) (P: A -> Prop) : Type :=
  forall n: A, P n -> option job_data.
*)
