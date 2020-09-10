Require Import List.

Definition time : Type := nat.
Definition instant : Type := time.
Definition duration : Type := time.

Record task_type : Type := {
  priority : nat ; (* works as id, each task has a different one *)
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
  }.

(* Prosa-style arrival sequence *)
Definition arrival_seq : Type := time -> job.

(* job extended with mutable info *)
Record job_data : Type := {
  event : job ;
  release : option instant ;  (* None: not yet released
                                 Some: last release/unblocking *)
  service : duration ; (* service still needed *)
  core : nat ;
  }.

Definition h_queues (C: nat -> Prop) (T: task_type -> Prop) : Type := 
  forall n: nat, C n -> forall m: task_type, T m ->
    sig (@Forall job_data (fun x => task (event x) = m /\ core x = n)).

Definition job_queue {A: Type} (P: A -> Prop) : Type :=
  forall n: A, P n -> option job_data.

Record SchedState : Type := {
  is_core : nat -> Prop ;
  is_task : task_type -> Prop ;

  arrival_queue : list job_data ;
  
  run_queues : h_queues is_core is_task ;
  active_queue : job_queue is_core ;
  start_queue : job_queue is_task ;
  }.

Lemma h_queues_nil (C: nat -> Prop) (T: task_type -> Prop) : h_queues C T.
  unfold h_queues.
  intros.
  eexists nil.
  eauto.
Defined.

Lemma job_queue_nil {A: Type} (P: A -> Prop) : job_queue P.
  unfold job_queue.
  intros.
  exact None.
Defined.

(*********************************************************************)

(* TODO (the actual DSL): scheduling step, corresponding to an atomic 
    instruction carried out by the scheduler, given a timer value and 
    an optional arriving job.
 *)
Definition SchedStep (s: SchedState) (t: time) (e: option job) : SchedState.
Admitted.

Variable Is_core : nat -> Prop.
Variable Is_task : task_type -> Prop.

Definition InitSchedState := {|
  is_core := Is_core;
  is_task := Is_task;

  arrival_queue := nil ;
  
  run_queues := h_queues_nil Is_core Is_task ;

  active_queue := job_queue_nil Is_core ;
  start_queue := job_queue_nil Is_task ;  
  |}. 

(* the scheduler state at time t, starting from the initial state, given 
   the Prosa-style arrival sequence *)
Fixpoint SchedRun (aa: arrival_seq) (t: time) : SchedState.
Admitted.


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
                  (P: A -> Prop) : Type := 
| F_leaf  
| F_node : forall (m: A),
    P m -> K m -> 
    let P1 := fun x => P x /\ M x < M m in
    let P2 := fun x => P x /\ M x > M m in
    forall (t1: F_tree A K M P1) (t2: F_tree A K M P2),
    F_tree A K M P.    

(* run-queue as tree of lists.
   F_tree of H_lists of a core (each node depends on a task) *)
Definition RQ_tree (T: task_type -> Prop) (c: nat) : Type :=
  F_tree task_type (H_list c) priority T.

(* multi-core run-queue as tree of run-queues.
   F_tree of RQ_trees (each node depends on a core) *)
Definition MCRQ_tree (C: nat -> Prop)
                      (T: task_type -> Prop) : Type :=
  F_tree nat (RQ_tree T) (fun x => x) C.

(* every multi-core run-queue list *)
Lemma refinement (C: nat -> Prop) (T: task_type -> Prop) (w: MCRQ_tree C T) :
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
