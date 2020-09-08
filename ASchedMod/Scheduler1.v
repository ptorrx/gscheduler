Require Import List.

Definition time : Type := nat.

Record task_type : Type := {
  period : nat ;
  rel_deadline : nat ;
  cost : nat ;
  }.

Record job : Type := {
  id : nat ;
  task : task_type ;
  arrival : time ;
  }.

Definition arrival_seq : Type := time -> job.

(* job extended with mutable info *)
Record job_data : Type := {
  event : job ;
  release : time ;
  service : nat ;
  core : nat ;
  }.

Definition h_queues (C: nat -> Prop) (T: task_type -> Prop) : Type := 
  forall n: nat, C n -> forall m: task_type, T m ->
    sig (@Forall job_data (fun x => task (event x) = m /\ core x = n)).

(* Require Import MSetGenTree. *)

(* a list of A is filtered by a condition P that depends on an object of 
  type B and a function that maps A to B *)
Inductive F_list (A B: Type) (P: (A -> B) -> B -> A -> Prop) 
                  (f: A -> B) (m: B) :=
| F_nil
| F_cons : forall (x: A) (ls: F_list A B P f m),
                  P f m x -> F_list A B P f m.

(* c is the core; the condition requires that all the jobs in the list
   belong to the same core and to the same task *)
Definition H_list (c: nat) (m: task_type) :=
  F_list job_data (task_type * nat)
         (fun f y x => fst (f x) = fst y /\ snd (f x) = snd y)
         (fun x => (task (event x), core x)) (m, c). 

(* P is a predicate that defines a subset on A (used as filter), 
   K is a function that produces a type depending on A (typing the nodes) *)
Inductive F_tree (A: Type) (P: A -> Prop) (K: A -> Type) : Type := 
| F_leaf  
| F_node : forall (t1 t2: F_tree A P K) (m: A),
                  P m -> K m -> F_tree A P K.    

(* F_tree of H_lists of a core (each node depends on a task) *)
Definition RQ_tree (T: task_type -> Prop) (c: nat) : Type :=
  F_tree task_type T (H_list c).

(* F_tree of RQ_trees (each node depends on a core) *)
Definition MCRQ_tree (C: nat -> Prop)
                      (T: task_type -> Prop) : Type :=
  F_tree nat C (RQ_tree T).



(** weaker version *)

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


Record SchedState : Type := {
  is_core : nat -> Prop ;
  is_task : task_type -> Prop ;

  run_queues : h_queues is_core is_task ;
  active_queue : job_queue nat is_core ;
  start_queue : job_queue task_type is_task ;
  }.


Definition SchedStep (s: SchedState) (t: time) (e: option job) : SchedState.
Admitted.

Variable Is_core : nat -> Prop.
Variable Is_task : task_type -> Prop.

Definition FinalSchedState := {|
  is_core := Is_core;
  is_task := Is_task;
  
  |}. 

Definition InitSchedState := {|
  is_core := Is_core;
  is_task := Is_task;
  
  |}.

Definition SchedRun (aa: arrival_seq) : Prop.
Admitted.

