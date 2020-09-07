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

Record job_data : Type := {
  event : job ;
  release : time ;
  service : nat ;
  }.

Definition prior_queues (C: nat -> Prop) (T: task_type -> Prop) : Type := 
  forall n: nat, C n -> forall m: task_type, T m ->
    sig (@Forall job_data (fun x => task (event x) = m)).

Definition job_queue (A: Type) (P: A -> Prop) : Type :=
  forall n: A, P n -> option job_data.

Record SchedState : Type := {
  is_core : nat -> Prop ;
  is_task : task_type -> Prop ;

  run_queues : prior_queues is_core is_task ;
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

