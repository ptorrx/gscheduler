Require Import Nat.
Require Import PeanoNat. 
Require Import List.
Require Import Specif.

(* only for some notation and simplifications *)
From mathcomp Require Import ssreflect seq ssrnat ssrbool.

Import ListNotations.

(** auxiliary functions *)

Fixpoint inList (ls: list nat) (n: nat) : bool :=
  match ls with
  | nil => false
  | x :: xs => match (Nat.eq_dec x n) with
               | left _ => true
               | _ => inList xs n end end.

(* quick sort *)
Fixpoint qsort {A} (f: A -> A -> bool) (ls: list A) : list A :=
  match ls with
  | nil => nil
  | x :: xs => let ys := qsort f xs in 
               let xs1 := filter (fun y => Bool.eqb (f x y) true) ys in
               let xs2 := filter (fun y => Bool.eqb (f x y) false) ys in
               xs1 ++ (x :: xs2) end.

(** Prosa-style definitions *) 

Definition job_id := nat.
Definition time := nat.
Definition arrival_seq := time -> list job_id.

Variable cost : job_id -> nat.

Variable deadline : job_id -> time.

Variable arrival : forall (arr_seq: arrival_seq), job_id -> time.

Parameter cost_ok : forall j: job_id, cost j > 0.

Parameter deadline_ok : forall j: job_id, cost j <= deadline j.

Definition abs_deadline (arr_seq: arrival_seq) (j: job_id) := 
  arrival arr_seq j + deadline j.
  
(* like ProcessorState in Prosa, extended with list of present jobs *)
Record State := ST { scheduled : option job_id ;
                      service : job_id -> nat ;
                      present : list job_id
                    }.                 
  
Definition pending (serv: job_id -> nat) (j: job_id) : bool :=
  if ltb (serv j) (cost j) then true else false.

Definition update_serv (serv: job_id -> nat)
                        (exj: option job_id) : job_id -> nat :=
  fun x => match exj with
           | Some j => if (Nat.eqb x j) then serv x + 1 else serv x
           | _ => serv x end.  

Definition edf_order (arr_seq: arrival_seq) (j1 j2: job_id) : bool :=
  ltb (abs_deadline arr_seq j1) (abs_deadline arr_seq j2). 

Definition edf_ordered (arr_seq: arrival_seq)
           (ls: list job_id) : list job_id :=
  qsort (edf_order arr_seq) ls.

Definition edf_max (arr_seq: arrival_seq)
           (ls: list job_id) : option job_id :=
  hd_error (edf_ordered arr_seq ls).

Definition init_state : State := ST None (fun _ => 0) nil.

Definition state_update (arr_seq: arrival_seq) (t: time) (st: State) :
  State :=
  let arvs := arr_seq t
  in let serv := service st
  in let exj := scheduled st                          
  in let nserv := update_serv serv exj
  in let npres' := arvs ++ present st
  in let npres := filter (pending nserv) npres'
  in let nexj := edf_max arr_seq npres
  in ST nexj nserv npres.

(** Various alternatives to define the scheduler and prove its
    correctness wrt to a notion of correctness for EDF *)

(* EDF scheduler (directly defined as a function) *)
Fixpoint Sched (arr_seq: arrival_seq) (t: time) : State :=
  match t with
  | 0 => init_state
  | S n => let st := Sched arr_seq n
           in state_update arr_seq n st end.                           

(* EDF scheduling relation *)
Inductive SchedRel (arr_seq: arrival_seq) : time -> State -> Prop :=
  | Sched_0 : SchedRel arr_seq 0 init_state 
  | Sched_S : forall n st, SchedRel arr_seq n st ->
    let st := Sched arr_seq n                           
    in SchedRel arr_seq (S n) (state_update arr_seq n st).

Definition SchedFun (arr_seq: time -> list job_id) (t: time) : Set
   := sig (fun st => SchedRel arr_seq t st).

(* EDF scheduling derived from the relation *)
Definition SchedFun_proj1 (arr_seq: arrival_seq) (t: time)
           (x: SchedFun arr_seq t) : State := proj1_sig x.

Fixpoint arrived_before (arr_seq: arrival_seq) (t: time) :
  list job_id :=
  match t with
  | 0 => nil
  | S n => (arr_seq n) ++ arrived_before arr_seq n end.         

(* job ids in the prefixes are unique, and the associated arrival time
   is consistent with the arrival sequence *)
Definition arr_seq_OK (arr_seq: arrival_seq) : Prop :=
  forall t, let ls0 := arrived_before arr_seq t
            in let ls1 := arr_seq t
            in let ls := ls0 ++ ls1                      
            in length ls = length (nodup Nat.eq_dec ls)
               /\ (forall j: job_id, arrival arr_seq j = t <-> inList ls1 j).                          
(* Pointwise correctness property (in this version, incompatible with NP) *)
Definition EDF_correct (arr_seq: arrival_seq) (t: time)
           (st: State) : Prop := forall j: job_id,
                  let arvs := arrived_before arr_seq t in
                  inList arvs j ->
                  pending (service st) j ->
                  let exj := scheduled st in 
                  exists j': job_id, exj = Some j'
                     /\ inList arvs j            
                     /\ pending (service st) j'
                     /\ abs_deadline arr_seq j' <= abs_deadline arr_seq j.
  
(* EDF scheduler specification *)
Lemma SchedSpec (arr_seq: arrival_seq) (K: arr_seq_OK arr_seq) :
  forall t: time, sig (fun st : State => EDF_correct arr_seq t st).
  unfold EDF_correct.
  induction t.
  econstructor 1 with (x:=init_state).
  simpl.
  intros; congruence.

  destruct IHt as [st0 IH].
  econstructor 1 with (x:=state_update arr_seq t st0).
  simpl.
  intros.

  assert (inList (arr_seq t) j \/ inList (arrived_before arr_seq t) j) as A0.
  admit.

  remember ([seq x <- arr_seq t ++ present st0
            | pending (update_serv (service st0) (scheduled st0)) x]) as ls0.
  destruct ls0.
  admit.
  
  assert (exists j1, edf_max arr_seq (j0 :: ls0) = Some j1) as A1.
  admit.
  destruct A1 as [j1 A1].
  
  econstructor 1 with (x:=j1).
  constructor; eauto.
  constructor; eauto.
  constructor.
  admit.
  admit.
Admitted.

(* EDF scheduler derived from the specification *)
Definition SchedSpec_proj1 (arr_seq: arrival_seq)
           (K: arr_seq_OK arr_seq) (t: time) : State :=
  proj1_sig (SchedSpec arr_seq K t). 

(* Correctness of the EDF scheduler (directly defined as a function) *)
Lemma SchedCorrect (arr_seq: arrival_seq) (K: arr_seq_OK arr_seq) :
  forall (t: time) (st : State),
         st = Sched arr_seq t ->
         EDF_correct arr_seq t st.
Admitted.

(* Correctness of the EDF scheduling relation  *)
Lemma SchedRelCorrect (arr_seq: arrival_seq) (K: arr_seq_OK arr_seq) :
  forall (t: time) (st : State),
         SchedRel arr_seq t st ->
         EDF_correct arr_seq t st.
Admitted.

(* Prosa EDF compliance property; also incompatible with NP. Local,
   but not pointwise (it applies to the schedule, not just to a state)
   *)
Definition Prosa_EDF_at (arr_seq: arrival_seq) (t: time)
           (sched: time -> State) :=
  forall (j: job_id),
      scheduled (sched t) = Some j ->
      forall (t': time) (j': job_id),
        t <= t' ->
        scheduled (sched t') = Some j' ->
        arrival arr_seq j' <= t ->
        abs_deadline arr_seq j <= abs_deadline arr_seq j'.

(* EDF-compliance of the scheduler (directly defined as a function) *)
Lemma Prosa_SchedCorrect (arr_seq: arrival_seq) (K: arr_seq_OK arr_seq) :
  forall (t: time), Prosa_EDF_at arr_seq t (Sched arr_seq).
Admitted.

(* Pointwise correctness implies Prosa-style complieance *)
Lemma Correct2Compliant (arr_seq: arrival_seq) (K: arr_seq_OK arr_seq) :
  forall (t: time) (st : State) (sched: time -> State),
    (forall st: State, EDF_correct arr_seq t st) ->
    Prosa_EDF_at arr_seq t sched.
  unfold EDF_correct.
  unfold Prosa_EDF_at.
  intros.
  specialize (H (sched t) j').

  assert (inList (arrived_before arr_seq t) j') as A0.
  admit. (* from H3 *)

  assert (pending (service (sched t)) j') as A1.
  admit. (* from H2? *)

  specialize (H A0 A1).
  destruct H as [j1 H].
  destruct H as [A2 H].
  rewrite A2 in H0.
  destruct H as [A3 H].
  destruct H.
  inversion H0; subst; auto.
Admitted.    
