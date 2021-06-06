Require Import Nat.
Require Import PeanoNat. 
Require Import List.
Require Import Specif.

Require Import Psatz.
Require Import Omega.
Require Import Lia.

(* only for some notation and simplifications *)
From mathcomp Require Import ssreflect (* seq *) ssrbool.

Import ListNotations.

(*************** Generic auxiliary functions ******************)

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


(*************** Generic auxiliary lemmas *********************)

Lemma inList_split (ls1 ls2: list nat) (x: nat) :
  inList (ls1 ++ ls2) x -> inList ls1 x \/ inList ls2 x.
  remember (ls1 ++ ls2) as ls.
  revert ls1 ls2 Heqls.
  induction ls.
  simpl; intros; congruence.

  simpl; simpl in *; intros.
  destruct (Nat.eq_dec a x).
  subst.
  destruct ls1.
  simpl in *.
  subst.
  right; simpl.
  destruct (Nat.eq_dec x x); auto. 
  inversion Heqls; subst.
  left; simpl.
  destruct (Nat.eq_dec n n); auto.
  destruct ls1.
  simpl in *.
  subst.
  right; simpl.
  destruct (Nat.eq_dec a x); auto. 
  inversion Heqls; subst.
  specialize (IHls ls1 ls2 eq_refl H).
  destruct IHls.
  left; simpl.
  destruct (Nat.eq_dec n0 x); auto. 
  right; auto.
Qed.  

Lemma nil_split {A} (ls1 ls2: list A) :
  nil = ls1 ++ ls2 -> ls1 = nil /\ ls2 = nil.
  destruct ls1.
  simpl; auto.
  simpl.
  intros.
  congruence.
Qed.

Require Import Bool.

Lemma inList_refl (ls: list nat) (x: nat) :
  (inList ls x = true) <-> In x ls.
  induction ls.
  simpl; auto.
  econstructor; auto.
  destruct IHls.
  econstructor; simpl.
  destruct (Nat.eq_dec a x).
  subst; auto.
  intros.
  intuition.
  intros.
  destruct H1.
  subst.
  destruct (Nat.eq_dec x x); auto.
  destruct (Nat.eq_dec a x); auto.
Qed.  
  

Lemma inList_splitb (ls1 ls2: list nat) (x: nat) :
  inList (ls1 ++ ls2) x = orb (inList ls1 x) (inList ls2 x).
  remember (ls1 ++ ls2) as ls.
  revert ls1 ls2 Heqls.
  induction ls.
  simpl.
  intros.
  eapply nil_split in Heqls.
  destruct Heqls.
  subst.
  simpl; auto.

  simpl.
  intros.
  destruct ls1.
  simpl in Heqls.
  inversion Heqls; subst.
  simpl; auto.
  simpl in Heqls.
  inversion Heqls; subst.
  simpl.
  destruct (Nat.eq_dec n x); auto.
Qed.  

Lemma filter_ok1 (P: nat -> bool) (ls0 ls1: list nat) (x: nat) :
  ls1 = filter P ls0 -> 
  inList ls1 x -> P x.
  generalize ls1.
  induction ls0.
  simpl; intros.
  subst; simpl in H0; intuition.

  simpl; intros.
  remember (P a) as k1.
  destruct k1.
  rewrite H in H0.
  simpl in H0.
  destruct (Nat.eq_dec a x).
  subst; intuition.
  eapply IHls0; eauto.
  eapply IHls0; eauto.
Qed.

Lemma filter_ok2 (P: nat -> bool) (ls0 ls1: list nat) (x: nat) :
  ls1 = filter P ls0 -> 
  inList ls1 x -> inList ls0 x.
  revert x ls1.
  induction ls0.
  simpl; intros.
  subst; simpl in *.
  auto.
  simpl; intros.
  destruct (Nat.eq_dec a x); auto.
  specialize (IHls0 x (filter P ls0) eq_refl).

  assert (inList (filter P ls0) x) as k0.
  { destruct (P a).
    destruct ls1.
    congruence.
    inversion H; subst; clear H.
    simpl in H0.
    destruct (Nat.eq_dec a x).
    congruence.
    auto.
    subst; auto.
  }

  specialize (IHls0 k0); auto.
Qed.  

Lemma inList_simpl1 (ls1 ls2: list nat) (x: nat) :
  inList (ls1 ++ x :: ls2) x = true.
  induction ls1.
  simpl; auto.
  destruct (Nat.eq_dec x x); auto.
  simpl.
  destruct (Nat.eq_dec a x); simpl; auto.
Qed.  

Lemma inList_simpl2 (ls1 ls2: list nat) (x y: nat) :
  x <> y ->   
  inList (ls1 ++ x :: ls2) y = inList (ls1 ++ ls2) y.
  induction ls1.
  simpl; intros.
  destruct (Nat.eq_dec x y); auto.
  congruence.
  simpl.
  destruct (Nat.eq_dec a y); simpl; auto.
Qed.  
  
Lemma filter_partition (P: nat -> bool) (xs: list nat) (x: nat) :
      inList xs x = inList (filter (fun y : nat => eqb (P y) true) xs ++
                          filter (fun y : nat => eqb (P y) false) xs) x.
  induction xs.
  simpl; auto.
  simpl.
  destruct (P a); simpl.
  rewrite <- IHxs; auto.

  destruct (Nat.eq_dec a x).
  subst; simpl.
  rewrite inList_simpl1; auto.
  rewrite inList_simpl2; auto.
Qed.  

Lemma qsort_mset_presv (f: nat -> nat -> bool) (ls: list nat) (x: nat) :
  inList (qsort f ls) x = inList ls x.        
  induction ls.
  simpl; auto.
  simpl.
  rewrite <- IHls.
  generalize (qsort f ls) as xs; intro; clear IHls.

  rewrite inList_splitb.
  
  destruct (Nat.eq_dec a x).
  subst; simpl.
  destruct (Nat.eq_dec x x); auto. 
  intuition.
  simpl.
  destruct (Nat.eq_dec a x).
  subst; simpl; auto.
  congruence.

  rewrite <- inList_splitb.
  rewrite <- filter_partition; auto.
Qed.  

Lemma nnil_simpl1 {A} (ls1 ls2: list A) (x: A) : nil <> (ls1 ++ x :: ls2). 
  destruct ls1.
  simpl; congruence.
  simpl.
  congruence.
Qed.

Lemma hd_error_prefix_simpl (ls1 ls2: list nat) (x y: nat) :
  hd_error (ls1 ++ x :: ls2) = Some y ->
  Some y = hd_error ls1 \/ y = x.
  induction ls1; simpl; auto.
  intros; intuition.
  inversion H; subst; auto.
Qed.  

Lemma qsort_nnil_presv {A} (f: A -> A -> bool) (ls: list A) (x: A) :
  ~ nil = qsort f (x :: ls).
  simpl.
  eapply nnil_simpl1.
Qed.  

Lemma zero_length (ls: list nat): 0 = length ls -> ls = nil.
  destruct ls; auto.
  simpl; intros; congruence.
Qed.  
  
Lemma qsort_ok (f: nat -> nat -> bool) (ls: list nat) (x0 x1: nat) :
  hd_error (qsort f ls) = Some x0 -> inList ls x1 -> f x1 x0 \/ x0 = x1.
  remember (length ls) as n.
  revert x0 x1.
  revert Heqn.
  revert ls.
  induction n. 
  simpl; intros.
  eapply zero_length in Heqn.
  subst; auto.

  simpl; destruct ls.
  simpl; intro; congruence.

  intros.
  simpl in Heqn.
  assert (n = length ls) as k0.
  omega.
  clear Heqn.
  
  specialize (IHn ls k0 x0 x1).

  simpl in H.
  simpl in H0.
  
  revert H IHn.
  remember (qsort f ls) as qs.
  simpl; intros.

  destruct (Nat.eq_dec n0 x1); simpl.
  revert Heqqs.
  subst; intro.

  eapply hd_error_prefix_simpl in H.
  destruct H; auto.

  assert (inList (filter (fun y : nat => eqb (f x1 y) true) qs) x0 ) as k1.
  admit.

  eapply filter_ok1 with (P:= (fun y : nat => eqb (f x1 y) true)) in k1; eauto.
  left.
  admit.

  assert (hd_error qs = Some x0) as k2.
  admit.
  specialize (IHn k2 H0); auto.
Admitted.  
  
  
(******************* Prosa-style definitions **********************) 

Definition job_id := nat.
Definition time := nat.
Definition arrival_seq := time -> list job_id.

Variable cost : job_id -> nat.

Variable deadline : job_id -> time.

Variable arrival : forall (arr_seq: arrival_seq), job_id -> time.

Definition abs_deadline (arr_seq: arrival_seq) (j: job_id) := 
  arrival arr_seq j + deadline j.


(*************** Scheduler state and EDF ordering *******************)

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

(* Eval compute in (qsort ltb [7; 10; 8; 2; 1; 4; 2; 0; 7; 5]). *)

(*************** Consistency requirements ***************************)

Parameter cost_ok : forall j: job_id, cost j > 0.

Parameter deadline_ok : forall j: job_id, cost j <= deadline j.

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


(*************** Scheduler definition *****************************)

(** Various alternatives to define the scheduler and prove its
    correctness wrt to a notion of correctness for EDF *)

(* EDF scheduler (directly defined as a function) *)
Fixpoint Sched (arr_seq: arrival_seq) (t: time) : State :=
  match t with
  | 0 => init_state
  | S n => let st := Sched arr_seq n
           in state_update arr_seq n st end.                           


(*************** Some alternatives *****************************)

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


(*************** Main properties **************************************)

(* Pointwise correctness property (in this version, incompatible with NP) *)
Definition EDF_correct (arr_seq: arrival_seq) 
           (st: State) : Prop := forall j: job_id,
                  inList (present st) j ->   
                  let exj := scheduled st in 
                  exists j': job_id, exj = Some j'
                     /\ inList (present st) j'                           
                     /\ abs_deadline arr_seq j' <= abs_deadline arr_seq j.

(* Prosa EDF compliance property; also incompatible with NP. Local,
   but not pointwise (it applies to the schedule, not just to a state)
   *)
Definition Prosa_EDF_at (arr_seq: arrival_seq) (t: time)
           (sched: time -> State) :=
  forall (j: job_id),
      scheduled (sched (S t)) = Some j ->
      forall (t': time) (j': job_id),
        t <= t' ->
        scheduled (sched (S t')) = Some j' ->
        arrival arr_seq j' <= t ->
        abs_deadline arr_seq j <= abs_deadline arr_seq j'.


(************** Domain-specific lemmas ***************************)

(* for SchedCorrect *)

Lemma max_exists (arr_seq: arrival_seq)
      (j0: job_id) (ls: list job_id) :
  exists j1, edf_max arr_seq (j0 :: ls) = Some j1.
  unfold edf_max.
  unfold edf_ordered.

  remember (qsort (edf_order arr_seq) (j0 :: ls)) as ws.
  destruct ws.
  assert (~ [] = qsort (edf_order arr_seq) (j0 :: ls)) as k0. 
  eapply qsort_nnil_presv; eauto.
  congruence.
  simpl.
  eexists j; auto.
Qed.
  
Lemma max_in_list (arr_seq: arrival_seq)
      (ls: list job_id) (j: job_id) :
  edf_max arr_seq ls = Some j -> inList ls j.
  unfold edf_max.
  unfold edf_ordered.

  intros.
  remember (qsort (edf_order arr_seq) ls) as ws.
  
  assert (inList ws j) as k1.
  destruct ws.
  simpl in H.
  congruence.

  simpl in H.
  inversion H; subst.
  simpl.
  destruct (Nat.eq_dec j j); auto. 
  
  rewrite <- (qsort_mset_presv (edf_order arr_seq)).
  subst; auto.
Qed.

Lemma max_is_max (arr_seq: arrival_seq) (ls: list job_id) (j0 j1: job_id) :
  edf_max arr_seq ls = Some j0 -> inList ls j1 ->
  abs_deadline arr_seq j0 <= abs_deadline arr_seq j1.
  unfold edf_max.
  unfold edf_ordered.
  unfold edf_order.
  intros.

  assert (abs_deadline arr_seq j0 <? abs_deadline arr_seq j1 \/ j0 = j1) as k0. 
  eapply qsort_ok in H.
  instantiate (1:=j1) in H.
  auto.
  auto.
  intuition.
  unfold ltb in H1.
  eapply leb_complete in H1.
  omega.
  subst; auto.
Qed.  
  
 
(* for Correct2Compliant *)

Lemma arr_seq_ok_lemma (arr_seq: arrival_seq) (X: arr_seq_OK arr_seq)
      (j: job_id) (t: time) : arrival arr_seq j <> t ->
                              ~ inList (arr_seq t) j.
  intuition.
  unfold arr_seq_OK in X.
  specialize (X t).
  destruct X.
  specialize (H2 j).
  intuition.
Qed.  

Lemma present_step_presv (arr_seq: arrival_seq) (X: arr_seq_OK arr_seq)
        (j: job_id) (t: time) (sched : time -> State) :
        sched = Sched arr_seq ->
        arrival arr_seq j < t -> 
        inList (present (sched (S t))) j -> 
        inList (present (sched t)) j.
  intro.
  rewrite H.
  simpl.
  intros.
  assert (arrival arr_seq j <> t) as k0.
  omega.
  assert (~ inList (arr_seq t) j) as k1.
  eapply arr_seq_ok_lemma; eauto.

  rewrite filter_app in H1.
  eapply inList_split in H1.
  destruct H1.
  
  assert (inList (arr_seq t) j) as k2.
  eapply filter_ok2; eauto.
  congruence.

  assert (inList (present (Sched arr_seq t)) j) as k2.
  eapply filter_ok2; eauto.
  auto.
Qed.
 
Lemma present_in_btwn (arr_seq: arrival_seq) (X: arr_seq_OK arr_seq)
      (t0 t1: time) (j: job_id) (sched: time -> State) :
               sched = Sched arr_seq ->  
               t0 <= t1 ->
               arrival arr_seq j <= t0 ->            
               inList (present (sched (S t1))) j ->
               inList (present (sched (S t0))) j.
  intros.
  revert H0 H1 H2. 
  remember (t1 - t0) as d.
  revert Heqd.
  revert t0 t1.
  induction d.

  intros.
  assert (t0 = t1) as k1.
  omega.
  subst; auto.

  simpl; intros.  
  specialize (IHd (S t0) t1).
  assert (d = t1 - S t0) as k2.
  omega.
  assert (S t0 <= t1) as k3.
  omega.
  remember (arrival arr_seq j) as t.
  assert (t <= S t0) as k4.
  omega.
  specialize (IHd k2 k3 k4 H2).
  eapply present_step_presv; eauto.
  subst.
  omega.
Qed.
  
Lemma present_if_sched (arr_seq: arrival_seq)
      (t: time) (j: job_id) (st: State) :
               st = Sched arr_seq t ->    
               scheduled st = Some j ->
               inList (present st) j.
  destruct t; simpl.
  unfold init_state; simpl; intros.
  destruct st; inversion H; subst; simpl in *; simpl.
  congruence.

  unfold state_update.
  intros.
  destruct st; inversion H; subst; clear H; simpl in *; simpl.
  eapply max_in_list; eauto.
Qed.  
  
Lemma present_bf_sched (arr_seq: arrival_seq) (X: arr_seq_OK arr_seq)
      (t0 t1: time) (j: job_id) (sched: time -> State) :
               sched = Sched arr_seq ->  
               t0 <= t1 ->
               arrival arr_seq j <= t0 ->            
               scheduled (sched (S t1)) = Some j ->
               inList (present (sched (S t0))) j.
  intros.
  eapply present_if_sched in H2.
  eapply present_in_btwn; eauto.
  rewrite H; auto.
Qed.  

(* not used *)

Lemma present_is_pending0 (arr_seq: arrival_seq)
      (t: time) (j: job_id) (st: State) :
      st = Sched arr_seq t ->  
      inList (present st) j ->
      pending (service st) j.
  destruct t; simpl.
  unfold init_state; simpl.
  intros.
  destruct st; inversion H; subst; clear H; simpl in *; simpl.
  intuition.
  unfold state_update.
  intros.
  eapply filter_ok1; eauto.
  instantiate (1:= (arr_seq t ++ present (Sched arr_seq t))).
  destruct st.
  inversion H; subst; clear H; simpl in *; simpl.
  auto.
Qed.  
  
Lemma present_is_pending (arr_seq: arrival_seq)
      (t: time) (j: job_id) (sched: time -> State) :
      sched = Sched arr_seq ->  
      inList (present (sched t)) j ->
      pending (service (sched t)) j.
  intros.
  eapply present_is_pending0; eauto.
  rewrite H; auto.
Qed.  


(************** Main lemmas ******************************************)

(* Correctness of the EDF scheduler (directly defined as a function) *)
Lemma SchedCorrect (arr_seq: arrival_seq) (K: arr_seq_OK arr_seq) :
  forall (t: time) (st : State),
         st = Sched arr_seq t ->
         EDF_correct arr_seq st.
  destruct t; unfold EDF_correct.
  simpl; unfold init_state.
  simpl; intros.
  inversion H; subst.
  simpl; simpl in *.
  congruence.

  intros.
  simpl in H.
  unfold state_update in H.
  simpl in H.
  destruct st.
  inversion H; subst.
  simpl; simpl in *.
  clear H.

  remember (update_serv (service (Sched arr_seq t))
                  (scheduled (Sched arr_seq t))) as f1.

  remember (filter (pending f1)
                   (arr_seq t ++ present (Sched arr_seq t))) as ls.

  destruct ls.
  simpl in H0; congruence.

  assert (exists j1, edf_max arr_seq (j0 :: ls) = Some j1) as A1.
  eapply max_exists. 

  destruct A1 as [j1 A1].
  
  econstructor 1 with (x:=j1).
  constructor; eauto.
  constructor; eauto.
  eapply max_in_list; eauto.
  eapply max_is_max; eauto.
Qed.
  

(* Pointwise correctness implies Prosa-style complieance *)
Lemma Correct2Compliant (arr_seq: arrival_seq) (K: arr_seq_OK arr_seq) :
  forall (t: time) (sched: time -> State)
          (E: sched = Sched arr_seq),
    (forall st: State, st = sched (S t) -> EDF_correct arr_seq st) ->
    Prosa_EDF_at arr_seq t sched.
  unfold EDF_correct.
  unfold Prosa_EDF_at.
  intros.
  specialize (H (sched (S t)) eq_refl j').

  assert (inList (present (sched (S t))) j') as A0.
  eapply present_bf_sched; eauto.

  specialize (H A0).
  destruct H as [j1 H].
  destruct H as [A2 H].
  rewrite A2 in H0.
  destruct H as [A3 H].
  inversion H0; subst; auto.
Qed.


(* Prosa-style EDF-compliance of the scheduler *)
Lemma SchedCompliance (arr_seq: arrival_seq) (K: arr_seq_OK arr_seq) :
  forall (t: time), Prosa_EDF_at arr_seq t (Sched arr_seq).
  intros.
  eapply Correct2Compliant; eauto.
  intros.
  eapply SchedCorrect; eauto.
Qed.


(******************************************************************)
(**** Not used ****************************************************)

(* Pointwise correctness implies Prosa-style complieance *)
Lemma Correct2CompliantW (arr_seq: arrival_seq) (K: arr_seq_OK arr_seq) :
  forall (t: time) (sched: time -> State)
          (E: sched = Sched arr_seq),
    (forall st: State, EDF_correct arr_seq st) ->
    Prosa_EDF_at arr_seq t sched.
  unfold EDF_correct.
  unfold Prosa_EDF_at.
  intros.
  specialize (H (sched (S t)) j').

  assert (inList (present (sched (S t))) j') as A0.
  eapply present_bf_sched; eauto.

  specialize (H A0).
  destruct H as [j1 H].
  destruct H as [A2 H].
  rewrite A2 in H0.
  destruct H as [A3 H].
  inversion H0; subst; auto.
Qed.


(* Pointwise correctness property (in this version, incompatible with NP) *)
Definition EDF_correct1 (arr_seq: arrival_seq) (t: time)
           (st: State) : Prop := forall j: job_id,
                  inList (present st) j ->   
                  pending (service st) j ->
                  let exj := scheduled st in 
                  exists j': job_id, exj = Some j'
                     /\ inList (present st) j'                           
                     /\ pending (service st) j'
                     /\ abs_deadline arr_seq j' <= abs_deadline arr_seq j.


(* Pointwise correctness implies Prosa-style complieance *)
Lemma Correct2Compliant1 (arr_seq: arrival_seq) (K: arr_seq_OK arr_seq) :
  forall (t: time) (st : State) (sched: time -> State)
          (E: sched = Sched arr_seq),
    (forall st: State, EDF_correct1 arr_seq t st) ->
    Prosa_EDF_at arr_seq t sched.
  unfold EDF_correct1.
  unfold Prosa_EDF_at.
  intros.
  specialize (H (sched (S t)) j').

  assert (inList (present (sched (S t))) j') as A0.
  eapply present_bf_sched; eauto.
                 
  assert (pending (service (sched (S t))) j') as A1.
  eapply present_is_pending; eauto.

  specialize (H A0 A1).
  destruct H as [j1 H].
  destruct H as [A2 H].
  rewrite A2 in H0.
  destruct H as [A3 H].
  destruct H.
  inversion H0; subst; auto.
Qed.


(******************************************************************)
(**** Not needed ****************************************************)


(* Correctness of the EDF scheduling relation  *)
Lemma SchedRelCorrect (arr_seq: arrival_seq) (K: arr_seq_OK arr_seq) :
  forall (t: time) (st : State),
         SchedRel arr_seq t st ->
         EDF_correct1 arr_seq t st.
Admitted.

(* EDF-compliance of the scheduler (directly defined as a function) *)
Lemma Prosa_SchedCorrect (arr_seq: arrival_seq) (K: arr_seq_OK arr_seq) :
  forall (t: time), Prosa_EDF_at arr_seq t (Sched arr_seq).
Admitted.


(* EDF scheduler specification *)
Lemma SchedSpec (arr_seq: arrival_seq) (K: arr_seq_OK arr_seq) :
  forall t: time, sig (fun st : State => EDF_correct1 arr_seq t st).
  induction t; unfold EDF_correct1.
  econstructor 1 with (x:=init_state).
  simpl.
  intros; congruence.

  destruct IHt as [st0 IH].
  econstructor 1 with (x:=state_update arr_seq t st0).
  simpl.
  intros.

  remember (filter (pending (update_serv (service st0) (scheduled st0)))
         (arr_seq t ++ present st0)) as ls0.
  destruct ls0.
  simpl in H; congruence.
  
  assert (exists j1, edf_max arr_seq (j0 :: ls0) = Some j1) as A1.
  admit.
  destruct A1 as [j1 A1].
  
  econstructor 1 with (x:=j1).
  constructor; eauto.
  constructor; eauto.
  admit.
  split.
  admit.
  admit.
Admitted.

(* EDF scheduler derived from the specification *)
Definition SchedSpec_proj1 (arr_seq: arrival_seq)
           (K: arr_seq_OK arr_seq) (t: time) : State :=
  proj1_sig (SchedSpec arr_seq K t). 


(* Pointwise correctness implies Prosa-style complieance *)
Lemma Correct2Compliant2 (arr_seq: arrival_seq) (K: arr_seq_OK arr_seq) :
  forall (t: time) (st : State) (sched: time -> State),
    (forall st: State, EDF_correct arr_seq st) ->
    Prosa_EDF_at arr_seq t sched.
  unfold EDF_correct.
  unfold Prosa_EDF_at.
  intros.
  specialize (H (sched t) j').

  assert (inList (present (sched t)) j') as A0.
  admit. (* from H3 and H2 *)

  assert (pending (service (sched t)) j') as A1.
  admit. (* from H2? *)
Admitted.  

(*  
  specialize (H A0 A1).
  destruct H as [j1 H].
  destruct H as [A2 H].
  rewrite A2 in H0.
  destruct H as [A3 H].
  destruct H.
  inversion H0; subst; auto.
Admitted.    
 *)

(*
(* Pointwise correctness property (in this version, incompatible with NP) *)
Definition EDF_correct' (arr_seq: arrival_seq) (t: time)
           (st: State) : Prop := forall j: job_id,
                  arrival arr_seq j < t ->
                  pending (service st) j ->
                  let exj := scheduled st in 
                  exists j': job_id, exj = Some j'
                     /\ arrival arr_seq j' < t           
                     /\ pending (service st) j'
                     /\ abs_deadline arr_seq j' <= abs_deadline arr_seq j.

(* EDF scheduler specification *)
Lemma SchedSpec' (arr_seq: arrival_seq) (K: arr_seq_OK arr_seq) :
  forall t: time, sig (fun st : State => EDF_correct' arr_seq t st).
  unfold EDF_correct'.
  induction t.
  econstructor 1 with (x:=init_state).
  simpl.
  intros.
  lia.
 
  destruct IHt as [st0 IH].
  econstructor 1 with (x:=state_update arr_seq t st0).
  simpl.
  intros.

  assert (arrival arr_seq j < t \/ arrival arr_seq j = t) as A0.
  lia.  
         
  remember (filter (pending (update_serv (service st0) (scheduled st0)))
         (arr_seq t ++ present st0)) as ls0.
  destruct ls0.
  remember (pending (update_serv (service st0) (scheduled st0))) as k1.
  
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
*)

(*  
  intros.
  simpl in H.
  specialize (IHt (Sched arr_seq t) eq_refl).
  unfold EDF_correct in IHt.
  unfold state_update in H.
  simpl in H.
  destruct st.
  inversion H; subst.
  simpl; simpl in *.
  clear H.

  remember (update_serv (service (Sched arr_seq t))
                  (scheduled (Sched arr_seq t))) as f1.

  remember (filter (pending f1)
                   (arr_seq t ++ present (Sched arr_seq t))) as ls.

  destruct ls.
  simpl in H0; congruence.

  assert (exists j1, edf_max arr_seq (j0 :: ls) = Some j1) as A1.
  admit.

  destruct A1 as [j1 A1].
  
  econstructor 1 with (x:=j1).
  constructor; eauto.
  constructor; eauto.
  admit.
  admit.
Admitted.  


  unfold EDF_correct1 in IHt.
  
  destruct IHt as [st0 IH].
  econstructor 1 with (x:=state_update arr_seq t st0).
  simpl.
  intros.

  remember (filter (pending (update_serv (service st0) (scheduled st0)))
         (arr_seq t ++ present st0)) as ls0.
  destruct ls0.
  simpl in H; congruence.
  
  assert (exists j1, edf_max arr_seq (j0 :: ls0) = Some j1) as A1.
  admit.
  destruct A1 as [j1 A1].
  
  econstructor 1 with (x:=j1).
  constructor; eauto.
  constructor; eauto.
  admit.
  split.
  admit.
  admit.
Admitted.
*)
