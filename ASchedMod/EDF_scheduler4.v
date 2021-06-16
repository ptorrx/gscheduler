Require Import Nat.
Require Import PeanoNat. 
Require Import List.
Require Import Specif.

Require Import Bool.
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

(* quick sort: with f x y = x > y gives a decreasing order,
               with f x y = x < y an increasing one *)
Fixpoint qsort {A} (f: A -> A -> bool) (ls: list A) : list A :=
  match ls with
  | nil => nil
  | x :: xs => let ys := qsort f xs in 
               let xs1 := filter (fun y => Bool.eqb (f x y) false) ys in
               let xs2 := filter (fun y => Bool.eqb (f x y) true) ys in
               xs1 ++ (x :: xs2) end.

Definition Trans (f: nat -> nat -> bool) : Prop :=
  forall (x0 x1 x2: nat), f x0 x1 -> f x1 x2 -> f x0 x2.

Definition ASymS (f: nat -> nat -> bool) : Prop :=
  forall (x0 x1: nat), f x0 x1 -> f x1 x0 -> False.

Definition ASymW (f: nat -> nat -> bool) : Prop :=
  forall (x0 x1: nat), (f x0 x1) = false -> (f x1 x0) = false -> False.

Lemma AReflS (f: nat -> nat -> bool) (X: ASymS f) : forall x, f x x = false.
  intros.
  remember (f x x) as q.
  destruct q; auto.
  unfold ASymS in X.
  symmetry in Heqq.
  assert (False) as k.
  eapply X; eauto.
  intuition.
Qed.  

Lemma ReflW (f: nat -> nat -> bool) (X: ASymW f) : forall x, f x x.
  intros.
  remember (f x x) as q.
  destruct q; auto.
  unfold ASymW in X.
  symmetry in Heqq.
  assert (False) as k.
  eapply X; eauto.
  auto.
Qed.  


(***)

Definition SymFun (f: nat -> nat -> bool) : Prop :=
  forall x y, f x y = false -> f y x = true \/ Nat.eqb y x.

Definition ASym (f: nat -> nat -> bool) : Prop :=
  forall (x0 x1: nat), f x0 x1 -> f x1 x0 -> x0 = x1 \/ False.

Definition ASym1 (f: nat -> nat -> bool) : Prop :=
  forall (x0 x1: nat), f x0 x1 -> f x1 x0 -> x0 = x1.

Definition ASym2 (f: nat -> nat -> bool) : Prop :=
  forall (x0 x1: nat), f x0 x1 = false -> f x1 x0 = false -> False.


Lemma SymFun1 (f: nat -> nat -> bool) :
  forall x y, f x y = false -> f y x = true \/ (f x y) = (f y x).
  intros.
  rewrite H.
  destruct (f y x); auto.
Qed.

(***)

(* notice the order follows F; requires: ASymW F *)
Fixpoint sorted (F: nat -> nat -> bool) (ls: list nat) : bool :=
  match ls with
  | nil => true
  | x :: xs => 
        match xs with
        | nil => true
        | (y :: _) => let b := sorted F xs 
            in andb (F x y) b end end.          

(* sorting with <= *)
Definition sortedW (f: nat -> nat -> bool) : list nat -> bool :=
  sorted f.

(* sorting with < *)
Definition sortedS (f: nat -> nat -> bool) : list nat -> bool :=
  sorted (fun x y => negb (f y x)).

(*
(* notice the order follows f *)
Fixpoint sortedS (f: nat -> nat -> bool) (ls: list nat) : bool :=
  match ls with
  | nil => true
  | x :: xs => 
        match xs with
        | nil => true
        | (y :: _) => let b := sortedS f xs 
            in andb (negb (f y x)) b end end.          


(* notice the order follows f *)
Fixpoint sortedW (f: nat -> nat -> bool) (ls: list nat) : bool :=
  match ls with
  | nil => true
  | x :: xs => 
        match xs with
        | nil => true
        | (y :: _) => let b := sortedW f xs 
            in andb (f x y) b end end.          
*)

Fixpoint delete (ls: list nat) (a: nat) : list nat :=
  match ls with
  | nil => nil
  | x :: xs => if Nat.eqb a x then xs else (x :: delete xs a) end.           


Definition last_error (ls: list nat) : option nat :=
  match ls with
  | nil => None
  | _ => Some (last ls 0) end.           


Lemma strong_induction (P: nat -> Type) :
  (forall n1: nat, (forall n0: nat, n0 < n1 -> P n0) -> P n1) ->
  forall n: nat, P n.
  intros IHstr n.
  assert (forall n0, n0 <= n -> P n0) as k0.
  induction n.
  intros.
  eapply IHstr; eauto.
  intros.
  omega.

  intros.
  eapply IHstr; eauto.
  intros.
  eapply IHn; eauto.
  omega.

  eapply IHstr.
  intros.
  eapply k0; eauto.
  omega.
Qed.  


(*************** Generic auxiliary lemmas *********************)


Definition countOcc := count_occ Nat.eq_dec.

Lemma countOcc_split (ls1 ls2: list nat) (x: nat) :
  countOcc (ls1 ++ ls2) x = countOcc ls1 x + countOcc ls2 x.

  induction ls1; simpl; auto.
  destruct (Nat.eq_dec a x).
  inversion e; subst.
  assert (S (countOcc ls1 x) + countOcc ls2 x =
          S (countOcc ls1 x + countOcc ls2 x)) as k0.
  omega.
  rewrite k0.
  rewrite IHls1; auto.
  auto.
Qed.  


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
  
Lemma nnil_simpl1 {A} (ls1 ls2: list A) (x: A) : nil <> (ls1 ++ x :: ls2). 
  destruct ls1.
  simpl; congruence.
  simpl.
  congruence.
Qed.

Lemma hd_error_prefix_simpl (ls1 ls2: list nat) (x y: nat) :
  hd_error (ls1 ++ x :: ls2) = Some y -> Some y = hd_error ls1 \/ y = x.
  induction ls1; simpl; auto.
  intros; intuition.
  inversion H; subst; auto.
Qed.  

Lemma zero_length (ls: list nat): 0 = length ls -> ls = nil.
  destruct ls; auto.
  simpl; intros; congruence.
Qed.  

Lemma hd_error_inList (ls: list nat) (x: nat) :
  Some x = hd_error ls -> inList ls x.
  revert x.
  induction ls.
  simpl; intros; congruence.

  simpl; intros.
  inversion H; subst.
  destruct (Nat.eq_dec a a); auto.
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


Lemma last_in_list (ls: list nat) (n: nat) :
  Some n = last_error ls -> inList ls n.
  unfold last_error.
  revert n.
  induction ls.
  intros; congruence.
  simpl.
  intros.
  destruct (Nat.eq_dec a n); auto.
  destruct ls.
  inversion H; subst; congruence.
  intuition.
Qed.  
 

(**** filtering lemmas ************************)

(* filter deep spec 1 *)
Lemma filter_ok1 (P: nat -> bool) (ls0 ls1: list nat) (x: nat) :
  ls1 = filter P ls0 -> inList ls1 x -> P x.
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
  ls1 = filter P ls0 -> inList ls1 x -> inList ls0 x.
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


Lemma filter_partition (P: nat -> bool) (xs: list nat) (x: nat) :
      inList xs x = inList (filter (fun y : nat => eqb (P y) false) xs ++
                          filter (fun y : nat => eqb (P y) true) xs) x.
  induction xs.
  simpl; auto.
  simpl.
  destruct (P a); simpl.
  destruct (Nat.eq_dec a x).
  subst; simpl.
  rewrite inList_simpl1; auto.
  rewrite inList_simpl2; auto.

  rewrite <- IHxs; auto.
Qed.  


Lemma filter_eta_equiv (f: nat -> nat -> bool) (ls: list nat) (x: nat) :
    filter (f x) ls = filter (fun y : nat => eqb (f x y) true) ls.
  induction ls.
  simpl; auto.
  simpl.
  destruct (f x a).
  simpl.
  rewrite IHls; auto.
  simpl.
  rewrite IHls; auto.
Qed.


(* filter deep spec 2 *)
Lemma filter_countOcc (P: nat -> bool) (ls: list nat) (x: nat) :
      countOcc ls x = countOcc (filter (fun y : nat => eqb (P y) false) ls) x +
                     countOcc (filter (fun y : nat => eqb (P y) true) ls) x.
  induction ls; simpl; auto.

  destruct (Nat.eq_dec a x).
  inversion e; subst; simpl.
  destruct (P x); simpl.
  destruct (Nat.eq_dec x x); simpl.
  
  assert (forall a b, a + S b = S (a + b)) as k1.
  intros; omega.
  rewrite k1.
  rewrite IHls; auto.
  congruence.
  
  destruct (Nat.eq_dec x x); simpl.
  rewrite IHls; auto.
  congruence.

  destruct (P x); simpl.
  destruct (P a); simpl.
  destruct (Nat.eq_dec a x); simpl.
  congruence.
  auto.

  destruct (Nat.eq_dec a x); simpl.
  congruence.
  auto.

  destruct (P a); simpl.
  destruct (Nat.eq_dec a x); simpl.
  congruence.
  auto.

  destruct (Nat.eq_dec a x); simpl.
  congruence.
  auto.
Qed.  


(*** sorting lemmas *******************************)

(* if a value is less than the sorted head list, it is less than 
   anything else in the list *) 
Lemma sorted_ok_inf (f: nat -> nat -> bool) (X: Trans f) 
      (qs: list nat) (a x: nat) :
  sorted f (a :: qs) -> f x a -> forall y : nat, inList qs y -> f x y.  
  revert a x.
  induction qs.
  simpl; intros; congruence.
  simpl; intros.
  eapply andb_true_iff in H.
  destruct H.
  unfold Trans in X.
  
  destruct (Nat.eq_dec a y).
  subst.
  eapply X; eauto.

  specialize (IHqs a x H2).

  assert (f x a) as k1.
  eapply X; eauto.
  eapply IHqs; eauto.
Qed.  
  

(* the head of the sorted list is less than any other list element *)
Lemma sorted_ok_inf_S (f: nat -> nat -> bool) (X: Trans f) (Y: ASymW f)
      (ls: list nat) (x0 x1: nat) :
  sorted f ls -> (hd_error ls = Some x0) -> inList ls x1 -> f x0 x1.
Proof.
  revert x0 x1.
  induction ls; simpl.
  intros; congruence.

  intros.
  inversion H0; subst.
  clear H0.

  destruct (Nat.eq_dec x0 x1).
  subst; auto.
  eapply ReflW; eauto.

  destruct ls.
  simpl in H1; congruence.

  eapply andb_true_iff in H.
  destruct H as [H H2].

  assert (f n0 x1) as k0.
  eapply IHls; eauto.
  unfold Trans in X.
  eapply X; eauto.
Qed.  
 
(*
Lemma sorted_ok_hd1 (f: nat -> nat -> bool) (X: Trans f) (Y: ASym1 f)
      (ls: list nat) (x0 x1: nat) :
  sorted f ls -> (hd_error ls = Some x0) -> inList ls x1 -> f x1 x0 -> x0 = x1.
Proof.
  intros.
  assert (inList ls x1 -> f x0 x1 \/ x0 = x1) as k0.
  eapply sorted_ok_inf_S with (ls:= ls); eauto.

  revert H0.
  destruct ls; simpl.
  intros; congruence.
  intros.
  inversion H0; subst.
  clear H0.
  simpl in *.
  destruct (Nat.eq_dec x0 x1).
  subst; auto.
  specialize (k0 H1).
  unfold ASym in Y.

  destruct k0; auto.
Qed.


Lemma sorted_ok_hd2 (f: nat -> nat -> bool) (X: Trans f) (Y: ASym1 f)
      (ls: list nat) (a x: nat) :
  sorted f (a :: ls) -> inList (a :: ls) x = true -> f x a -> a = x.
  intros.
  eapply sorted_ok_hd1; eauto.
Qed.  
*)

Lemma sorted_cons (f: nat -> nat -> bool)
      (ls: list nat) (x: nat) : sorted f (x :: ls) -> sorted f ls.
  revert x.
  induction ls.
  simpl; intros; auto.
  simpl; intros.
  eapply andb_true_iff in H.
  intuition.
Qed.


Lemma sorted_part_lemma (f: nat -> nat -> bool) (X: Trans f)
      (qs: list nat) (x: nat) :
  sorted f qs ->
  (forall y, inList qs y = true -> f x y) -> 
  qs = filter (fun y : nat => eqb (f x y) true) qs
  /\ filter (fun y : nat => eqb (f x y) false) qs = nil.
  revert x.
  induction qs.
  simpl; auto.

  intros.
  simpl.
  
  remember (f x a) as k0.
  
  assert (sorted f qs) as k1.
  eapply sorted_cons; eauto.

  destruct k0.
  simpl.

  assert (forall y : nat, inList qs y = true -> f x y) as k2.
  eapply sorted_ok_inf; eauto.
   
  specialize (IHqs x k1 k2).
  destruct IHqs as [H1 H2].
  
  split.
  setoid_rewrite H1 at 1; auto.
  auto.
  
  specialize (H0 a).
  simpl in H0.
  destruct (Nat.eq_dec a a); try congruence.
  specialize (H0 eq_refl).
  congruence.
Qed.


Lemma sorted_part_lemma_1 (f: nat -> nat -> bool) (X: Trans f)
      (qs: list nat) (x: nat) :
  sorted f qs ->
  (forall y, inList qs y = true -> f x y) -> 
  qs = filter (fun y : nat => eqb (f x y) true) qs.
  intros.
  eapply sorted_part_lemma in H0; eauto; intuition.
Qed.  


Lemma sorted_part_lemma_2 (f: nat -> nat -> bool) (X: Trans f)
      (qs: list nat) (x: nat) :
  sorted f qs ->
  (forall y, inList qs y = true -> f x y) -> 
  filter (fun y : nat => eqb (f x y) false) qs = nil.
  intros.
  eapply sorted_part_lemma in H0; eauto; intuition.
Qed.  


Lemma sorted_ok_part (f: nat -> nat -> bool) (X: Trans f) 
      (qs: list nat) (x: nat) :
  sorted f qs ->
  qs = filter (fun y : nat => eqb (f x y) false) qs ++
       filter (fun y : nat => eqb (f x y) true) qs.

  revert x.
  induction qs.
  simpl; auto.

  intros.
  simpl.
  remember (f x a) as k0.
  
  assert (sorted f qs) as k1.
  eapply sorted_cons; eauto.

  destruct k0.
  simpl.

  specialize (IHqs x k1).

  assert (forall y, inList qs y = true -> f x y) as k3.
  intros; eapply sorted_ok_inf; eauto.
  
  eapply sorted_part_lemma_1 in k3; eauto.
  assert (filter (fun y : nat => eqb (f x y) false) qs = nil) as k4.
  eapply sorted_part_lemma_2; eauto.
  eapply sorted_ok_inf; eauto.
  
  rewrite k4.
  simpl.
  setoid_rewrite k3 at 1.
  auto.
  
  specialize (IHqs x k1).

  setoid_rewrite IHqs at 1; auto.  
Qed.


Lemma sorted_cons_rev (f : nat -> nat -> bool)
      (ls: list nat) (a x: nat) : sorted f (x :: ls) -> f a x ->
                                  sorted f (a :: x :: ls).
  simpl; intros.
  destruct ls.
  eapply andb_true_iff.
  intuition.
  
  destruct (f a x).
  intuition.
  intuition.
Qed.

Lemma sorted_cons_rev_P (f: nat -> nat -> bool) (X: ASymW f)
      (ls: list nat) (a x: nat) :
  sorted f (x :: ls) -> eqb (f x a) false ->
  sorted f (a :: x :: ls).
Proof.
  intros.
  simpl.
  
  eapply andb_true_iff.
  split.
  remember (f a x) as q.
  destruct q; auto.
  assert False.
  symmetry in Heqq.
  eapply X. exact Heqq.
  destruct (f x a); auto.
  intuition.

  auto.
Qed.  


Lemma sorted_cons_rev_F (f: nat -> nat -> bool) 
      (ls: list nat) (a x: nat) :
  sorted f (x :: ls) -> eqb (f a x) true ->
  sorted f (a :: x :: ls).
Proof.
  intros.
  eapply sorted_cons_rev; eauto.
  eapply eqb_prop in H0; auto.
Qed.  


Lemma sorted_split_2 (f: nat -> nat -> bool) (ls ls1 ls2: list nat) :
  ls = ls1 ++ ls2 -> 
  sorted f (ls1 ++ ls2) -> sorted f ls2.
  revert ls.
  induction ls1.
  simpl; auto.
  simpl.
  intros.
  destruct ls.
  congruence.
  inversion H; subst.
  clear H.
  specialize (IHls1 _ eq_refl).
  remember (ls1 ++ ls2) as qs.
  destruct qs.
  simpl in *.
  eapply IHls1; auto.
  eapply andb_true_iff in H0.
  destruct H0.
  eapply IHls1; eauto.
Qed.  


Lemma sorted_split_1 (f: nat -> nat -> bool) (ls ls1 ls2: list nat) :
  ls = ls1 ++ ls2 -> 
  sorted f (ls1 ++ ls2) -> sorted f ls1.
  revert ls.
  induction ls1.
  simpl; auto.
  simpl.
  intros.
  destruct ls.
  congruence.
  inversion H; subst.
  clear H.
  specialize (IHls1 _ eq_refl).
  remember (ls1 ++ ls2) as qs.
  destruct qs.
  simpl in *.
  destruct ls1.
  auto.
  simpl in Heqqs.
  congruence.
  eapply andb_true_iff in H0.
  destruct H0.
  destruct ls1; auto.
  simpl in Heqqs.
  inversion Heqqs; subst.
  intuition.
Qed.  


Lemma sorted_prefix_ext_1 (f: nat -> nat -> bool) (Z: ASymW f)
      (ls1 ls2: list nat) (a n: nat) :
  eqb (f a n) false ->
  Some n = last_error ls1 -> 
  sorted f ls1 ->
  sorted f (a :: ls2) ->
  sorted f (ls1 ++ a :: ls2).
Proof.
  revert n.
  induction ls1.
  intros.
  simpl in H0; congruence.
  intros.
  simpl in H0.
  destruct ls1.

  assert ([a0] ++ a :: ls2 = a0 :: a :: ls2) as k1.
    simpl; auto.
  
  rewrite k1.
  eapply sorted_cons_rev_P; eauto.
  inversion H0; subst; auto.

  simpl in H1.
  eapply andb_true_iff in H1.
  destruct H1 as [K1 K2].
  
  specialize (IHls1 n H H0 K2 H2).
  
  eapply sorted_cons_rev; eauto.
Qed.
  

Lemma sorted_prefix_ext (f: nat -> nat -> bool) (Z: ASymW f)
      (ls1 ls2 ls3: list nat) (a: nat) :
  ls1 = filter (fun y : nat => eqb (f a y) false) ls3 ->
  sorted f (a :: ls2) ->
  sorted f ls1 -> sorted f (ls1 ++ a :: ls2).
Proof.
  revert a ls2 ls3.
  induction ls1.
  simpl; intros; subst; simpl; auto.

  intros.
  generalize H; intro H2.
 
  remember (last_error (a :: ls1)) as pn.
  destruct pn.
  
  eapply filter_ok1 with (x:=n) in H2.
  simpl in Heqpn.
  destruct ls1.
  inversion Heqpn; subst.
  simpl.
  clear Heqpn.
  eapply andb_true_iff; eauto.
  split.
  remember (f a a0) as q.
  destruct q; auto.
  symmetry in Heqq.
  assert False.
    eapply Z; eauto.
    destruct (f a0 a); try congruence. 
    intuition.
  intuition.
  
  simpl in H0; auto.
  eapply sorted_prefix_ext_1; eauto.

  eapply last_in_list; eauto.
  
  simpl in Heqpn.
  destruct ls1; congruence.
Qed.


Lemma filter_sorted (f: nat -> nat -> bool) (X: Trans f) 
      (qs ls: list nat) (x: nat) :
  qs = filter (f x) ls ->
  sorted f ls -> sorted f qs.
Proof.
  intros.
  generalize H0; intro.
  eapply sorted_ok_part with (x:=x) in H0; eauto.
  rewrite H0 in H1.
  eapply sorted_split_2 in H1.
  assert (qs = (filter (fun y : nat => eqb (f x y) true) ls)) as k0.
  subst.
  eapply filter_eta_equiv; eauto.
  rewrite k0; auto.
  reflexivity.
Qed.  


(*** QSorting lemmas ************************************************)

(* QSORT spec (weak) *)
Lemma qsort_set_presv (f: nat -> nat -> bool) (ls: list nat) (x: nat) :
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
  congruence.
  rewrite <- inList_splitb.
  rewrite <- filter_partition; auto.
Qed.  


Lemma qsort_nnil_presv {A} (f: A -> A -> bool) (ls: list A) (x: A) :
  ~ nil = qsort f (x :: ls).
  simpl.
  eapply nnil_simpl1.
Qed.  


(* QSORT deep spec 1 *)
Lemma qsort_mset_presv (f: nat -> nat -> bool) (ls: list nat) (x: nat) :
  countOcc (qsort f ls) x = countOcc ls x.        
  induction ls; simpl; auto.
  
  rewrite <- IHls.
  generalize (qsort f ls) as xs; intro; clear IHls.

  rewrite countOcc_split; simpl.
  
  destruct (Nat.eq_dec a x).
  subst; simpl.
  assert (forall a b, a + S b = S (a + b)) as k1.
  intros; omega.
  rewrite k1.

  setoid_rewrite filter_countOcc at 3; auto.

  setoid_rewrite filter_countOcc at 3; auto.
Qed.  


(* QSORT deep spec 2 *)
Lemma qsort_sorted_ok (f: nat -> nat -> bool) (X: Trans f) (Y: ASymW f)
      (ls: list nat) :
  sorted f (qsort f ls).
Proof.
  induction ls.
  simpl; auto.

  simpl.
  revert IHls.
  generalize (qsort f ls) as qs.
  intros.
  generalize IHls; intro H.
  eapply sorted_ok_part with (x:=a) in H; eauto.

  generalize IHls; intro H1.
  generalize H1; intro H2.
  rewrite H in H1 H2.
  eapply sorted_split_1 in H1; eauto.
  eapply sorted_split_2 in H2; eauto.

  eapply sorted_prefix_ext; eauto.
  simpl.

  remember (filter (fun y : nat => eqb (f a y) true) qs) as vs.
  destruct vs; auto.

  eapply filter_ok1 with (x:= n) in Heqvs.
  eapply andb_true_iff; eauto.
  split; eauto.
  eapply eqb_prop in Heqvs; auto.
  simpl.
  destruct (Nat.eq_dec n n); auto.
Qed.  


Lemma qsort_ok (f: nat -> nat -> bool) (X: ASymW f) (Y: Trans f)
        (ls: list nat) (x0 x1: nat) :
  hd_error (qsort f ls) = Some x0 -> inList ls x1 -> f x0 x1. 
Proof.
  intros.
  assert (sorted f (qsort f ls)).
  eapply qsort_sorted_ok; eauto.
  assert (inList (qsort f ls) x1).
  rewrite qsort_set_presv; auto.
  revert H H1 H2.
  generalize (qsort f ls); intro qs; intros.

  eapply sorted_ok_inf_S; eauto.
Qed.  



(*** EDF *****************************************************************)
(******************* Prosa-style definitions **********************) 

Definition job_id := nat.
Definition time := nat.
Definition arrival_seq := time -> list job_id.

Variable cost : job_id -> nat.

Variable deadline : job_id -> time.

Variable arrival : forall (arr_seq: arrival_seq), job_id -> time.

Definition abs_deadline (arr_seq: arrival_seq) (j: job_id) := 
  arrival arr_seq j + deadline j.


(******** policies **************************************************)

(* plain EDF policy *)
Definition edf_order (arr_seq: arrival_seq) (j1 j2: job_id) : bool :=
  leb (abs_deadline arr_seq j1) (abs_deadline arr_seq j2). 

(* deterministic EDF policy.
   j1 has deadline earlier than j2, or, in case they have the same deadline, 
   j2 is not larger than j1 (as a unique identifier) *)
Definition dedf_order (arr_seq: arrival_seq) (j1 j2: job_id) : bool :=
  let d1 := abs_deadline arr_seq j1
  in let d2 := abs_deadline arr_seq j2                       
     in if (Nat.leb d1 d2)
        then (if (Nat.eqb d1 d2) then (leb j1 j2) else true)
        else false.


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

Require Import PeanoNat.
Require Import Compare.

Lemma Trans_edf (arr_seq: arrival_seq) : Trans (edf_order arr_seq). 
  unfold Trans.
  unfold edf_order.
  intros.
  eapply Nat.leb_le in H. 
  eapply Nat.leb_le in H0.
  eapply Nat.leb_le.
  omega.
Qed.
  
Lemma ASymW_edf (arr_seq: arrival_seq) : ASymW (edf_order arr_seq). 
  unfold ASymW.
  unfold edf_order.
  intros x0 x1.
  generalize (abs_deadline arr_seq x0).
  intro.
  generalize (abs_deadline arr_seq x1).
  intros.
  eapply leb_complete_conv in H. 
  eapply leb_complete_conv in H0.
  omega.
Qed.  

Lemma Trans_dedf (arr_seq: arrival_seq) : Trans (dedf_order arr_seq). 
  unfold Trans.
  unfold dedf_order.
  intros.

  remember (abs_deadline arr_seq x0 <=? abs_deadline arr_seq x1) as q1.
  remember (abs_deadline arr_seq x0 =? abs_deadline arr_seq x1) as q2.
  remember (abs_deadline arr_seq x1 <=? abs_deadline arr_seq x2) as q3.
  remember (abs_deadline arr_seq x1 =? abs_deadline arr_seq x2) as q4.
  remember (abs_deadline arr_seq x0 <=? abs_deadline arr_seq x2) as q5.
  remember (abs_deadline arr_seq x0 =? abs_deadline arr_seq x2) as q6.
  remember (x0 <=? x2) as q7.
  
  destruct q1.
  destruct q2.
  destruct q3.
  destruct q4.
  destruct q5.
  destruct q6.
  destruct q7.

  auto.

  eapply Nat.leb_le in H. 
  eapply Nat.leb_le in H0.
  symmetry in Heqq7. eapply leb_complete_conv in Heqq7.
  assert False.
  omega.
  intuition.

  auto.

  symmetry in Heqq1. eapply Nat.leb_le in Heqq1.
  symmetry in Heqq3. eapply Nat.leb_le in Heqq3.
  symmetry in Heqq5. eapply leb_complete_conv in Heqq5.
  assert False.
  omega.
  intuition.
  
  destruct q6.
  symmetry in Heqq2. eapply beq_nat_true in Heqq2.
  symmetry in Heqq4. eapply beq_nat_false in Heqq4.
  symmetry in Heqq6. eapply beq_nat_true in Heqq6.
  assert False.
  omega.
  intuition.

  destruct q5; auto.

  symmetry in Heqq1. eapply Nat.leb_le in Heqq1.
  symmetry in Heqq3. eapply Nat.leb_le in Heqq3.
  symmetry in Heqq5. eapply leb_complete_conv in Heqq5.
  assert False.
  omega.
  intuition.

  destruct q5.
  destruct q6; auto.

  auto.
  destruct q5.
  destruct q6; auto.
  destruct q7; auto.

  destruct q3; auto.
  destruct q4; auto.
  symmetry in Heqq2. eapply beq_nat_false in Heqq2.
  symmetry in Heqq4. eapply beq_nat_true in Heqq4.
  symmetry in Heqq6. eapply beq_nat_true in Heqq6.
  assert False.
  omega.
  intuition.

  symmetry in Heqq2. eapply beq_nat_false in Heqq2.
  symmetry in Heqq4. eapply beq_nat_false in Heqq4.
  symmetry in Heqq6. eapply beq_nat_true in Heqq6.
  symmetry in Heqq1. eapply Nat.leb_le in Heqq1.
  symmetry in Heqq3. eapply Nat.leb_le in Heqq3.
  symmetry in Heqq5. eapply Nat.leb_le in Heqq5.  
  assert False.
  omega.
  intuition.

  destruct q3.
  symmetry in Heqq1. eapply Nat.leb_le in Heqq1.
  symmetry in Heqq3. eapply Nat.leb_le in Heqq3.
  symmetry in Heqq5. eapply leb_complete_conv in Heqq5.
  assert False.
  omega.
  intuition.

  auto.

  destruct q5; auto.
Qed.


Lemma ASymW_dedf (arr_seq: arrival_seq) : ASymW (dedf_order arr_seq). 
  unfold ASymW.
  unfold dedf_order.
  intros x0 x1.
  remember (abs_deadline arr_seq x0) as q1.
  remember (abs_deadline arr_seq x1) as q2.
  remember (x0 <=? x1) as q3.
  remember (x1 <=? x0) as q4.
  remember (q1 <=? q2) as h1.
  remember (q2 <=? q1) as h2.
  remember (q1 =? q2) as h3.
  remember (q2 =? q1) as h4.
  intros.
  destruct h1; auto.
  destruct h3; auto.
  destruct h2; auto.
  destruct h4; auto.
  destruct q4; auto.
  destruct q3; auto.
  symmetry in Heqq3. eapply leb_complete_conv in Heqq3.
  symmetry in Heqq4. eapply leb_complete_conv in Heqq4.
  omega.
  destruct q3; auto.
  symmetry in Heqh2. eapply leb_complete_conv in Heqh2.
  symmetry in Heqh3. eapply beq_nat_true in Heqh3.
  omega.

  destruct h2; auto.
  destruct h4; auto.
  
  symmetry in Heqh1. eapply leb_complete_conv in Heqh1.
  symmetry in Heqh4. eapply beq_nat_true in Heqh4.
  omega.
  
  symmetry in Heqh1. eapply leb_complete_conv in Heqh1.
  symmetry in Heqh2. eapply leb_complete_conv in Heqh2.
  omega.
Qed.  
  
 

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
  
  rewrite <- (qsort_set_presv (edf_order arr_seq)).
  subst; auto.
Qed.

Lemma max_is_max (arr_seq: arrival_seq) (ls: list job_id) (j0 j1: job_id) :
  edf_max arr_seq ls = Some j0 -> inList ls j1 ->
  abs_deadline arr_seq j0 <= abs_deadline arr_seq j1.
  unfold edf_max.
  unfold edf_ordered.
  unfold edf_order.
  intros.
  
  assert (abs_deadline arr_seq j0 <=? abs_deadline arr_seq j1) as k0. 
  eapply qsort_ok in H.
  instantiate (1:=j1) in H.
  auto.
  eapply ASymW_edf.
  eapply Trans_edf.
  auto.
  eapply leb_complete; auto.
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




(******** DEDF ***********************************************************)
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

(* j1 has deadline earlier than j2, or, in case they have the same deadline, 
   j2 is smaller than j1 (as a unique identifier) *)
Definition edf_order (arr_seq: arrival_seq) (j1 j2: job_id) : bool :=
  let d1 := abs_deadline arr_seq j1
  in let d2 := abs_deadline arr_seq j2                       
     in if (Nat.leb d1 d2)
        then (if (Nat.eqb d1 d2) then (ltb j1 j2) else true)
        else false.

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

Lemma ASym_edf (arr_seq: arrival_seq) : ASym (edf_order arr_seq). 
  unfold ASym.
  intros.
  unfold edf_order in *.
  remember (abs_deadline arr_seq x0 <=? abs_deadline arr_seq x1) as k1.
  remember (abs_deadline arr_seq x1 <=? abs_deadline arr_seq x0) as k2.
  destruct k1.
  destruct k2.
  left.
  admit.
  remember (abs_deadline arr_seq x0 =? abs_deadline arr_seq x1) as k3.
  destruct k3.
  
 
  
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
  
  rewrite <- (qsort_set_presv (edf_order arr_seq)).
  subst; auto.
Qed.

Lemma max_ok (arr_seq: arrival_seq) (ls: list job_id) (j0 j1: job_id) :
  edf_max arr_seq ls = Some j0 -> inList ls j1 ->
  edf_order arr_seq j0 j1 = true \/ j0 = j1.
  unfold edf_max.
  intros.  
  eapply qsort_ok in H.
  instantiate (1:=j1) in H.
  auto.
  auto.
Qed.
  
Lemma edf_order_ok (arr_seq: arrival_seq) (ls: list job_id) (j0 j1: job_id) :
  edf_order arr_seq j0 j1 = true ->
  abs_deadline arr_seq j0 < abs_deadline arr_seq j1 \/
  (abs_deadline arr_seq j0 = abs_deadline arr_seq j1 /\ j0 <= j1).
  unfold edf_order.
  intros.

  remember (abs_deadline arr_seq j0 <=? abs_deadline arr_seq j1) as k1.
  remember (abs_deadline arr_seq j0 =? abs_deadline arr_seq j1) as k3.
  remember (j0 <? j1) as k5.
  destruct k1.
  assert (abs_deadline arr_seq j0 <=? abs_deadline arr_seq j1) as k2.
  auto.
  eapply leb_complete in k2.
  destruct k3.
  assert (abs_deadline arr_seq j0 =? abs_deadline arr_seq j1) as k4.
  auto.
  right.
  split.
  symmetry in Heqk3.
  eapply beq_nat_true in Heqk3.
  auto. 
  unfold ltb in Heqk5.
  subst.
  eapply leb_complete in H.
  omega.
  left.
  symmetry in Heqk3.
  eapply beq_nat_false in Heqk3.
  omega.
  congruence.
Qed.  
  
Lemma edf_order_ok' (arr_seq: arrival_seq) (ls: list job_id) (j0 j1: job_id) :
  edf_order arr_seq j0 j1 = true \/ j0 = j1 ->
  abs_deadline arr_seq j0 < abs_deadline arr_seq j1 \/
  (abs_deadline arr_seq j0 = abs_deadline arr_seq j1 /\ j0 <= j1).
  intros.
  destruct H.
  eapply edf_order_ok; eauto.
  intuition.
Qed.  

Lemma max_is_max' (arr_seq: arrival_seq) (ls: list job_id) (j0 j1: job_id) :
  edf_max arr_seq ls = Some j0 -> inList ls j1 ->
  abs_deadline arr_seq j0 < abs_deadline arr_seq j1 \/
  (abs_deadline arr_seq j0 = abs_deadline arr_seq j1 /\ j0 <= j1).
  intros.
  eapply edf_order_ok'; eauto.
  eapply max_ok; eauto.
Qed.  

Lemma max_is_max (arr_seq: arrival_seq) (ls: list job_id) (j0 j1: job_id) :
  edf_max arr_seq ls = Some j0 -> inList ls j1 ->
  abs_deadline arr_seq j0 <= abs_deadline arr_seq j1.
  intros.
  assert (abs_deadline arr_seq j0 < abs_deadline arr_seq j1 \/
  (abs_deadline arr_seq j0 = abs_deadline arr_seq j1 /\ j0 <= j1)).
  eapply max_is_max'; eauto.
  destruct H1.
  omega.
  destruct H1.
  omega.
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





(*  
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

  assert (inList (filter (fun y : nat => eqb (f x1 y) false) qs) x0 ) as k1.
  eapply hd_error_inList; auto.

  eapply filter_ok1 with (P:= (fun y : nat => eqb (f x1 y) false)) in k1; eauto.
  left.
  unfold SymFun in X.
  eapply eqb_prop in k1.
  eapply (X x0 x1) in k1.
  auto.

  assert (hd_error qs = Some x0) as k2.
  admit.
  specialize (IHn k2 H0); auto.
Admitted.  
*)

(*****************************************************************)


(*
  
  admit.
  

  

  simpl.

  assert (f a x) as k3.
  admit.

  simpl in k2.
  specialize (k2 x).
  destruct (Nat.eq_dec a x).
  subst.
  admit.

  

  
  destruct qs; auto.
  simpl.
  
  specialize (k2 n).

  assert (f n x) as k4.
  admit.

  remember (f x n) as k5.
  destruct k5.
  admit. (* by contradiction *)
  
  simpl.

  destruct 

  
  simpl.


(* wrong? no, ok *)
Lemma qsort_ok' (f: nat -> nat -> bool) (ls: list nat) (x0 x1: nat) :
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

 




Lemma qsort_aux_lemma (f: nat -> nat -> bool)
      (qs: list nat) (x: nat) :
  (*  qsort f (x :: ls) = (ls1 ++ x :: ls2) -> *)
  sorted f qs -> 
  qs = filter (fun y : nat => eqb (f x y) true) qs ++
       filter (fun y : nat => eqb (f x y) false) qs.
  induction x.
  intros.
  assert (filter (fun y : nat => eqb (f 0 y) true) qs = nil) as k1.
  admit.
  
  
  induction qs.
  simpl; auto.
  simpl.
  remember (f 0 a) as k0.
  destruct k0.
  admit.

  simpl.
  




Lemma qsort_aux_lemma (f: nat -> nat -> bool)
      (qs: list nat) (x: nat) :
  (*  qsort f (x :: ls) = (ls1 ++ x :: ls2) -> *)
  sorted f qs -> 
  qs = filter (fun y : nat => eqb (f x y) true) qs ++
       filter (fun y : nat => eqb (f x y) false) qs.

  revert x.
  induction qs.
  simpl; auto.

  intros.
  simpl.
  remember (f x a) as k0.

  assert (sorted f qs) as k1.
  admit.

  assert (forall x, inList qs x -> f x a) as k2.
  admit.

  destruct k0.
  simpl.
  specialize (IHqs x k1).
  setoid_rewrite IHqs at 1; auto.

  assert (f a x) as k3.
  admit.

  destruct qs; auto.
  simpl.
  
  specialize (k2 n).

  assert (f n x) as k4.
  admit.

  remember (f x n) as k5.
  destruct k5.
  admit. (* by contradiction *)
  
  simpl.

  destruct 

  
  simpl.

  

  
  specialize (IHqs x k1).
  
  simpl in H.
  simpl.
  destruct qs; auto.
  simpl in *; simpl.


  assert (f n a) as k4.
  admit.

  assert (f n x) as k5.
  admit.

  assert (eqb (f x n) false) as k6.
  admit.

  remember (f x n) as k7.
  destruct k7.
  
  simpl in *.
  
  
  
  remember (length qs) as n.
  revert Heqn.
  revert qs.
  induction n.
  intros.
  eapply zero_length in Heqn.
  subst.  
  simpl; auto.

  simpl; intros.
  destruct qs.
  simpl in Heqn; congruence.
  simpl; simpl in *.

  remember (f x n0) as k3.
  destruct k3.
  simpl.
  assert (n = length qs) as k0.
  omega.
  specialize (IHn qs k0).
  
  setoid_rewrite IHn at 1.
  auto.
  destruct qs; intuition.
  eapply andb_true_iff in H.
  intuition.

  destruct qs; intuition.
  assert (f n0 n1 = true) as k4.
  eapply andb_true_iff in H.
  intuition.
  rewrite 
  

  simpl.
  
  

  
  rewrite concat_sym in IHqs.
  
  setoid_rewrite IHqs at 1.
  auto.  
  
  
  
  intros; subst; simpl; auto.

  simpl; simpl in *.
  destruct (f x a).
  simpl.
  intros.
  subst.
  
  
  simpl.
  remember (qsort f ls) as qs.
  intros.
  assert (ls1 = filter (fun y : nat => eqb (f x y) true) qs) as k1.
  admit.
  assert (ls1 = filter (fun y : nat => eqb (f x y) false) qs) as k2.
  admit.
  
  
  
  remember (qsort f ls) as qs.
  
  
  induction ls.
  simpl; intros.
  admit.
  simpl in *; simpl.
  revert IHls.
  remember (qsort f ls) as qs.
  remember (filter (fun y : nat => eqb (f x y) true) qs) as tqs1.
  remember (filter (fun y : nat => eqb (f x y) false) qs) as fqs1.
  remember (filter (fun y : nat => eqb (f a y) true) qs) as tqs2.
  remember (filter (fun y : nat => eqb (f a y) false) qs) as bqs2.
  intros.

filter (fun y : nat => eqb (f x y) true) (tqs2 ++ a :: bqs2) ++
      x :: filter (fun y : nat => eqb (f x y) false) (tqs2 ++ a :: bqs2) =
      ls1 ++ x :: ls2
  
  inversion H; subst.
  
  
  
  inversion IHls; subst.  

*)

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
  
  rewrite <- (qsort_set_presv (edf_order arr_seq)).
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


(*
Lemma leb_lt n m : ((n <=? m) = false) <-> m < n.
  revert m.
  induction n.

  intro.
  split.
  remember (m <? 0) as q.
  destruct q.
  symmetry in Heqq.
  eapply Nat.ltb_lt in Heqq.
  intros; auto.

  assert (0 <= m) as q.
  omega.
  eapply Nat.leb_le in q.
  intro.
  rewrite q in H.
  congruence.

  intro.
  omega.
  
  intros.
  split.
  destruct m.
  intro; omega.
  specialize (IHn m).
  destruct IHn.
  intro.

  remember (n <=? m) as q.
  destruct q.
  clear H H0.
  assert False.
  destruct n.  
*)  
