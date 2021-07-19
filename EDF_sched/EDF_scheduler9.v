Require Import Nat.
Require Import PeanoNat. 
Require Import List.
Require Import Specif.

Require Import Bool.
Require Import Psatz.
Require Import Omega.
Require Import Lia.

Require Import PeanoNat.
Require Import Compare.

Require Import Equalities.
Require Import Equality.

Require Import Eqdep.


(* only for some notation and simplifications *)
From mathcomp Require Import ssreflect (* seq *) ssrbool.

Import ListNotations.

(*****************************************************************************)

Instance Logic_eq_equiv (T: Type) : Equivalence (@Logic.eq T).
  econstructor; eauto.
  unfold Transitive; intros.
  rewrite H; auto.
Qed.  

(* Boolena equality as decidable equality class *)
Class BDT (T: Type) : Type := {
  T_eq_dec : forall (x y: T), {x = y} + {x <> y} ;
  T_eqb : T -> T -> bool ;
  T_eqb_eq : forall x y, T_eqb x y = true <-> @Logic.eq T x y ;
  T_eq_equiv : Equivalence (@Logic.eq T) :=
    Logic_eq_equiv T 
}.  


(*************** Generic auxiliary functions ******************)

Fixpoint inList {T: Type} (X: BDT T) (ls: list T) (n: T) : bool :=
  match ls with
  | nil => false
  | x :: xs => match (T_eq_dec x n) with
               | left _ => true
               | _ => inList X xs n end end.

(* quick sort: with f x y = x > y gives a decreasing order,
               with f x y = x < y an increasing one *)
Fixpoint qsort {A} (f: A -> A -> bool) (ls: list A) : list A :=
  match ls with
  | nil => nil
  | x :: xs => let ys := qsort f xs in 
               let xs1 := filter (fun y => Bool.eqb (f x y) false) ys in
               let xs2 := filter (fun y => Bool.eqb (f x y) true) ys in
               xs1 ++ (x :: xs2) end.

Definition Trans {T: Type} (X: BDT T) (f: T -> T -> bool) : Prop :=
  forall (x0 x1 x2: T), f x0 x1 -> f x1 x2 -> f x0 x2.

Definition ASymS {T: Type} (X: BDT T) (f: T -> T -> bool) : Prop :=
  forall (x0 x1: T), f x0 x1 -> f x1 x0 -> False.

Definition ASymW {T: Type} (X: BDT T) (f: T -> T -> bool) : Prop :=
  forall (x0 x1: T), (f x0 x1) = false -> (f x1 x0) = false -> False.

Lemma AReflS {T: Type} (W: BDT T) (f: T -> T -> bool) (X: ASymS W f) :
  forall x, f x x = false.
  intros.
  remember (f x x) as q.
  destruct q; auto.
  unfold ASymS in X.
  symmetry in Heqq.
  assert (False) as k.
  eapply X; eauto.
  intuition.
Qed.  

Lemma ReflW {T: Type} (W: BDT T) (f: T -> T -> bool) (X: ASymW W f) :
  forall x, f x x.
  intros.
  remember (f x x) as q.
  destruct q; auto.
  unfold ASymW in X.
  symmetry in Heqq.
  assert (False) as k.
  eapply X; eauto.
  auto.
Qed.  

(* notice the order follows F; requires: ASymW F *)
Fixpoint sorted {T: Type} (W: BDT T) (F: T -> T -> bool)
         (ls: list T) : bool :=
  match ls with
  | nil => true
  | x :: xs => 
        match xs with
        | nil => true
        | (y :: _) => let b := sorted W F xs 
            in andb (F x y) b end end.          

(* sorting with <= *)
Definition sortedW {T: Type} (W: BDT T) (f: T -> T -> bool) :
  list T -> bool := sorted W f.

(* sorting with < *)
Definition sortedS {T: Type} (W: BDT T) (f: T -> T -> bool) :
  list T -> bool :=
  sorted W (fun x y => negb (f y x)).

Fixpoint delete {T: Type} (W: BDT T) (ls: list T) (a: T) : list T :=
  match ls with
  | nil => nil
  | x :: xs => if T_eqb a x then xs else (x :: delete W xs a) end.           

Fixpoint last_error {T: Type} (ls: list T) : option T :=
  match ls with
  | [] => None
  | [a] => Some a
  | a :: (_ :: _) as l0 => last_error l0
  end.                                    

(*
Definition last_error {T: Type} (W: BDT T) (dm: T) (ls: list T) : option T :=
  match ls with
  | nil => None
  | _ => Some (last ls dm) end.           
*)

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

Definition countOcc {T: Type} (W: BDT T) := count_occ T_eq_dec.

Lemma countOcc_split {T: Type} (W: BDT T) (ls1 ls2: list T) (x: T) :
  countOcc W (ls1 ++ ls2) x = countOcc W ls1 x + countOcc W ls2 x.

  induction ls1; simpl; auto.
  destruct (T_eq_dec a x).
  inversion e; subst.
  assert (S (countOcc W ls1 x) + countOcc W ls2 x =
          S (countOcc W ls1 x + countOcc W ls2 x)) as k0.
  omega.
  rewrite k0.
  rewrite IHls1; auto.
  auto.
Qed.  


Lemma nil_split {A} (ls1 ls2: list A) :
  nil = ls1 ++ ls2 -> ls1 = nil /\ ls2 = nil.
  destruct ls1.
  simpl; auto.
  simpl.
  intros.
  congruence.
Qed.

Lemma nnil_simpl1 {A} (ls1 ls2: list A) (x: A) : nil <> (ls1 ++ x :: ls2). 
  destruct ls1.
  simpl; congruence.
  simpl.
  congruence.
Qed.

Lemma inList_split {T: Type} (W: BDT T) (ls1 ls2: list T) (x: T) :
  inList W (ls1 ++ ls2) x -> inList W ls1 x \/ inList W ls2 x.
  remember (ls1 ++ ls2) as ls.
  revert ls1 ls2 Heqls.
  induction ls.
  simpl; intros; congruence.

  simpl; simpl in *; intros.
  destruct (T_eq_dec a x).
  subst.
  destruct ls1.
  simpl in *.
  subst.
  right; simpl.
  destruct (T_eq_dec x x); auto. 
  inversion Heqls; subst.
  left; simpl.
  destruct (T_eq_dec t t); auto.
  destruct ls1.
  simpl in *.
  subst.
  right; simpl.
  destruct (T_eq_dec a x); auto. 
  inversion Heqls; subst.
  specialize (IHls ls1 ls2 eq_refl H).
  destruct IHls.
  left; simpl.
  destruct (T_eq_dec t x); auto. 
  right; auto.
Qed.  

Lemma inList_refl {T: Type} (W: BDT T) (ls: list T) (x: T) :
  (inList W ls x = true) <-> In x ls.
  induction ls.
  simpl; auto.
  econstructor; auto.
  destruct IHls.
  econstructor; simpl.
  destruct (T_eq_dec a x).
  subst; auto.
  intros.
  intuition.
  intros.
  destruct H1.
  subst.
  destruct (T_eq_dec x x); auto.
  destruct (T_eq_dec a x); auto.
Qed.  
  
Lemma hd_error_prefix_simpl (ls1 ls2: list nat) (x y: nat) :
  hd_error (ls1 ++ x :: ls2) = Some y -> Some y = hd_error ls1 \/ y = x.
  induction ls1; simpl; auto.
  intros; intuition.
  inversion H; subst; auto.
Qed.  

Lemma zero_length {T: Type} (ls: list T): 0 = length ls -> ls = nil.
  destruct ls; auto.
  simpl; intros; congruence.
Qed.  

Lemma hd_error_inList {T: Type} (W: BDT T) (ls: list T) (x: T) :
  Some x = hd_error ls -> inList W ls x.
  revert x.
  induction ls.
  simpl; intros; congruence.

  simpl; intros.
  inversion H; subst.
  destruct (T_eq_dec a a); auto.
Qed.  


Lemma inList_splitb {T: Type} (W: BDT T) (ls1 ls2: list T) (x: T) :
  inList W (ls1 ++ ls2) x = orb (inList W ls1 x) (inList W ls2 x).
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
  destruct (T_eq_dec t x); auto.
Qed.  


Lemma inList_simpl1 {T: Type} (W: BDT T) (ls1 ls2: list T) (x: T) :
  inList W (ls1 ++ x :: ls2) x = true.
  induction ls1.
  simpl; auto.
  destruct (T_eq_dec x x); auto.
  simpl.
  destruct (T_eq_dec a x); simpl; auto.
Qed.  

Lemma inList_simpl2 {T: Type} (W: BDT T) (ls1 ls2: list T) (x y: T) :
  x <> y ->   
  inList W (ls1 ++ x :: ls2) y = inList W (ls1 ++ ls2) y.
  induction ls1.
  simpl; intros.
  destruct (T_eq_dec x y); auto.
  congruence.
  simpl.
  destruct (T_eq_dec a y); simpl; auto.
Qed.  


Lemma last_in_list {T: Type} (W: BDT T) (ls: list T) (n: T) :
  Some n = last_error ls -> inList W ls n.
  revert n.
  induction ls.
  simpl; intros; congruence.
  simpl.
  intros.
  destruct (T_eq_dec a n); auto.
  destruct ls.
  inversion H; subst; congruence.
  intuition.
Qed.  
 

(**** filtering lemmas ************************)

(* filter deep spec 1 *)
Lemma filter_ok1 {T: Type} (W: BDT T) (P: T -> bool)
      (ls0 ls1: list T) (x: T) :
  ls1 = filter P ls0 -> inList W ls1 x -> P x.
  generalize ls1.
  induction ls0.
  simpl; intros.
  subst; simpl in H0; intuition.

  simpl; intros.
  remember (P a) as k1.
  destruct k1.
  rewrite H in H0.
  simpl in H0.
  destruct (T_eq_dec a x).
  subst; intuition.
  eapply IHls0; eauto.
  eapply IHls0; eauto.
Qed.

Lemma filter_ok2 {T: Type} (W: BDT T) (P: T -> bool)
      (ls0 ls1: list T) (x: T) :
  ls1 = filter P ls0 -> inList W ls1 x -> inList W ls0 x.
  revert x ls1.
  induction ls0.
  simpl; intros.
  subst; simpl in *.
  auto.
  simpl; intros.
  destruct (T_eq_dec a x); auto.
  specialize (IHls0 x (filter P ls0) eq_refl).

  assert (inList W (filter P ls0) x) as k0.
  { destruct (P a).
    destruct ls1.
    congruence.
    inversion H; subst; clear H.
    simpl in H0.
    destruct (T_eq_dec a x).
    congruence.
    auto.
    subst; auto.
  }

  specialize (IHls0 k0); auto.
Qed.  


Lemma filter_partition {T: Type} (W: BDT T)
      (P: T -> bool) (xs: list T) (x: T) :
      inList W xs x = inList W (filter (fun y : T => eqb (P y) false) xs ++
                          filter (fun y : T => eqb (P y) true) xs) x.
  induction xs.
  simpl; auto.
  simpl.
  destruct (P a); simpl.
  destruct (T_eq_dec a x).
  subst; simpl.
  rewrite inList_simpl1; auto.
  rewrite inList_simpl2; auto.

  rewrite <- IHxs; auto.
Qed.  


Lemma filter_eta_equiv {T: Type} (W: BDT T)
      (f: T -> T -> bool) (ls: list T) (x: T) :
    filter (f x) ls = filter (fun y : T => eqb (f x y) true) ls.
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
Lemma filter_countOcc {T: Type} (W: BDT T)
      (P: T -> bool) (ls: list T) (x: T) :
  countOcc W ls x =
  countOcc W (filter (fun y : T => eqb (P y) false) ls) x +
  countOcc W (filter (fun y : T => eqb (P y) true) ls) x.
  induction ls; simpl; auto.

  destruct (T_eq_dec a x).
  inversion e; subst; simpl.
  destruct (P x); simpl.
  destruct (T_eq_dec x x); simpl.
  
  assert (forall a b, a + S b = S (a + b)) as k1.
  intros; omega.
  rewrite k1.
  rewrite IHls; auto.
  congruence.
  
  destruct (T_eq_dec x x); simpl.
  rewrite IHls; auto.
  congruence.

  destruct (P x); simpl.
  destruct (P a); simpl.
  destruct (T_eq_dec a x); simpl.
  congruence.
  auto.

  destruct (T_eq_dec a x); simpl.
  congruence.
  auto.

  destruct (P a); simpl.
  destruct (T_eq_dec a x); simpl.
  congruence.
  auto.

  destruct (T_eq_dec a x); simpl.
  congruence.
  auto.
Qed.  


(*** sorting lemmas *******************************)

(* if a value is less than the sorted head list, it is less than 
   anything else in the list *) 
Lemma sorted_ok_inf {T: Type} (W: BDT T)
      (f: T -> T -> bool) (X: Trans W f) 
      (qs: list T) (a x: T) :
  sorted W f (a :: qs) -> f x a -> forall y : T, inList W qs y -> f x y.  
  revert a x.
  induction qs.
  simpl; intros; congruence.
  simpl; intros.
  eapply andb_true_iff in H.
  destruct H.
  unfold Trans in X.
  
  destruct (T_eq_dec a y).
  subst.
  eapply X; eauto.

  specialize (IHqs a x H2).

  assert (f x a) as k1.
  eapply X; eauto.
  eapply IHqs; eauto.
Qed.  
  

(* the head of the sorted list is less than any other list element *)
Lemma sorted_ok_inf_S {T: Type} (W: BDT T)
      (f: T -> T -> bool) (X: Trans W f) (Y: ASymW W f)
      (ls: list T) (x0 x1: T) :
  sorted W f ls -> (hd_error ls = Some x0) -> inList W ls x1 -> f x0 x1.
Proof.
  revert x0 x1.
  induction ls; simpl.
  intros; congruence.

  intros.
  inversion H0; subst.
  clear H0.

  destruct (T_eq_dec x0 x1).
  subst; auto.
  eapply ReflW; eauto.

  destruct ls.
  simpl in H1; congruence.

  eapply andb_true_iff in H.
  destruct H as [H H2].

  assert (f t x1) as k0.
  eapply IHls; eauto.
  unfold Trans in X.
  eapply X; eauto.
Qed.  
 

Lemma sorted_cons {T: Type} (W: BDT T) (f: T -> T -> bool)
      (ls: list T) (x: T) : sorted W f (x :: ls) -> sorted W f ls.
  revert x.
  induction ls.
  simpl; intros; auto.
  simpl; intros.
  eapply andb_true_iff in H.
  intuition.
Qed.


Lemma sorted_part_lemma {T: Type} (W: BDT T)
      (f: T -> T -> bool) (X: Trans W f)
      (qs: list T) (x: T) :
  sorted W f qs ->
  (forall y, inList W qs y = true -> f x y) -> 
  qs = filter (fun y : T => eqb (f x y) true) qs
  /\ filter (fun y : T => eqb (f x y) false) qs = nil.
  revert x.
  induction qs.
  simpl; auto.

  intros.
  simpl.
  
  remember (f x a) as k0.
  
  assert (sorted W f qs) as k1.
  eapply sorted_cons; eauto.

  destruct k0.
  simpl.

  assert (forall y : T, inList W qs y = true -> f x y) as k2.
  eapply sorted_ok_inf; eauto.
   
  specialize (IHqs x k1 k2).
  destruct IHqs as [H1 H2].
  
  split.
  setoid_rewrite H1 at 1; auto.
  auto.
  
  specialize (H0 a).
  simpl in H0.
  destruct (T_eq_dec a a); try congruence.
  specialize (H0 eq_refl).
  congruence.
Qed.


Lemma sorted_part_lemma_1 {T: Type} (W: BDT T)
      (f: T -> T -> bool) (X: Trans W f)
      (qs: list T) (x: T) :
  sorted W f qs ->
  (forall y, inList W qs y = true -> f x y) -> 
  qs = filter (fun y : T => eqb (f x y) true) qs.
  intros.
  eapply sorted_part_lemma in H0; eauto; intuition.
Qed.  


Lemma sorted_part_lemma_2 {T: Type} (W: BDT T)
      (f: T -> T -> bool) (X: Trans W f)
      (qs: list T) (x: T) :
  sorted W f qs ->
  (forall y, inList W qs y = true -> f x y) -> 
  filter (fun y : T => eqb (f x y) false) qs = nil.
  intros.
  eapply sorted_part_lemma in H0; eauto; intuition.
Qed.  


Lemma sorted_ok_part {T: Type} (W: BDT T)
      (f: T -> T -> bool) (X: Trans W f) 
      (qs: list T) (x: T) :
  sorted W f qs ->
  qs = filter (fun y : T => eqb (f x y) false) qs ++
       filter (fun y : T => eqb (f x y) true) qs.

  revert x.
  induction qs.
  simpl; auto.

  intros.
  simpl.
  remember (f x a) as k0.
  
  assert (sorted W f qs) as k1.
  eapply sorted_cons; eauto.

  destruct k0.
  simpl.

  specialize (IHqs x k1).

  assert (forall y, inList W qs y = true -> f x y) as k3.
  intros; eapply sorted_ok_inf; eauto.
  
  eapply sorted_part_lemma_1 in k3; eauto.
  assert (filter (fun y : T => eqb (f x y) false) qs = nil) as k4.
  eapply sorted_part_lemma_2; eauto.
  eapply sorted_ok_inf; eauto.
  
  rewrite k4.
  simpl.
  setoid_rewrite k3 at 1.
  auto.
  
  specialize (IHqs x k1).

  setoid_rewrite IHqs at 1; auto.  
Qed.


Lemma sorted_cons_rev {T: Type} (W: BDT T) (f : T -> T -> bool)
      (ls: list T) (a x: T) : sorted W f (x :: ls) -> f a x ->
                                  sorted W f (a :: x :: ls).
  simpl; intros.
  destruct ls.
  eapply andb_true_iff.
  intuition.
  
  destruct (f a x).
  intuition.
  intuition.
Qed.

Lemma sorted_cons_rev_P {T: Type} (W: BDT T)
      (f: T -> T -> bool) (X: ASymW W f)
      (ls: list T) (a x: T) :
  sorted W f (x :: ls) -> eqb (f x a) false ->
  sorted W f (a :: x :: ls).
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


Lemma sorted_cons_rev_F {T: Type} (W: BDT T)
      (f: T -> T -> bool) 
      (ls: list T) (a x: T) :
  sorted W f (x :: ls) -> eqb (f a x) true ->
  sorted W f (a :: x :: ls).
Proof.
  intros.
  eapply sorted_cons_rev; eauto.
  eapply eqb_prop in H0; auto.
Qed.  


Lemma sorted_split_2 {T: Type} (W: BDT T)
      (f: T -> T -> bool) (ls ls1 ls2: list T) :
  ls = ls1 ++ ls2 -> 
  sorted W f (ls1 ++ ls2) -> sorted W f ls2.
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


Lemma sorted_split_1 {T: Type} (W: BDT T)
      (f: T -> T -> bool) (ls ls1 ls2: list T) :
  ls = ls1 ++ ls2 -> 
  sorted W f (ls1 ++ ls2) -> sorted W f ls1.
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


Lemma sorted_prefix_ext_1 {T: Type} (W: BDT T)
      (f: T -> T -> bool) (Z: ASymW W f)
      (ls1 ls2: list T) (a n: T) :
  eqb (f a n) false ->
  Some n = last_error ls1 -> 
  sorted W f ls1 ->
  sorted W f (a :: ls2) ->
  sorted W f (ls1 ++ a :: ls2).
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
  
Lemma last_error_def_lemma {T: Type} (ls: list T) (a: T) :
      None = last_error (a :: ls) -> False.
  revert a.
  induction ls.
  simpl; intros; congruence.

  simpl; intros.
  specialize (IHls a).
  simpl in IHls; eauto.
Qed.  


Lemma sorted_prefix_ext {T: Type} (W: BDT T) 
      (f: T -> T -> bool) (Z: ASymW W f)
      (ls1 ls2 ls3: list T) (a: T) :
  ls1 = filter (fun y : T => eqb (f a y) false) ls3 ->
  sorted W f (a :: ls2) ->
  sorted W f ls1 -> sorted W f (ls1 ++ a :: ls2).
Proof.
  revert a ls2 ls3.
  induction ls1.
  simpl; intros; subst; simpl; auto.

  intros.
  generalize H; intro H2.
 
  remember (last_error (a :: ls1)) as pn.
  destruct pn.
  
  eapply (filter_ok1 W) with (x:=t) in H2.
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
  eapply last_error_def_lemma in Heqpn. eauto.
Qed.


Lemma filter_sorted {T: Type} (W: BDT T)
      (f: T -> T -> bool) (X: Trans W f) 
      (qs ls: list T) (x: T) :
  qs = filter (f x) ls ->
  sorted W f ls -> sorted W f qs.
Proof.
  intros.
  generalize H0; intro.
  eapply (sorted_ok_part W) with (x:=x) in H0; eauto.
  rewrite H0 in H1.
  eapply sorted_split_2 in H1.
  assert (qs = (filter (fun y : T => eqb (f x y) true) ls)) as k0.
  subst.
  eapply filter_eta_equiv; eauto.
  rewrite k0; auto.
  reflexivity.
Qed.  


(*** QSorting lemmas ************************************************)

(* QSORT spec (weak) *)
Lemma qsort_set_presv {T: Type} (W: BDT T)
      (f: T -> T -> bool) (ls: list T) (x: T) :
  inList W (qsort f ls) x = inList W ls x.        
  induction ls.
  simpl; auto.
  simpl.
  rewrite <- IHls.
  generalize (qsort f ls) as xs; intro; clear IHls.

  rewrite inList_splitb.
  
  destruct (T_eq_dec a x).
  subst; simpl.
  destruct (T_eq_dec x x); auto. 
  intuition.
  simpl.
  destruct (T_eq_dec a x).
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
Lemma qsort_mset_presv {T: Type} (W: BDT T)
      (f: T -> T -> bool) (ls: list T) (x: T) :
  countOcc W (qsort f ls) x = countOcc W ls x.        
  induction ls; simpl; auto.
  
  rewrite <- IHls.
  generalize (qsort f ls) as xs; intro; clear IHls.

  rewrite countOcc_split; simpl.
  
  destruct (T_eq_dec a x).
  subst; simpl.
  assert (forall a b, a + S b = S (a + b)) as k1.
  intros; omega.
  rewrite k1.

  setoid_rewrite filter_countOcc at 3; auto.

  setoid_rewrite filter_countOcc at 3; auto.
Qed.  


(* QSORT deep spec 2 *)
Lemma qsort_sorted_ok {T: Type} (W: BDT T)
      (f: T -> T -> bool) (X: Trans W f) (Y: ASymW W f)
      (ls: list T) :
  sorted W f (qsort f ls).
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

  remember (filter (fun y : T => eqb (f a y) true) qs) as vs.
  destruct vs; auto.

  eapply filter_ok1 with (x:= t) in Heqvs.
  eapply andb_true_iff; eauto.
  split; eauto.
  eapply eqb_prop in Heqvs; auto.
  simpl.
  destruct (T_eq_dec t t); auto.
Qed.  


Lemma qsort_ok {T: Type} (W: BDT T)
      (f: T -> T -> bool) (X: ASymW W f) (Y: Trans W f)
        (ls: list T) (x0 x1: T) :
  hd_error (qsort f ls) = Some x0 -> inList W ls x1 -> f x0 x1. 
Proof.
  intros.
  assert (sorted W f (qsort f ls)).
  eapply qsort_sorted_ok; eauto.
  assert (inList W (qsort f ls) x1).
  rewrite qsort_set_presv; auto.
  revert H H1 H2.
  generalize (qsort f ls); intro qs; intros.

  eapply sorted_ok_inf_S; eauto.
Qed.  



(*** EDF *****************************************************************)
(******************* Prosa-style definitions **********************) 


Section SchedDef.

Definition instant := nat.  
Definition time := nat.
Definition duration := nat.
Definition task := nat.
Definition job_id := nat.

Record job :=
    jj { cjob_id :> job_id;
      cjob_arrival : instant;
      cjob_deadline : instant;
      cjob_cost : duration;
      cjob_task : task
    }.

  (** Equality of jobs.  *)
Definition job_T_eqb (j1 j2 : job) : bool :=
    (Nat.eqb (cjob_id j1) (cjob_id j2)) &&
    (Nat.eqb (cjob_deadline j1) (cjob_deadline j2)) &&
    (Nat.eqb (cjob_cost j1) (cjob_cost j2)) &&
    (Nat.eqb (cjob_arrival j1) (cjob_arrival j2)) &&
    (Nat.eqb (cjob_task j1) (cjob_task j2)).

Lemma job_T_eqb_eq : forall x y,
    job_T_eqb x y = true <-> @Logic.eq job x y.
  intros.
  split.
  destruct x.
  destruct y.
  unfold job_T_eqb.
  simpl.
  intros.
  repeat (eapply andb_true_iff in H; destruct H).
  eapply beq_nat_true in H.
  eapply beq_nat_true in H0.
  eapply beq_nat_true in H1.
  eapply beq_nat_true in H2.
  eapply beq_nat_true in H3.
  inversion H; subst; simpl.
  auto.
  intros.
  inversion H; subst.
  unfold job_T_eqb.
  destruct y; simpl.
  repeat (eapply andb_true_iff; split).
  eapply beq_nat_true_iff; auto.
  eapply beq_nat_true_iff; auto.
  eapply beq_nat_true_iff; auto.
  eapply beq_nat_true_iff; auto.
  eapply beq_nat_true_iff; auto.
Qed.  

Lemma job_T_eqb_eq_C : forall x y,
    job_T_eqb x y = false <-> ~ @Logic.eq job x y.
  intros.
  intuition.
  eapply job_T_eqb_eq in H0.
  rewrite H in H0.
  congruence.
  remember (job_T_eqb x y) as q.
  symmetry in Heqq.
  destruct q; auto.
  eapply job_T_eqb_eq in Heqq.
  intuition.
Qed.  
  
Lemma job_T_eq_dec :
  forall (x y: job), {x = y} + {x <> y}.
  intros.
  remember (job_T_eqb x y) as q.
  symmetry in Heqq.
  destruct q.
  eapply job_T_eqb_eq in Heqq; auto.
  right.
  eapply job_T_eqb_eq_C in Heqq; auto.
Qed.  
  
Instance job_T_BDT : BDT job.
  econstructor.
  eapply job_T_eq_dec; eauto.
  eapply job_T_eqb_eq; eauto.
Defined.
    
Definition arrival_seq := time -> list job.

Definition cost (j: job) : duration := cjob_cost j.

Definition deadline (j: job) : instant := cjob_deadline j.

Definition arrival (j: job) : instant := cjob_arrival j.

Definition abs_deadline (j: job) := cjob_deadline j.
  (* arrival j + deadline j. *)


(******** policies **************************************************)

Definition policy : Type := job -> job -> bool.

(* plain EDF policy *)
Definition edf_order : policy :=
   fun (j1 j2: job) => leb (abs_deadline j1) (abs_deadline j2). 

(* deterministic EDF policy.
   j1 has deadline earlier than j2, or, in case they have the same deadline, 
   j2 is not larger than j1 (as a unique identifier) *)
Definition dedf_order : policy :=
  fun (j1 j2: job) =>
  let d1 := abs_deadline j1
  in let d2 := abs_deadline j2                       
     in if (Nat.leb d1 d2)
        then (if (Nat.eqb d1 d2)
              then (leb (cjob_id j1) (cjob_id j2)) else true)
        else false.

Class Pol : Type := {
  rel_pol : policy ;
  rel_trans : Trans job_T_BDT rel_pol ;
  rel_asym : ASymW job_T_BDT rel_pol ;
  rel_spec : forall j0 j1, rel_pol j0 j1 ->
    abs_deadline j0 <=? abs_deadline j1                
}.                   

(*******************************************************************)

Lemma Trans_edf : Trans _ edf_order. 
  unfold Trans.
  unfold edf_order.
  intros.
  eapply Nat.leb_le in H. 
  eapply Nat.leb_le in H0.
  eapply Nat.leb_le.
  omega.
Qed.
  
Lemma ASymW_edf : ASymW _ edf_order. 
  unfold ASymW.
  unfold edf_order.
  intros x0 x1.
  generalize (abs_deadline x0).
  intro.
  generalize (abs_deadline x1).
  intros.
  eapply leb_complete_conv in H. 
  eapply leb_complete_conv in H0.
  omega.
Qed.  

Lemma Trans_dedf : Trans _ dedf_order. 
  unfold Trans.
  unfold dedf_order.
  intros.

  remember (abs_deadline x0 <=? abs_deadline x1) as q1.
  remember (abs_deadline x0 =? abs_deadline x1) as q2.
  remember (abs_deadline x1 <=? abs_deadline x2) as q3.
  remember (abs_deadline x1 =? abs_deadline x2) as q4.
  remember (abs_deadline x0 <=? abs_deadline x2) as q5.
  remember (abs_deadline x0 =? abs_deadline x2) as q6.
  remember ((cjob_id x0) <=? (cjob_id x2)) as q7.
  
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


Lemma ASymW_dedf : ASymW _ dedf_order. 
  unfold ASymW.
  unfold dedf_order.
  intros x0 x1.
  remember (abs_deadline x0) as q1.
  remember (abs_deadline x1) as q2.
  remember (cjob_id x0 <=? cjob_id x1) as q3.
  remember (cjob_id x1 <=? cjob_id x0) as q4.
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


Lemma Spec_edf :
  forall j0 j1, edf_order j0 j1 ->
                abs_deadline j0 <=? abs_deadline j1.
  intros; auto.
Qed.

Lemma Spec_dedf :
  forall j0 j1, dedf_order j0 j1 ->
                abs_deadline j0 <=? abs_deadline j1.
  unfold dedf_order; intros.
  destruct (abs_deadline j0 <=? abs_deadline j1); auto. 
Qed.


Instance EDF : Pol := {
  rel_pol := edf_order ;
  rel_trans := Trans_edf ;
  rel_asym := ASymW_edf ;
  rel_spec := Spec_edf
}.  

Instance DEDF : Pol := {
  rel_pol := dedf_order ;
  rel_trans := Trans_dedf ;
  rel_asym := ASymW_dedf ; 
  rel_spec := Spec_dedf
}.  



(*************** Scheduler state and EDF ordering *******************)

(* like ProcessorState in Prosa, extended with list of present jobs *)
Record State := ST { scheduled : option job ;
                      service : job -> nat ;
                      present : list job
                    }.                 
  
Definition pending (serv: job -> nat) (j: job) : bool :=
  if ltb (serv j) (cost j) then true else false.

Definition update_serv (serv: job -> nat)
                        (exj: option job) : job -> nat :=
  fun x => match exj with
           | Some j => if (T_eqb x j) then serv x + 1 else serv x
           | _ => serv x end.  

Definition edf_ordered (P: policy) (ls: list job) : list job :=
  qsort P ls.

Definition edf_max (P: policy) (ls: list job) : option job :=
  hd_error (edf_ordered P ls).

Definition init_state (P: policy) (arr_seq: arrival_seq) : State :=
  let arv0 := arr_seq 0
  in let exj := edf_max P arv0                    
  in ST exj (update_serv (fun _ => 0) exj) arv0.

Definition state_update (P: policy) (arr_seq: arrival_seq) 
           (t: time) (st: State) :
  State :=
  let arvs := arr_seq t
  in let npres' := arvs ++ present st
  in let serv := service st                      
  in let npres := filter (pending serv) npres'
  in let nexj := edf_max P npres      
  in let nserv := update_serv serv nexj
  in ST nexj nserv npres.


(*************** Scheduler definition *****************************)

(** Various alternatives to define the scheduler and prove its
    correctness wrt to a notion of correctness for EDF *)

(* EDF scheduler (directly defined as a function) *)
Fixpoint Sched (P: policy) (arr_seq: arrival_seq) 
         (t: time) : State :=
  match t with
  | 0 => init_state P arr_seq
  | S n => let st := Sched P arr_seq n
           in state_update P arr_seq (S n) st end.                           


(*************** Some alternatives *****************************)
(*
(* EDF scheduling relation *)
Inductive SchedRel (P: policy) (arr_seq: arrival_seq) :
  time -> State -> Prop :=
  | Sched_0 : SchedRel P arr_seq 0 init_state 
  | Sched_S : forall n st, SchedRel P arr_seq n st ->
    let st := Sched P arr_seq n                           
    in SchedRel P arr_seq (S n) (state_update P arr_seq n st).

Definition SchedFun (P: policy) (arr_seq: time -> list job) 
           (t: time) : Set
   := sig (fun st => SchedRel P arr_seq t st).

(* EDF scheduling derived from the relation *)
Definition SchedFun_proj1 (P: policy) (arr_seq: arrival_seq)
           (t: time)
           (x: SchedFun P arr_seq t) : State := proj1_sig x.
*)

(*************** Consistency requirements ***************************)

Parameter cost_ok : forall j: job, cost j > 0.

Parameter deadline_ok : forall j: job, cost j <= deadline j.


Fixpoint arrived_before (arr_seq: arrival_seq) (t: time) :
  list job :=
  match t with
  | 0 => nil
  | S n => (arr_seq n) ++ arrived_before arr_seq n end.         

(* job ids in the prefixes are unique, and the associated arrival time
   is consistent with the arrival sequence *)
Definition arr_seq_OK (arr_seq: arrival_seq) : Prop :=
  forall t, let ls0 := arrived_before arr_seq t
            in let ls1 := arr_seq t
            in let ls := ls0 ++ ls1                      
            in length ls = length (nodup T_eq_dec ls)
               /\ (forall j: job, arrival j = t <-> inList _ ls1 j).


(*************** Main properties **************************************)

(* Pointwise correctness property (in this version, incompatible with NP) *)
Definition EDF_correct (st: State) : Prop := forall j: job,
                  inList _ (present st) j ->   
                  let exj := scheduled st in 
                  exists j': job, exj = Some j'
                     /\ inList _ (present st) j'                           
                     /\ abs_deadline j' <= abs_deadline j.

(* Prosa EDF compliance property; also incompatible with NP. Local,
   but not pointwise (it applies to the schedule, not just to a state)
   *)
Definition Prosa_EDF_at (t: time)
           (sched: time -> State) :=
  forall (j: job),
      scheduled (sched t) = Some j ->
      forall (t': time) (j': job),
        t <= t' ->
        scheduled (sched t') = Some j' ->
        arrival j' <= t ->
        abs_deadline j <= abs_deadline j'.


(************** Domain-specific lemmas ***************************)
 
(* for SchedCorrect *)

Lemma max_exists (P: policy) 
      (j0: job) (ls: list job) :
  exists j1, edf_max P (j0 :: ls) = Some j1.
  unfold edf_max.
  unfold edf_ordered.

  remember (qsort P (j0 :: ls)) as ws.
  destruct ws.
  assert (~ [] = qsort P (j0 :: ls)) as k0. 
  eapply qsort_nnil_presv; eauto.
  congruence.
  simpl.
  eexists j; auto.
Qed.

Lemma max_in_list (P: policy) 
      (ls: list job) (j: job) :
  edf_max P ls = Some j -> inList _ ls j.
  unfold edf_max.
  unfold edf_ordered.

  intros.
  remember (qsort P ls) as ws.
  
  assert (inList _ ws j) as k1.
  destruct ws.
  simpl in H.
  congruence.

  simpl in H.
  inversion H; subst.
  simpl.
  destruct (job_T_eq_dec j j); auto. 
  
  rewrite <- (qsort_set_presv _ P).
  subst; auto.
Qed.

Lemma max_is_max (SP: Pol)
      (ls: list job) (j0 j1: job) :
  edf_max rel_pol ls = Some j0 -> inList _ ls j1 ->
  abs_deadline j0 <= abs_deadline j1 .
  unfold edf_max.
  unfold edf_ordered.
  intros.

  destruct SP.
  eapply leb_complete; auto.
  eapply (rel_spec0 j0 j1).
  
  eapply qsort_ok in H.
  instantiate (1:=j1) in H.
  auto.
  eapply rel_asym0.
  eapply rel_trans0.
  auto.
Qed.  


(* for Correct2Compliant *)

Lemma arr_seq_ok_lemma (arr_seq: arrival_seq) (X: arr_seq_OK arr_seq)
      (j: job) (t: time) : arrival j <> t ->
                           ~ inList _ (arr_seq t) j.
  intuition.
  unfold arr_seq_OK in X.
  specialize (X t).
  destruct X as [X1 X2].
  specialize (X2 j).
  intuition.
Qed.  

Lemma present_step_presv (P: policy) (arr_seq: arrival_seq)
        (X: arr_seq_OK arr_seq)
        (j: job) (t: time) (sched : time -> State) :
        sched = Sched P arr_seq ->
        arrival j <= t -> 
        inList _ (present (sched (S t))) j -> 
        inList _ (present (sched t)) j.
  intro.
  rewrite H.
  simpl.
  intros.
  assert (arrival j < t \/ arrival j = t) as q.
  omega.
  destruct q.
  
  assert (arrival j <> t) as k0.
  omega.
  assert (~ inList _ (arr_seq t) j) as k1.
  eapply arr_seq_ok_lemma; eauto.

  rewrite filter_app in H1.
  eapply inList_split in H1.
  destruct H1.

  eapply filter_ok2 with (ls0:= (arr_seq (S t))) in H1.
  (* apply consistency to H1 *)
  admit.
  reflexivity.

  eapply filter_ok2 with (ls0 := (present (Sched P arr_seq t))) in H1.
  auto.
  reflexivity.

  admit.
  Admitted.
(*  
  assert (inList _ (arr_seq t) j) as k2.
  eapply filter_ok2; eauto.
  congruence.

  assert (inList _ (present (Sched P arr_seq t)) j) as k2.
  eapply filter_ok2; eauto.
  auto.
Qed.
*) 

Lemma present_in_btwn (P: policy)
      (arr_seq: arrival_seq) 
      (X: arr_seq_OK arr_seq)
      (t0 t1: time) (j: job) (sched: time -> State) :
               sched = Sched P arr_seq ->  
               t0 <= t1 ->
               arrival j <= t0 ->            
               inList _ (present (sched t1)) j ->
               inList _ (present (sched t0)) j.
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
  remember (arrival j) as t.
  assert (t <= S t0) as k4.
  omega.
  specialize (IHd k2 k3 k4 H2).
  eapply present_step_presv; eauto.
  subst.
  omega.
Qed.
  
Lemma present_if_sched (P: policy) (arr_seq: arrival_seq) 
      (t: time) (j: job) (st: State) :
               st = Sched P arr_seq t ->    
               scheduled st = Some j ->
               inList _ (present st) j.
  destruct t; simpl.
  unfold init_state; simpl; intros.
  admit.
  
  destruct st. intros. inversion H; subst. simpl in *; simpl.
  admit.
Admitted. 
  
Lemma present_bf_sched (P: policy)
      (arr_seq: arrival_seq) 
      (X: arr_seq_OK arr_seq)
      (t0 t1: time) (j: job) (sched: time -> State) :
               sched = Sched P arr_seq ->  
               t0 <= t1 ->
               arrival j <= t0 ->            
               scheduled (sched t1) = Some j ->
               inList _ (present (sched t0)) j.
  intros.
  eapply present_if_sched in H2.
  eapply present_in_btwn; eauto.
  rewrite H; auto.
Qed.  


(* not used *)
(*
Lemma present_is_pending0 (P: policy) (arr_seq: arrival_seq)
      (t: time) (j: job) (st: State) :
      st = Sched P arr_seq t ->  
      inList _ (present st) j ->
      pending (service st) j.
  destruct t; simpl.
  unfold init_state; simpl.
  intros.
  destruct st; inversion H; subst; clear H; simpl in *; simpl.
  intuition.
  unfold state_update.
  intros.
  eapply filter_ok1; eauto.
  instantiate (1:= (arr_seq t ++ present (Sched P arr_seq t))).
  destruct st.
  inversion H; subst; clear H; simpl in *; simpl.
  auto.
Qed.  
  
Lemma present_is_pending (P: policy) (arr_seq: arrival_seq) 
      (t: time) (j: job) (sched: time -> State) :
      sched = Sched P arr_seq ->  
      inList _ (present (sched t)) j ->
      pending (service (sched t)) j.
  intros.
  eapply present_is_pending0; eauto.
  rewrite H; auto.
Qed.  
*)

(************** Main lemmas ******************************************)

(* Correctness of the EDF scheduler (directly defined as a function) *)
Lemma SchedCorrect (SP: Pol)
      (arr_seq: arrival_seq) 
      (K: arr_seq_OK arr_seq) :
  let P := rel_pol in
  forall (t: time) (st : State),
         st = Sched P arr_seq t ->
         EDF_correct st.
  destruct t; unfold EDF_correct.
  simpl; unfold init_state.
  simpl; intros.
  inversion H; subst.
  simpl; simpl in *.
  admit.

  intros.
  simpl in H.
  unfold state_update in H.
  simpl in H.
  destruct st.
  inversion H; subst.
  simpl; simpl in *.
  clear H.
Admitted.

(*
  remember (update_serv (service (Sched P arr_seq t))
                  (scheduled (Sched P arr_seq t))) as f1.

  remember (filter (pending f1)
                   (arr_seq t ++ present (Sched P arr_seq t))) as ls.

  destruct ls.
  simpl in H0; congruence.

  assert (exists j1, edf_max P (j0 :: ls) = Some j1) as A1.
  eapply max_exists. 

  destruct A1 as [j1 A1].
  
  econstructor 1 with (x:=j1).
  constructor; eauto.
  constructor; eauto.
  eapply max_in_list; eauto.
  eapply max_is_max; eauto.
Qed.
*)  

(* Pointwise correctness implies Prosa-style complieance *)
Lemma Correct2Compliant (P: policy) (arr_seq: arrival_seq)
      (K: arr_seq_OK arr_seq) :
  forall (t: time) (sched: time -> State)
          (E: sched = Sched P arr_seq),
    (forall st: State, st = sched t -> EDF_correct st) ->
    Prosa_EDF_at t sched.
  unfold EDF_correct.
  unfold Prosa_EDF_at.
  intros.
  specialize (H (sched t) eq_refl j').

  assert (inList _ (present (sched t)) j') as A0.
  eapply present_bf_sched; eauto.

  specialize (H A0).
  destruct H as [j1 H].
  destruct H as [A2 H].
  rewrite A2 in H0.
  destruct H as [A3 H].
  inversion H0; subst; auto.
Qed.


(* Prosa-style EDF-compliance of the scheduler *)
Lemma SchedCompliance (SP: Pol) (arr_seq: arrival_seq) 
      (K: arr_seq_OK arr_seq) :
  let P := rel_pol in
  forall (t: time), Prosa_EDF_at t (Sched P arr_seq).
  intros.
  eapply Correct2Compliant; eauto.
  intros.
  eapply SchedCorrect; eauto.
Qed.

End SchedDef.


From mathcomp Require Import ssrnat ssrbool fintype.
Require Export prosa.behavior.all.
Require Import prosa.model.task.concept. 
Require Import prosa.model.processor.ideal. 
Require Import prosa.model.schedule.edf.

Require Import mathcomp.ssreflect.eqtype.


Section ProsaInter.

(*  
Variable cost : job_id -> nat.

Variable deadline : job_id -> time.
*)
(********************************************************************)


(*
Lemma ProsaInter (arr_seq: arrival_sequence Job) : 
     let arr_seq_S := arrival_seq_translation_to_XS arr_seq  
     in sig (fun sched: schedule PState => forall t: instant, 
               sched t = state_translation_to_Prosa (XSched arr_seq_S t) 
               /\ EDF_at arr_seq sched t).            
*)


(** Relation with Prosa *)
(*
Definition task := nat.

Record job :=
    { cjob_id: nat;
      cjob_arrival : instant;
      cjob_deadline : instant;
      cjob_cost: duration;
      cjob_task: task
    }.
*)


  (** Equality of jobs.  *)
Definition eqj (j1 j2 : job) :=
    (cjob_id j1 == cjob_id j2) &&
    (cjob_deadline j1 == cjob_deadline j2) &&
    (cjob_cost j1 == cjob_cost j2) &&
    (cjob_arrival j1 == cjob_arrival j2) &&
    (cjob_task j1 == cjob_task j2).

Lemma eqjP : Equality.axiom eqj.
  Proof.
    move=> [i1 a1 d1 c1 t1] [i2 a2 d2 c2 t2].
    apply/(iffP idP)=>[|->].
    - by rewrite /eqj/==>
                 /andP[/andP[/andP[/andP[/eqP->/eqP->]/eqP->]/eqP->]/eqP->].
    - by rewrite /eqj !eqxx.
Qed.

Canonical job_eqMixin := EqMixin eqjP.
Canonical job_eqType := Eval hnf in EqType _ job_eqMixin.
  
Definition Job := job_eqType.

Definition OpJob := option_eqType Job.

Definition Prosa_arrival_seq := arrival_sequence Job.


  Program Instance ideal_instance :
    ProcessorState Job OpJob :=
    {
      (** As this is a uniprocessor model, cores are implicitly defined
          as the [unit] type containing a single element as a placeholder. *)
      scheduled_on j s (_ : unit) := s == Some j ;
      service_in j s := s == Some j;
    }.
  Next Obligation.
    rewrite /nat_of_bool.
    case: ifP H =>//= SOME /existsP[].
    by exists tt.
  Defined.


(* Definition Prosa_schedule := schedule (ideal.processor_state Job). *)
Definition Prosa_schedule := @schedule OpJob.


Lemma Job2job (j: Job) : job.
  auto.
Defined.

Lemma job2Job (j: job) : Job.
  auto.
Defined.  

Lemma Job_seq2job_list (j: seq Job) : list job.
  auto.
Defined.

(*
Lemma State2Job (st: State) : ideal.processor_state Job.
  destruct st.
  exact scheduled0.
Defined.  
*)

Lemma State2Job (st: State) : OpJob.
  destruct st.
  exact scheduled0.
Defined.  

Definition from_Prosa_arr_seq (arr_seq: Prosa_arrival_seq) :
  arrival_seq := fun t => Job_seq2job_list (arr_seq t).

Definition to_Prosa_sched (sched: time -> State) : Prosa_schedule :=
  fun t => State2Job (sched t).  

Instance JobCost_def : JobCost Job.
 exact (fun j => cjob_cost j).
Defined.

Instance JobArrival_def : JobArrival Job.
 exact (fun j => cjob_arrival j).
Defined.

Instance JobDeadline_def : JobDeadline Job.
 exact (fun j => cjob_deadline j).
Defined.

(*
Lemma leP' m n : reflect (m <= n)%coq_nat (m <= n).
Proof.
  apply: (iffP idP). Focus 2.

  elim: n. case. auto.
  intros.
  
  move: l. elim: m. auto.
  intros.
  // n _ /leq_trans->.
  
  eapply leq_trans; eauto.
  
  
  by elim: n / => // n _ /leq_trans->. 

  elim: n => [|n IHn]; first by case: m.
by rewrite leq_eqVlt ltnS => /predU1P[<- // | /IHn]; right.
Qed.
Arguments leP {m n}.
*)


(*
  (** Consider any type of jobs. *)
  Variable Job: JobType.
*)
  (** We define the ideal "processor state" as an [option Job], which means
      that it is either [Some j] (where [j] is a [Job]) or [None] (which we use
      to indicate an idle instant). *)
(*  Definition processor_state := OpJob. *)

  (** Based on this definition, we say that a given job [j] is scheduled in a
      given state [s] iff [s] is [Some j]. *)
(*  Let ideal_scheduled_at (j : Job) (s : OpJob) := s == Some j. *)

  (** Similarly, we say that a given job [j] receives service in a given state
      [s] iff [s] is [Some j]. *)
(*  Let ideal_service_in (j : Job) (s : OpJob) := s == Some j. *)

  (** Next, we connect the just-defined notion of an ideal processor state with
      the generic interface for the processor-state abstraction in Prosa by
      declaring a so-called instance of the [ProcessorState] typeclass. *)
(*
Definition scheduled_in' (K: ProcessorState Job OpJob)
           (j : Job) (s : State) : bool :=
      [exists c : unit, scheduled_on j s c].
*)

Definition EDF_at' (K: ProcessorState Job OpJob)
           (sched: Prosa_schedule) (t: instant) :=
  forall (j: Job),
      @scheduled_in Job OpJob K j (sched t) ->
      forall (t': instant) (j': Job),
        t <= t' ->
        @scheduled_in Job OpJob K j' (sched t') ->
        cjob_arrival j' <= t ->
        cjob_deadline j <= cjob_deadline j'.


Definition EDF_at_ideal 
           (sched: Prosa_schedule) (t: instant) :=
  forall (j: Job),
      [exists c: unit, sched t == Some j] ->      
      forall (t': instant) (j': Job),
        t <= t' ->
        [exists c: unit, sched t' == Some j'] ->
        cjob_arrival j' <= t ->
        cjob_deadline j <= cjob_deadline j'.


Lemma EDF_at_simpl (sched: Prosa_schedule) (t: instant) :
  EDF_at_ideal sched t ->  
  EDF_at' ideal_instance sched t.
  unfold EDF_at_ideal.
  intros.
  remember ideal_instance as A.
  destruct A.
  inversion HeqA; subst.
  eapply inj_pairT2 in H2.
 
  unfold EDF_at'. simpl.
Admitted.
  

(*
Lemma exist_aux [exists c : nat, scheduled_on j s c];
*)

Lemma ProsaInter (arr_seq: Prosa_arrival_seq) : 
     let arr_seq_S := from_Prosa_arr_seq arr_seq  
     in (* sig (fun sched: Prosa_schedule => forall t: instant, *)
        let sched := to_Prosa_sched (Sched dedf_order arr_seq_S)
        in forall t: instant, EDF_at' ideal_instance sched t.                       
(*               /\ @EDF_at' _ _ _ _ (* Job JobDeadline_def JobArrival_def OpJob *)
                          ideal_instance sched t).           *) 
  intros.

  (*  remember ideal_instance as A. *)

(*  remember (fun (j : Job) (s : OpJob) =>
              [exists c, @scheduled_on _ _ ideal_instance j s c]) as sched_in.
  assert (sched_in = @scheduled_in _ _ ideal_instance) as U1.
  auto.
*)
(*  remember (Sched dedf_order arr_seq_S) as J.
  remember (to_Prosa_sched J) as K. 
  unfold Prosa_schedule in K.
  unfold schedule in K.
*)  
  unfold Prosa_schedule.
  unfold to_Prosa_sched.

  assert (Prosa_EDF_at t (Sched dedf_order arr_seq_S)) as Q.
  eapply (SchedCompliance DEDF); eauto.
  admit.

  unfold Prosa_EDF_at in Q.

  eapply EDF_at_simpl; eauto. 
  
  unfold EDF_at_ideal.

  (*  
  destruct ideal_instance.
  assert (schedule.scheduled_in = scheduled_in) as D.
  admit.
  intro.

  destruct ideal_instance.
  
  destruct schedule.scheduled_in; eauto.
  
  setoid_rewrite D.
  
  remember ideal_instance as A.
  destruct A.
  
  intros.

  unfold scheduled_at in H, H1.

  rewrite <- U1 in H.
  rewrite <- U1 in H1.

  
  remember ideal_instance as A.
  destruct A.
  

  assert (scheduled_in = schedule.scheduled_in) as U2.
    
Check schedule.scheduled_in.
*)  

  intros.
  
  specialize (Q j).
  assert (scheduled (Sched dedf_order arr_seq_S t) = Some j) as E.
  
(*  
  subst scheduled_in.

    
  inversion HeqA; subst.
  simpl in *.
   
  unfold State2Job in H.
*)
  unfold to_Prosa_sched in sched.
  unfold State2Job in sched.
  subst sched.

  eapply elimT with (P := exists c, (fun t : instant =>
          match Sched dedf_order arr_seq_S t with
          | {| scheduled := scheduled0 |} => scheduled0
          end) t == Some j) in H.
(*                        scheduled_on j scheduled0 c) in H. *)
  Focus 2.
  simpl.
  eapply existsPP; intro; eauto.
  eapply idP.

  destruct H.

  remember (Sched dedf_order arr_seq_S t) as L.
  destruct L.
  simpl in *; simpl.
  admit.
    
  specialize (Q E t' j').

  assert ((t <= t')%coq_nat) as G.
  eapply elimT.
  instantiate (1:= t <= t').
  eapply leP.
  auto.
  
  specialize (Q G).

  assert (scheduled (Sched dedf_order arr_seq_S t') = Some j') as I.
  admit.
  
  specialize (Q I).

  unfold job_arrival in H2. unfold JobArrival_def in H2.
  assert ((arrival j' <= t)%coq_nat) as F.
  unfold arrival.
  eapply elimT.
  instantiate (1:= cjob_arrival j' <= t).
  eapply leP.
  auto.
  
  specialize (Q F).
  unfold is_true.
  
  eapply introT.  (* from ssrbool.v *)
  instantiate (1:= (abs_deadline j <= abs_deadline j')%coq_nat).
  eapply leP. (* from ssrnat.v *)

  auto.
Admitted.

  
  
(*
  unfold scheduled in Q.
  unfold scheduled_at in H1.
  

  (Job2job j)).
  
  
  unfold job_deadline.
  unfold JobDeadline_def.
  unfold abs_deadline in Q.
  intros.
  specialize (Q j).

  assert (forall (s: processor_state Job) (j: Job),
             scheduled_at j s = (s == Some j)).
  
  remember (to_Prosa_sched (Sched dedf_order arr_seq_S) t') as K.
  destruct K.
  
  unfold ideal_scheduled_at in H1.
  unfold scheduled_in in H1.
  
  
  eapply Q; eauto.
*)
  
(*

Record CJob : Type := CJ {
  cid : job_id ;
  cjob : Job ;                            
  }.

(* FIXME: fantasy cast function from Type to eqType (ssreflect). In
fact, we need to define a cast for TIjob, first defining decidable
equality, etc.. *)
Variable Type2eqType : Type -> eqType.

(* The matching 'concrete' Prosa classic-style Job type *)
Definition Job : JobType := Type2eqType CJob.

(* FIXME: to be replaced with a definition *)
Variable Job2CJob : Job -> CJob.

Definition map_Job2CJob (sq: seq Job) : list CJob :=
  map Job2CJob sq.

(* basic translation of a Prosa arrival sequence into a scheduler one,
   ignoring scheduler activations. *)
Definition arrival_seq_translation (arr_seq: arrival_sequence Job) :
  Arrival_seq :=
  fun t =>
    let tjs := map_Job2CJob (arr_seq t) in map (fun j => let x := cjob j 
        in JA (arrival_time x) (arrival_core x) (cid j) (base_job x)) tjs.

(* FIXME: to be replaced with a cast for (list core_id). *)
Variable Type2finType : forall A: Type, list A -> finType.

Definition CoreI (M: Model) := Type2finType core_id (model_cores M).

(* FIXME: to be replaced with definitions *)
Variable CoreI2core_id : forall M: Model, CoreI M -> core_id.
Variable core_id2CoreI : forall M: Model, core_id -> option (CoreI M).

*)

(*
(* Instantiation of ProcessorState *)

Definition scheduled_on_CI (j: Job)
           (st: State) : bool :=
  let i := cjob_id j 
  in match (scheduled st) with
     | Some x => Nat.eqb x i
     | _ => false end.                

Definition service_in_CI_aux  
           (j: Job) (st: State) : work :=
  match scheduled_on_CI j st with
                      | true => 1
                      | false => 0 end.              


(* The concrete processor state is given by the core environment, 
   associating core ids with core info: 
      CEnv := list (core_id * Core_info)
*)
Program Instance CState : ProcessorState Job State :=
        {
           Core := CoreI M ;  
           scheduled_on := scheduled_on_CI M ; 
           service_in := service_in_CI M ;  
        }.
Next Obligation.
Admitted.

(* the concrete Prosa schedule type *) 
Definition schedule_CI := schedule CEnv. 

(* Associates scheduler trace to Prosa schedule, up to time tm.  It
   says that for each t up to tm, there is a slice that covers t, and
   the Prosa schedule for that time is the core_env of the slice. *)
Definition match_schedule (M: Model) (arv: Arrival_seq)
           (sls: list (Slice M arv)) (sched: schedule_CI) (tm: time) : Prop :=
  forall t, t < tm ->
            exists sl, In sl sls /\
                       slice_start_time _ M arv sl <= t /\
                       slice_end_time _ M arv sl > t /\
                       core_env M (slice_sched_state _ M arv sl) = sched t.

(* Prosa relation of interest, to be defined. This should be the
   translation of the correctness statement, parametried by the policy
   in M. *)  
Variable RelationOfInterest :
  Model -> arrival_sequence Job -> schedule_CI -> time -> Prop.

(* Once RelationOfInterest is appropriately instantiated, this gives
   the statement of the refinement relation: for each Prosa arrival
   sequence and for each scheduler trace relaed to its translation,
   there is a Prosa schedule which corresponds to the trace, and which
   satisfies the relation of interest. This means that the behaviour
   of the scheduler is included in the behaviour of the Prosa model,
   i.e. that Prosa can always simulate the scheduler, or equivalently,
   that the scheduler backward-simulates the Prosa model. Once the
   Correctness therem is proved, this one could be proved on its top,
   using the translation definitions. *)
Definition Refinement (M: Model) (arr_seq: arrival_sequence Job) : Prop :=
     let arr_seq_T := arrival_seq_translation arr_seq  
     in forall schedule_prefixes: list (Slice M arr_seq_T),  
       SliceTrace M arr_seq_T schedule_prefixes ->
       let tm := end_seq_time _ M arr_seq_T schedule_prefixes 
       in exists sched: schedule_CI,
          match_schedule M arr_seq_T schedule_prefixes sched tm /\          
          forall t: time,
            t < tm ->
            RelationOfInterest M arr_seq sched t.


Definition ProsaInter (arr_seq: arrival_sequence Job) : Prop :=
     let arr_seq_T := arrival_seq_translation arr_seq  
     in exists sched: schedule_CI,
       forall t: time,
         match_schedule M arr_seq_T sched (Sched arr_seq) t /\
         EDF_at arr_seq_T sched t.     

End ProsaTr.

(* translation with the trivial activation model: the scheduler is
   activated by each job arrival. *)
(*
Definition triv_act_arrival_seq_translation
           (arr_seq: arrival_sequence Job) : Arrival_seq :=
  fun t => let tjs := arrival_seq_translation arr_seq t in
    match tjs with
    | nil => nil
    | _ => QI t :: tjs end.
*)

*)

End ProsaInter.
  
