Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Require Import Bool.
Require Import Omega.
Require Import Lia.

Require Import utils_BaseAux.
Require Import utils_EnvAux.
Require Import input_ArrivalData.
Require Import model_DataStruct.
Require Import model_Policies.
Require Import model_DataLib.

From mathcomp Require Import ssreflect (* seq *) ssrbool.

Import ListNotations.

(*****************************************************************************)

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

Open Scope nat_scope.

Definition countOcc {T: Type} (W: BDT T) := count_occ T_eq_dec.

Lemma countOcc_split {T: Type} (W: BDT T) (ls1 ls2: list T) (x: T) :
  countOcc W (ls1 ++ ls2) x = (countOcc W ls1 x + countOcc W ls2 x).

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
  InList (ls1 ++ ls2) x -> InList ls1 x \/ InList ls2 x.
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
  (InList ls x = true) <-> In x ls.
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
  Some x = hd_error ls -> InList ls x.
  revert x.
  induction ls.
  simpl; intros; congruence.

  simpl; intros.
  inversion H; subst.
  destruct (T_eq_dec a a); auto.
Qed.  


Lemma inList_splitb {T: Type} (W: BDT T) (ls1 ls2: list T) (x: T) :
  InList (ls1 ++ ls2) x = orb (InList ls1 x) (InList ls2 x).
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
  InList (ls1 ++ x :: ls2) x = true.
  induction ls1.
  simpl; auto.
  destruct (T_eq_dec x x); auto.
  simpl.
  destruct (T_eq_dec a x); simpl; auto.
Qed.  

Lemma inList_simpl2 {T: Type} (W: BDT T) (ls1 ls2: list T) (x y: T) :
  x <> y ->   
  InList (ls1 ++ x :: ls2) y = InList (ls1 ++ ls2) y.
  induction ls1.
  simpl; intros.
  destruct (T_eq_dec x y); auto.
  congruence.
  simpl.
  destruct (T_eq_dec a y); simpl; auto.
Qed.  


Lemma last_in_list {T: Type} (W: BDT T) (ls: list T) (n: T) :
  Some n = last_error ls -> InList ls n.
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
  ls1 = filter P ls0 -> InList ls1 x -> P x.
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
  ls1 = filter P ls0 -> InList ls1 x -> InList ls0 x.
  revert x ls1.
  induction ls0.
  simpl; intros.
  subst; simpl in *.
  auto.
  simpl; intros.
  destruct (T_eq_dec a x); auto.
  specialize (IHls0 x (filter P ls0) eq_refl).

  assert (InList (filter P ls0) x) as k0.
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
      InList xs x = InList (filter (fun y : T => eqb (P y) false) xs ++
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
  sorted W f (a :: qs) -> f x a -> forall y : T, InList qs y -> f x y.  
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
  sorted W f ls -> (hd_error ls = Some x0) -> InList ls x1 -> f x0 x1.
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
  (forall y, InList qs y = true -> f x y) -> 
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

  assert (forall y : T, InList qs y = true -> f x y) as k2.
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
  (forall y, InList qs y = true -> f x y) -> 
  qs = filter (fun y : T => eqb (f x y) true) qs.
  intros.
  eapply sorted_part_lemma in H0; eauto; intuition.
Qed.  


Lemma sorted_part_lemma_2 {T: Type} (W: BDT T)
      (f: T -> T -> bool) (X: Trans W f)
      (qs: list T) (x: T) :
  sorted W f qs ->
  (forall y, InList qs y = true -> f x y) -> 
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

  assert (forall y, InList qs y = true -> f x y) as k3.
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
  InList (qsort f ls) x = InList ls x.        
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
  hd_error (qsort f ls) = Some x0 -> InList ls x1 -> f x0 x1. 
Proof.
  intros.
  assert (sorted W f (qsort f ls)).
  eapply qsort_sorted_ok; eauto.
  assert (InList (qsort f ls) x1).
  rewrite qsort_set_presv; auto.
  revert H H1 H2.
  generalize (qsort f ls); intro qs; intros.

  eapply sorted_ok_inf_S; eauto.
Qed.  

(***********************************************************************)
(***********************************************************************)


