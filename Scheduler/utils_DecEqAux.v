Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import Equalities.
Require Import Equality.

Import ListNotations.
Import Nat.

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

(*********************************************************************)

(* decidable option types *)

Definition option_T_eqb {T: Type} (X: BDT T) (x y: option T) : bool :=
  match (x, y) with
  | (Some n1, Some n2) => T_eqb n1 n2
  | (None, None) => true
  | _ => false                    
  end.   

Lemma option_T_eq_dec {T: Type} (X: BDT T) :
  forall (x y: option T), {x = y} + {x <> y}.
  intros.
  destruct x.
  - destruct y.
    + generalize (T_eq_dec t0 t1); intro k.
      destruct k as [e | e].
      {- inversion e; subst.
         left; auto. }
      {- right; congruence. }
    + right; intro; congruence.
  - destruct y.
    + right; intro; congruence.
    + auto.
Qed.      
    
Lemma option_T_eqb_eq {T: Type} (X: BDT T) : forall x y,
    option_T_eqb X x y = true <-> @Logic.eq (option T) x y.
  intros.
  destruct x.
  - destruct y.
    + intuition. 
      * unfold option_T_eqb in H.
        assert (t0 = t1) as k.
        { eapply T_eqb_eq; auto. }
        inversion k; subst; auto.
      * unfold option_T_eqb.
        inversion H; subst.
        eapply T_eqb_eq; auto.
    + intuition.
      * inversion H.
(*      * inversion H. *)
  - destruct y.
    + intuition.
      * unfold option_T_eqb in H.
        congruence.
(*      * congruence. *)
    + intuition.   
Qed.  

Instance option_T_BDT {T: Type} (X: BDT T) : BDT (option T).
  econstructor.
  eapply option_T_eq_dec; eauto.
  eapply option_T_eqb_eq; eauto.
Defined.


(*******************************************************************)

(* decidable list types *)

Fixpoint list_T_eqb {T: Type} (X: BDT T) (xs ys: list T) : bool :=
  match (xs, ys) with
  | (nil, nil) => true
  | (u :: us, v :: vs) => let b := list_T_eqb X us vs
                          in andb (T_eqb u v) b
  | (_, _) => false                                
  end.   

Lemma list_T_eq_dec {T: Type} (X: BDT T) :
  forall (x y: list T), {x = y} + {x <> y}.
  induction x; intros.
  - destruct y.
    + auto.
    + right; congruence.
  - destruct y.
    + right; congruence.
    + generalize (T_eq_dec a t0); intro k.
      specialize (IHx y).
      intuition.
      * inversion a0; subst; auto.
      * right; intro.
        inversion H; subst.
        auto.
      * right; intro.
        inversion H; subst.
        auto.
      * right; intro.
        inversion H; subst.
        auto.
Qed.

Lemma T_eqb_refl {T} (X: BDT T) (x: T) : T_eqb x x = true.
  eapply T_eqb_eq; auto.
Qed.  
  
Lemma list_T_eqb_eq {T: Type} (X: BDT T) : forall x y,
    list_T_eqb X x y = true <-> @Logic.eq (list T) x y.
  induction x; intros.
  - destruct y.
    + intuition.
    + intuition.
      * unfold list_T_eqb in H.
        congruence.
(*      * congruence. *)
  - destruct y.
    + intuition.
      * simpl in H.
        congruence.
(*      * congruence. *)
    + generalize (T_eq_dec a t0); intro k.    
      specialize (IHx y).
      intuition.
      * inversion a0; subst.
        assert (x = y) as z.
        2: { inversion z; subst; auto. }
        eapply H.
        simpl in H1.
        unfold andb in H1.
        remember (T_eqb t0 t0) as h.
        destruct h; auto.
        congruence.
      * inversion H1; subst.
        simpl.
        unfold andb.     
        remember (T_eqb t0 t0) as h.
        destruct h; auto.
        rewrite T_eqb_refl in Heqh.
        congruence.
      * simpl in H1.
        remember (T_eqb a t0) as h.
        destruct h.
        {- symmetry in Heqh.
           assert (a = t0) as k.
           { eapply T_eqb_eq; auto. }
           inversion k; subst; congruence. }
        {- simpl in H1; congruence. }
      * inversion H1; subst.
        congruence.
Qed.      
      
Instance list_T_BDT {T: Type} (X: BDT T) : BDT (list T).
  econstructor.
  eapply list_T_eq_dec; eauto.
  eapply list_T_eqb_eq; eauto.
Defined.

(*****************************************************************)

(* decidable pair types *)

Definition pair_T_eqb {T1 T2: Type} (X1: BDT T1) (X2: BDT T2)
         (x y: (T1 * T2)) : bool :=
  match (x, y) with
  | ((x1, x2), (y1, y2)) => match (T_eqb x1 y1, T_eqb x2 y2) with
                            | (true, true) => true
                            | (_, _) => false                                
  end end.   

Lemma pair_T_eq_dec {T1 T2: Type} (X1: BDT T1) (X2: BDT T2) :
  forall (x y: (T1 * T2)), {x = y} + {x <> y}.
  destruct x; intros.
  destruct y.
  generalize (T_eq_dec t0 t2); intro k1.
  generalize (T_eq_dec t1 t3); intro k2.
  destruct k1 as [e1 | e1].
  destruct k2 as [e2 | e2].
  inversion e1; subst; auto.

  right.
  inversion e1; subst.
  intuition.
  inversion H0; subst.
  auto.
  
  right.
  destruct k2.
  intuition.
  inversion e; subst.
  inversion H; subst.
  auto.

  intuition.
  inversion H; subst.
  auto.
Qed.  
    
Lemma pair_T_eqb_eq {T1 T2: Type} (X1: BDT T1) (X2: BDT T2) :
  forall x y,
     pair_T_eqb X1 X2 x y = true <-> @Logic.eq (T1 * T2) x y.
  destruct x; intros.
  destruct y.
  intuition.
  unfold pair_T_eqb in H.

  remember (T_eqb t0 t2) as k1.
  destruct k1.
  symmetry in Heqk1.
  remember (T_eqb t1 t3) as k2.
  destruct k2.
  symmetry in Heqk2.
  eapply (T_eqb_eq t0 t2) in Heqk1.
  eapply (T_eqb_eq t1 t3) in Heqk2.
  inversion Heqk1; subst; auto.
  intuition.
  intuition.
  
  unfold pair_T_eqb.
  inversion H; subst.
  rewrite T_eqb_refl.
  rewrite T_eqb_refl.
  auto.
Qed.  
  
Instance pair_T_BDT {T1 T2: Type} (X1: BDT T1) (X2: BDT T2) :
  BDT (T1 * T2).
  econstructor.
  eapply pair_T_eq_dec; eauto.
  eapply pair_T_eqb_eq; eauto.
Defined.

(********************************************************************)

Instance nat_T_BDT : BDT nat.
  econstructor.
  eapply Nat.eq_dec; eauto.
  eapply Nat.eqb_eq; eauto.
Defined.


(********************************************************************)

(* identifier types *)
Variant clus_id := LId (x: nat).
Variant aff_id := AId (x: nat).
Variant core_id := CId (x: nat).
Variant res_id := RId (x: nat).
Variant task_id := TId (x: nat).
Variant job_id := JId (x: nat).
Variant sec_id := SId (x: nat).


(****************************************************************)

Definition JId_eqb (x y: job_id) : bool :=
  match (x, y) with
  | (JId n1, JId n2) => eqb n1 n2 end.   

Lemma JId_eq_dec : forall (x y: job_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  generalize (eq_dec x x0); intro k.
  destruct k as [e | e].
  - inversion e; subst.
    left; auto.
  - right; congruence.
Qed.  

Lemma JId_eqb_eq : forall x y,
    JId_eqb x y = true <-> @Logic.eq job_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  - unfold JId_eqb in H.
    eapply eqb_eq in H.
    inversion H; subst; auto.
  - unfold JId_eqb.
    eapply Nat.eqb_eq.
    congruence.
Qed.  

Module JIdM <: BooleanDecidableType.
  Definition t := job_id.
  Definition eq :=  @Logic.eq t.
  Definition eq_dec := JId_eq_dec.
  Definition eqb := JId_eqb.
  Definition eqb_eq := JId_eqb_eq.
  Definition eq_equiv := Logic_eq_equiv t.
End JIdM.

(*****************************************************************)

Definition CId_eqb (x y: core_id) : bool :=
  match (x, y) with
  | (CId n1, CId n2) => eqb n1 n2 end.   

Lemma CId_eq_dec : forall (x y: core_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  generalize (eq_dec x x0); intro k.
  destruct k as [e | e].
  - inversion e; subst.
    left; auto.
  - right; congruence.
Qed.  

Lemma CId_eqb_eq : forall x y,
    CId_eqb x y = true <-> @Logic.eq core_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  - unfold CId_eqb in H.
    eapply eqb_eq in H.
    inversion H; subst; auto.
  - unfold CId_eqb.
    eapply Nat.eqb_eq.
    congruence.
Qed.  

Module CIdM <: BooleanDecidableType.
  Definition t := core_id.
  Definition eq :=  @Logic.eq t.
  Definition eq_dec := CId_eq_dec.
  Definition eqb := CId_eqb.
  Definition eqb_eq := CId_eqb_eq.
  Definition eq_equiv := Logic_eq_equiv t.
End CIdM.

(*****************************************************************)

Definition RId_eqb (x y: res_id) : bool :=
  match (x, y) with
  | (RId n1, RId n2) => eqb n1 n2 end.   

Lemma RId_eq_dec : forall (x y: res_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  generalize (eq_dec x x0); intro k.
  destruct k as [e | e].
  - inversion e; subst.
    left; auto.
  - right; congruence.
Qed.  

Lemma RId_eqb_eq : forall x y,
    RId_eqb x y = true <-> @Logic.eq res_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  - unfold RId_eqb in H.
    eapply eqb_eq in H.
    inversion H; subst; auto.
  - unfold RId_eqb.
    eapply Nat.eqb_eq.
    congruence.
Qed.  

Module RIdM <: BooleanDecidableType.
  Definition t := res_id.
  Definition eq :=  @Logic.eq t.
  Definition eq_dec := RId_eq_dec.
  Definition eqb := RId_eqb.
  Definition eqb_eq := RId_eqb_eq.
  Definition eq_equiv := Logic_eq_equiv t.
End RIdM.

(*****************************************************************)

Definition AId_eqb (x y: aff_id) : bool :=
  match (x, y) with
  | (AId n1, AId n2) => eqb n1 n2 end.   

Lemma AId_eq_dec : forall (x y: aff_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  generalize (eq_dec x x0); intro k.
  destruct k as [e | e].
  - inversion e; subst.
    left; auto.
  - right; congruence.
Qed.  

Lemma AId_eqb_eq : forall x y,
    AId_eqb x y = true <-> @Logic.eq aff_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  - unfold AId_eqb in H.
    eapply eqb_eq in H.
    inversion H; subst; auto.
  - unfold AId_eqb.
    eapply Nat.eqb_eq.
    congruence.
Qed.  

Module AIdM <: BooleanDecidableType.
  Definition t := aff_id.
  Definition eq :=  @Logic.eq t.
  Definition eq_dec := AId_eq_dec.
  Definition eqb := AId_eqb.
  Definition eqb_eq := AId_eqb_eq.
  Definition eq_equiv := Logic_eq_equiv t.
End AIdM.

(****************************************************************)

Definition LId_eqb (x y: clus_id) : bool :=
  match (x, y) with
  | (LId n1, LId n2) => eqb n1 n2 end.   

Lemma LId_eq_dec : forall (x y: clus_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  generalize (eq_dec x x0); intro k.
  destruct k as [e | e].
  - inversion e; subst.
    left; auto.
  - right; congruence.
Qed.  

Lemma LId_eqb_eq : forall x y,
    LId_eqb x y = true <-> @Logic.eq clus_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  - unfold LId_eqb in H.
    eapply eqb_eq in H.
    inversion H; subst; auto.
  - unfold AId_eqb.
    eapply Nat.eqb_eq.
    congruence.
Qed.  

Module LIdM <: BooleanDecidableType.
  Definition t := clus_id.
  Definition eq :=  @Logic.eq t.
  Definition eq_dec := LId_eq_dec.
  Definition eqb := LId_eqb.
  Definition eqb_eq := LId_eqb_eq.
  Definition eq_equiv := Logic_eq_equiv t.
End LIdM.

(****************************************************************)

Definition TId_eqb (x y: task_id) : bool :=
  match (x, y) with
  | (TId n1, TId n2) => eqb n1 n2 end.   

Lemma TId_eq_dec : forall (x y: task_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  generalize (eq_dec x x0); intro k.
  destruct k as [e | e].
  - inversion e; subst.
    left; auto.
  - right; congruence.
Qed.  

Lemma TId_eqb_eq : forall x y,
    TId_eqb x y = true <-> @Logic.eq task_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  - unfold TId_eqb in H.
    eapply eqb_eq in H.
    inversion H; subst; auto.
  - unfold TId_eqb.
    eapply Nat.eqb_eq.
    congruence.
Qed.  

Module TIdM <: BooleanDecidableType.
  Definition t := task_id.
  Definition eq :=  @Logic.eq t.
  Definition eq_dec := TId_eq_dec.
  Definition eqb := TId_eqb.
  Definition eqb_eq := TId_eqb_eq.
  Definition eq_equiv := Logic_eq_equiv t.
End TIdM.

(****************************************************************)

Definition SId_eqb (x y: sec_id) : bool :=
  match (x, y) with
  | (SId n1, SId n2) => eqb n1 n2 end.   

Lemma SId_eq_dec : forall (x y: sec_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  generalize (eq_dec x x0); intro k.
  destruct k as [e | e].
  - inversion e; subst.
    left; auto.
  - right; congruence.
Qed.  

Lemma SId_eqb_eq : forall x y,
    SId_eqb x y = true <-> @Logic.eq sec_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  - unfold SId_eqb in H.
    eapply eqb_eq in H.
    inversion H; subst; auto.
  - unfold SId_eqb.
    eapply Nat.eqb_eq.
    congruence.
Qed.  

Module SIdM <: BooleanDecidableType.
  Definition t := sec_id.
  Definition eq :=  @Logic.eq t.
  Definition eq_dec := SId_eq_dec.
  Definition eqb := SId_eqb.
  Definition eqb_eq := SId_eqb_eq.
  Definition eq_equiv := Logic_eq_equiv t.
End SIdM.

(******************************************************************)

Instance JId_BDT : BDT job_id.
  econstructor.
  eapply JId_eq_dec; eauto.
  eapply JId_eqb_eq; eauto.
Defined.

Instance SId_BDT : BDT sec_id.
  econstructor.
  eapply SId_eq_dec; eauto.
  eapply SId_eqb_eq; eauto.
Defined.

Instance CId_BDT : BDT core_id.
  econstructor.
  eapply CId_eq_dec; eauto.
  eapply CId_eqb_eq; eauto.
Defined.

Instance LId_BDT : BDT clus_id.
  econstructor.
  eapply LId_eq_dec; eauto.
  eapply LId_eqb_eq; eauto.
Defined.

Instance TId_BDT : BDT task_id.
  econstructor.
  eapply TId_eq_dec; eauto.
  eapply TId_eqb_eq; eauto.
Defined.

Instance AId_BDT : BDT aff_id.
  econstructor.
  eapply AId_eq_dec; eauto.
  eapply AId_eqb_eq; eauto.
Defined.

Instance RId_BDT : BDT res_id.
  econstructor.
  eapply RId_eq_dec; eauto.
  eapply RId_eqb_eq; eauto.
Defined.

Instance nat_BDT : BDT nat.
  econstructor.
  eapply Nat.eq_dec; eauto.
  eapply Nat.eqb_eq; eauto.
Qed.  

Instance bool_BDT : BDT bool.
  econstructor.
  eapply Bool.bool_dec.
  eapply Bool.eqb_true_iff; eauto.
Qed.  


(*****************************************************************)

(*
Module option_T_M (T: Typ) <: BooleanDecidableType.
  Definition t := option t.
  Definition eq :=  @Logic.eq t.
  Definition eq_dec := option_T_eq_dec.
  Definition eqb := SId_eqb.
  Definition eqb_eq := SId_eqb_eq.
  Definition eq_equiv := Logic_eq_equiv t.
End option_T_M.
*)

(* Require Import ListSet. *)
(* Require Import Eqdep. *)
(* Require Import Omega.*)
(* Require Import Eqdep FunctionalExtensionality Tactics. *)
(* Require Import JMeq.
Require Import ProofIrrelevance.
*)

(****** TO BE MOVED TO utils_LibAux.v *)

Fixpoint InList {T: Type} {X: BDT T} (ls: list T) (n: T) : bool :=
  match ls with
  | nil => false
  | x :: xs => match (T_eq_dec x n) with
               | left _ => true
               | _ => InList xs n end end.

