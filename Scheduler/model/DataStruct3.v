Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 
Require Import Equalities.

Require Import Equality.
Require Import Eqdep.
Require Import Omega.
Require Import Eqdep FunctionalExtensionality Tactics.
Require Import JMeq.
Require Import ProofIrrelevance.

Require Import AuxLib.
Require Import ArrivalData.

Import ListNotations.
Import Nat.

(********************************************************************)

Variant clus_id := LId (x: nat).
Variant aff_id := AId (x: nat).
Variant core_id := CId (x: nat).
Variant res_id := RId (x: nat).
Variant task_id := TId (x: nat).
Variant job_id := JId (x: nat).
Variant sec_id := SId (x: nat).

Instance Logic_eq_equiv (T: Type) : Equivalence (@Logic.eq T).
  econstructor; eauto.
  unfold Transitive; intros.
  rewrite H; auto.
Qed.  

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

(****************************************************************)

Class BDT (T: Type) : Type := {
  T_eq_dec : forall (x y: T), {x = y} + {x <> y} ;
  T_eqb : T -> T -> bool ;
  T_eqb_eq : forall x y, T_eqb x y = true <-> @Logic.eq T x y ;
  T_eq_equiv : Equivalence (@Logic.eq T) :=
    Logic_eq_equiv T 
}.  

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

Instance nat_BDT : BDT nat.
  econstructor.
  eapply Nat.eq_dec; eauto.
  eapply Nat.eqb_eq; eauto.
Qed.  


(*********************************************************************)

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

(*******************************************************************)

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

(***********************************************************************)
(** Environment types *)

Definition nodupL {K: Type} (X: BDT K) := nodup T_eq_dec. 

Definition unoptL {V: Type} (ls: list (option V)) : list V :=
  @fold_right (list V) (option V)
  (fun x k => match x with | Some y => y :: k | _ => k end) nil ls. 


(* generic environment as association list *)
Definition Env (K V: Type) : Type := list (K * V).

(* make env from a function on a list *)
Definition mkEnv {K V: Type} (f: K -> V) (ls: list K) : Env K V :=
  map (fun x => (x, f x)) ls.

(* returns optional value *)
Fixpoint findE {K V: Type} {X: BDT K} (m: Env K V) (k: K) : option V :=
  match m with
     | nil => None
     | cons (k', x) ls => match (T_eqb k k') with
                            | true => Some x
                            | false => findE ls k
                            end               
    end.

Definition unoptE {K V} (ls: Env K (option V)) : Env K V :=
  fold_right 
  (fun x k => match x with | (i, Some y) => (i, y) :: k | _ => k end) nil ls. 

(* no-duplicates environment: picks the first entries *)
Definition nodupE {K V} {X: BDT K} (env: Env K V) : Env K V :=
  let ls := nodupL X (map fst env) in
  unoptE (map (fun x => (x, findE env x)) ls).

(* environment packaged with equality class and no-duplicates env *)
Record Envr (K V: Type) : Type := ENV {
  bdt : BDT K ;
  envr : Env K V ;
  nd_envr : Env K V := nodupE envr }.

Definition emptyE {K V: Type}: Env K V := nil.

Definition singleE {K V: Type} (z: K) (t: V) : 
   Env K V := (z, t) :: emptyE. 

(* in-place update *)
Definition updateE {K V: Type} {X: BDT K}
           (g: Env K V) (z: K) (t: V) :
    Env K V := map (fun x => if (T_eqb (fst x) z) then (fst x, t) else x) g.


(* not-in-place update *)
Definition nip_updateE {K V: Type} (g: Env K V) (z: K) (t: V) :
    Env K V := (z,t) :: g.

Definition unoptE2 {K V1 V2} (ls: Env K (V1 * option V2)) :
  GEnvr K (V1 * V2) :=
  fold_right 
    (fun x k => match x with | (i, (v, Some y)) => (i, (v, y)) :: k
                        | _ => k end) nil ls. 

(* returns optional pair *)
Fixpoint findE2 {K V: Type} {X: BDT K} (m: Env K V) (k: K) :
  option (K * V) :=
  match m with
     | nil => None
     | cons (k', x) ls => match (T_eqb k k') with
                            | true => Some (k, x)
                            | false => findE2 ls k
                            end               
    end.

(* returns value list *)
Definition findEL {K V: Type} {X: BDT K} (m: Env K V) (k: K) :
  list V :=
  map snd (filter (fun x => T_eqb k (fst x)) m).

(* make env with value lists *)
Definition mkLEnv {K V: Type} {X: BDT K} (m: Env K V) :
  Env K (list V) :=
  mkEnv (findEL m) (nodupL X (map fst m)). 

(* map updateE *)
Definition map_updateE {K V: Type} {X: BDT K}
           (g: Env K V) (zs: list K) (f: K -> V) :
  Env K V := fold_right (fun z env => updateE env z (f z)) g zs.    

(* map over env *)
Definition mapE {K V1 V2: Type} (f: V1 -> V2) (m: Env K V1) : Env K V2 :=
  let f1 := fun x : K * V1 => (fst x, f (snd x)) in   
  map f1 m. 

(* map over env, with f depending on keys *)
Definition mapEf2 {K V1 V2: Type} (f: K -> V1 -> V2) (m: Env K V1) :
  Env K V2 :=
  let f1 := fun x : K * V1 => (fst x, f (fst x) (snd x)) in   
  map f1 m. 

(**********************************************************************)

(* k is defined in env *)
Fixpoint inEnv {K V: Type} {X: BDT K} (m: Env K V) (k: K) : bool :=
  match m with
     | nil => false
     | cons (k', x) ls => match (T_eqb k k') with
                            | true => true
                            | false => inEnv ls k
                            end               
    end.

Inductive disjointE {K V: Type} {X: BDT K} (m1 m2: Env K V) : Prop :=
   disjointE1 : (forall x: K, or (findE m1 x = None) (findE m2 x = None)) -> 
                   disjointE m1 m2.

Inductive includeE {K V: Type} {X: BDT K} (m1 m2: Env K V) : Prop :=
  includeE1 : (forall x: K, or (findE m1 x = None)
                                 (findE m1 x = findE m2 x)) -> 
                   includeE m1 m2.

(* Check list_eq_dec *)
Definition env_OK {K V: Type} {X: BDT K} (m: Env K V) : bool :=
  let ls := map fst m in
  let ms := nodupL X ls in
  match (list_T_eq_dec X ls ms) with
  | left _ => true
  | right _ => false
  end.             

Definition env_OK_prop {K V: Type} (m: Env K V) : Prop :=
  let ls := map fst m in
  NoDup ls.

(***********************************************************************)

(*** Monads *)

Class Monad (M: Type -> Type) : Type := {
  Ret : forall {A: Type}, A -> M A ;
  Bind : forall {A B: Type}, M A -> (A -> M B) -> M B ;

  BindRet_simpl1 {A B: Type} : 
    forall (a: A) (f: A -> M B), Bind (Ret a) f = f a ;

  BindRet_simpl2 {A B: Type} :
    forall (x: M A), Bind x Ret = x ;

  Bind_assoc {A B C: Type} : forall (x: M A) (f1: A -> M B)
                                    (f2: B -> M C),
    Bind (Bind x f1) f2 = Bind x (fun v => Bind (f1 v) f2) ;  
  
  Seq : forall {A B: Type}, M A -> M B -> M B :=
    fun _ _ x y => Bind x (fun _ => y) ;
  
  Lift : forall {A B: Type}, (A -> B) -> M A -> M B :=
    fun _ _ f x => let g := fun y => Ret (f y) in Bind x g                     
}.  

Notation "A >>= F" := (Bind A F) (at level 42, left associativity).

Notation "A >> B" := (Seq A B) (at level 42, left associativity).

Notation "'do' X <- A ; B" := (Bind A (fun X => B))
          (at level 200, X ident, A at level 100, B at level 200).

(*********************************************************************)

Variant RS (A: Type) := OK (a: A) | Error (s: option nat). 

Definition RS_Ret : forall {A: Type}, A -> RS A := fun _ x => OK _ x.  

Definition RS_Bind {A B: Type } (x: RS A) (f: A -> RS B) : RS B :=
  match x with
  | OK _ a => f a
  | Error _ n => Error B n end.                  
                                                  
Lemma RS_BindRet_simpl1 {A B: Type} : 
    forall (a: A) (f: A -> RS B), RS_Bind (RS_Ret a) f = f a.
  intros; eauto.
Qed.

Lemma RS_BindRet_simpl2 {A B: Type} :
    forall (x: RS A), RS_Bind x RS_Ret = x.
  intros; destruct x; eauto.
Qed.  
  
Lemma RS_Bind_assoc {A B C: Type} :
  forall (x: RS A) (f1: A -> RS B) (f2: B -> RS C),
    RS_Bind (RS_Bind x f1) f2 = RS_Bind x (fun v => RS_Bind (f1 v) f2).  
  intros; destruct x; eauto.
Qed.  

Instance RS_Monad : Monad RS := {|
  Ret := @RS_Ret ;
  Bind := @RS_Bind ;
  BindRet_simpl1 := @RS_BindRet_simpl1 ;
  BindRet_simpl2 := @RS_BindRet_simpl2 ;
  Bind_assoc := @RS_Bind_assoc
  |}.

Definition RS_fold {A B: Type} (f: A -> B) (b: B) (x: RS A) : B :=
  match x with
  | OK _ a => f a
  | _ => b
  end.         

Definition RS_fold2 {A B: Type} (f: A -> B) (g: nat -> B) (b: B)
           (x: RS A) : B :=
  match x with
  | OK _ a => f a
  | Error _ (Some n) => g n
  | _ => b                        
  end.         

Definition RS_Lift1 {A B S: Type} :
  (A -> B) -> RS (A * S) -> RS (B * S) :=
  fun f x => match x with
             | OK _ (a, s) => OK (B * S) (f a, s)
             | Error _ z => Error (B * S) z end.                    

Definition RS_Lift2 {A S1 S2: Type} :
  (S1 -> S2) -> RS (A * S1) -> RS (A * S2) :=
  fun f x => match x with
             | OK _ (a, s) => OK (A * S2) (a, f s)
             | Error _ z => Error (A * S2) z end.                    


(*********************************************************************)

Definition option_Ret : forall {A: Type}, A -> option A :=
  fun _ x => Some x.  

Definition option_Bind {A B: Type }
           (x: option A) (f: A -> option B) : option B :=
  match x with
  | Some a => f a
  | None => None end.                  
                                                  
Lemma option_BindRet_simpl1 {A B: Type} : 
    forall (a: A) (f: A -> option B), option_Bind (option_Ret a) f = f a.
  intros; eauto.
Qed.

Lemma option_BindRet_simpl2 {A B: Type} :
    forall (x: option A), option_Bind x option_Ret = x.
  intros; destruct x; eauto.
Qed.  
  
Lemma option_Bind_assoc {A B C: Type} :
  forall (x: option A) (f1: A -> option B) (f2: B -> option C),
    option_Bind (option_Bind x f1) f2 =
    option_Bind x (fun v => option_Bind (f1 v) f2).  
  intros; destruct x; eauto.
Qed.  

Instance option_Monad : Monad option := {|
  Ret := @option_Ret ;
  Bind := @option_Bind ;
  BindRet_simpl1 := @option_BindRet_simpl1 ;
  BindRet_simpl2 := @option_BindRet_simpl2 ;
  Bind_assoc := @option_Bind_assoc
  |}.

Definition option_fold {A B: Type} (f: A -> B) (b: B)
           (x: option A) : B :=
  match x with
  | Some a => f a
  | _ => b
  end.         


(*********************************************************************)

Definition SM (T A: Type) := T -> RS (A * T).

Definition SM_Ret {S A: Type} (a: A) : SM S A :=
  fun x => OK (A * S) (a, x).

Definition SM_Bind {S A B: Type} : SM S A -> (A -> SM S B) -> SM S B :=
  fun x f s => match (x s) with
             | OK _ (a, s') => f a s'
             | Error _ z => Error (B * S) z end.                     

Definition RunState {S A: Type} (m : SM S A) (s : S)  : option S :=
   match m s with 
   | Error _ _ => None 
   | OK _ (_, s') => Some s'
   end. 

Definition put {S: Type} (s : S) : SM S unit :=
  fun _ => OK _ (tt, s).

Definition get {S: Type} : SM S S :=
  fun s => OK _ (s, s).

Definition modify {S: Type} (f : S -> S) : SM S unit :=
  SM_Bind get (fun s => put (f s)).


Lemma SM_BindRet_simpl1 {S A B: Type} : forall (a: A) (f: A -> SM S B),
    SM_Bind (SM_Ret a) f = f a.
  intros; auto.
Qed.

Require Import FunctionalExtensionality.

Lemma SM_BindRet_simpl2 {S A B: Type} : forall (x: SM S A),
    SM_Bind x SM_Ret = x.
  intros.
  unfold SM_Bind, SM_Ret.
  eapply functional_extensionality; intro.
  destruct (x x0); eauto.
  destruct a; eauto.
Qed.

Lemma SM_Bind_assoc {S A B C: Type} : forall (x: SM S A)
                                    (f1: A -> SM S B) (f2: B -> SM S C),
    SM_Bind (SM_Bind x f1) f2 = SM_Bind x (fun v => SM_Bind (f1 v) f2).
  intros.
  unfold SM_Bind.
  eapply functional_extensionality; intro.
  destruct (x x0); auto.
  destruct a; eauto.
Qed.  

Instance SM_Monad {S: Type} : Monad (SM S) := {|
  Ret := @SM_Ret S ;
  Bind := @SM_Bind S ;
  BindRet_simpl1 := @SM_BindRet_simpl1 S ;
  BindRet_simpl2 := @SM_BindRet_simpl2 S ;
  Bind_assoc := @SM_Bind_assoc S
  |}.

Lemma Seq_assoc {S A B C: Type} : forall (v1: SM S A)
                                         (v2: SM S B) (v3: SM S C),
    v1 >> v2 >> v3 = v1 >> (v2 >> v3).
  unfold Seq.
  intros; eapply Bind_assoc.
Qed.  

(*********************************************************************)

Definition updateE_opt {K V: Type} {X: BDT K} 
           (g: Env K V) (z: K) (t: option V) :
  Env K V := match t with
             | Some v => updateE g z v
             | _ => g end.                    

Definition updateE_RS {K V: Type} {X: BDT K} 
           (g: Env K V) (z: K) (t: RS V) :
  Env K V := match t with
             | OK _ v => updateE g z v
             | _ => g end.                    

(* map_updateE with options *) 
Definition map_updateE_opt {K V: Type} {X: BDT K}
           (g: Env K V) (zs: list K) (f: K -> option V) :
  Env K V := fold_right (fun z env => updateE_opt env z (f z)) g zs.    

Definition map_updateE_RS {K V: Type} {X: BDT K}
           (g: Env K V) (zs: list K) (f: K -> RS V) :
  Env K V := fold_right (fun z env => updateE_RS env z (f z)) g zs.    

Definition unoptKeyE {K V} (ls: Env (option K) V) : Env K V :=
  fold_right 
  (fun x k => match x with | (Some i, y) => (i, y) :: k | _ => k end) nil ls. 

Definition opt_bind_env {K V1 V2: Type} {X: BDT K} (env: Env K V1)
           (f: V1 -> option V2) : K -> (option V2) :=
  fun (j: K) => match (findE env j) with
                   | Some ji => f ji
                   | None => None
                   end. 

Definition opt_mapE {A B} (f: A -> option B) (env: GEnvr A B) : Env A B :=
  map (fun x => match (f (fst x)) with
                       | Some y => (fst x, y)
                       | _ => x end) env.

(*******************************************************************)

(*
Definition mapE {A V1 V2: Type} (f: V1 -> V2) (m: GEnvr A V1) : GEnvr A V2 :=
  let f1 := fun x : A * V1 => (fst x, f (snd x)) in   
  map f1 m. 

Definition mapE2 {V1 V2: Type} (f: nat -> V1 -> V2) (m: Envr V1) : Envr V2 :=
  let f1 := fun x : nat * V1 => (fst x, f (fst x) (snd x)) in   
  map f1 m. 

Definition unoptionE {K V} (ls: GEnvr K (option V)) : GEnvr K V :=
  fold_right 
  (fun x k => match x with | (i, Some y) => (i, y) :: k | _ => k end) nil ls. 

Definition nodupE {A} (env: Envr A) : Envr A :=
  let ls := nodupN (map fst env) in
  unoptionE (map (fun x => (x, findE env x)) ls).

Definition map_updateEO {K V: Type} (g: Env K V) (zs: list K)
           (f: K -> option V) :
  Env K V := fold_right (fun z env => updateEO env z (f z)) g zs.    


Definition unoptionE2 {K V1 V2} (ls: GEnvr K (V1 * option V2)) :
  GEnvr K (V1 * V2) :=
  fold_right 
    (fun x k => match x with | (i, (v, Some y)) => (i, (v, y)) :: k
                        | _ => k end) nil ls. 


Definition updateEO {V: Type} (g: Envr V) (z: nat) (t: option V) :
  Envr V := map (fun x => match (Nat.eqb (fst x) z, t) with
                          | (true, Some v) => (fst x, v)
                          | _ => x end) g.                      


Definition unoptionRevE {K V} (ls: GEnvr (option K) V) : GEnvr K V :=
  fold_right 
  (fun x k => match x with | (Some i, y) => (i, y) :: k | _ => k end) nil ls. 


Definition opt_bind_env {V1 V2: Type} (env: Envr V1)
           (f: V1 -> option V2) : nat -> (option V2) :=
  fun (j: nat) => match (findE env j) with
                   | Some ji => f ji
                   | None => None
                   end. 

*)

Definition PMapToEnv {A B} (f: A -> option B) (ls: list A) : Env A B :=
  unoptE (map (fun x => (x, f x)) ls). 

Definition LMapToLEnv {A B} (f: A -> list B) (ls: list A) :
  Env A (list B) :=
  fold_right (fun x y => (x, f x) :: y) nil ls.

Definition LEnvToEnv {A B} (env: Env A (list B)) : Env A B :=
  concat (map (fun x => map (fun y => ((fst x), y)) (snd x)) env).

Definition LMapToEnv {A B} (f: A -> list B) (ls: list A) : Env A B :=
  LEnvToEnv (LMapToLEnv f ls).

Definition Map2ToEnv2 {A1 A2 B} (f: A1 -> A2 -> B)
           (ls1: list A1) (ls2: list A2) : Env A1 (Env A2 B) :=
  map (fun x => (x, map (fun y => (y, f x y)) ls2)) ls1.

Definition findLMap {K A B} {X: BDT K}
           (f: A -> Env K B) (x: A) (y: K) : option B :=
  findE (f x) y.

Definition findE4PMap {K A B} {X: BDT K}
           (f: A -> option K) (env: Env K B) (x: A) :
  option B := match (f x) with
              | Some y => findE env y  
              | _ => None end.

(******************************************************************)

Definition compare_option (m1 m2: option nat) :
  option comparison := match (m1, m2) with
                | (Some x1, Some x2) => Some (compare x1 x2)
                | _ => None
                end.         

Definition Map_permute {A B} (ls: list (A * B)) : list (B * A) :=
  map (fun x => (snd x, fst x)) ls.

Definition Map_flip {A B C} (f: A -> B -> C) : B -> A -> C :=
  fun y x => f x y.

Definition LMap_flatten {A B} (f: A -> list B) (ls: list A) : list B :=
  fold_right (fun x y => (f x) ++ y) nil ls.

Definition LMap2_flatten {A1 A2 B} (f: A1 -> A2 -> list B)
           (ls1: list A1) (ls2: list A2) : list B :=
  concat (map (fun f => LMap_flatten f ls2)
              (fold_right (fun x y => [f x] ++ y) nil ls1)).

Definition opt_map {A} (f: A -> option A) (ls: list A) : list A :=
  map (fun x => match (f x) with
                       | Some y => y
                       | _ => x end) ls.

Fixpoint zip {A B} (ls1: list A) (ls2: list B) : list (A * B) :=
  match (ls1, ls2) with
  | (x :: xs, y :: ys) => (x, y) :: zip xs ys
  | _ => nil
  end.         

(* quick sort *)
Fixpoint qsort {A} (f: A -> A -> bool) (ls: list A) : list A :=
  match ls with
  | nil => nil
  | x :: xs => let ys := qsort f xs in 
               let xs1 := filter (fun y => Bool.eqb (f x y) true) ys in
               let xs2 := filter (fun y => Bool.eqb (f x y) false) ys in
               xs1 ++ (x :: xs2) end.

Definition compareP {A} (f: A -> option nat) (x y: A)
           (k: comparison) : comparison :=
  match (f x, f y) with
  | (Some v, Some w) => compare v w
  | (Some v, None) => Lt
  | (None, Some w) => Gt
  | (None, None) => k
  end.                    
  
Definition comparePP {A} (ff: option (A -> option nat)) (x y: A)
           (k: comparison) : comparison :=
  match ff with
  | None => k
  | Some f => compareP f x y k
  end.                   

Definition compareB {A} (f: A -> nat) (x y: A) : comparison :=
  compare (f x) (f y).                    

Definition compareF {A} (f: A -> nat) (x y: A)
           (k: comparison) : comparison :=
  let v := compareB f x y in
  match v with
  | Eq => k
  | _ => v
  end.         

(*********************************************************************)
(*********************************************************************)

(* cluster extended with mutable data: the active tasks and the
   remaining task budget (used in task budget-based policies such as
   TDMA). The budget is meant to be the same for all the active
   tasks. In the usual TDMA, there is a single active task at each
   time. *)
Record Cluster_info : Type := CLS {
  (* 1 *)                                
  cluster : Cluster ;
  (* 2 *)
  active_tasks : list task_id ;
  (* 3 *)
  task_rem_budget : option duration ;
}.                            

(* Execution data: used to identify what is executing, job id and task
   id, both optional. With TDMA, the task id may be defined while the
   job id is not.  *)
Record TJ_info : Type := TJI {
   tj_job : option job_id ;
   tj_task : option task_id ;                          
 }.                            

(* mutable core data: cluster; speed; exec data; locally received 
   service *)
Record Core_info : Type := CFI {
   core_cluster : clus_id ;            (* 1 *)
   core_speed : nat ;                     (* 2 *)                           
   tjob : TJ_info ;                       (* 3 *)
   running_service : duration ;           (* 4 *)
 }.

(* resource extended with mutable data. ri_locked: says whether the
   resource is locked and in case, by which job and from which time
   (lock request granting time). history (for trace consistency
   checking): list of relase notifications annotated with received
   service of the releasing job at release time. *)
Record Res_info : Type := RFI {
   ri_res : Resource ;
                              
   ri_locked : option (job_id * time) ;

   release_history : list (NotMs * duration) ;
 }.                             

(* task extended with mutable data *)
Record Task_info : Type := TKI {
  (* 1: the task *)                             
  tk_task : Task ;
                               
  (* 2: affinities associated with the task (clusters can be derived,
      and so the cores on which the task can run) *)
  task_affinities : list affinity_id ;  

  (* 3: used for task-based policies; defined for the task clusters,
    to allow for partitioned TDMA *)
  task_priority : cluster_id -> option nat ; 

  (* 4: full budget (used in TDMA); defined for all and only the
     task clusters *)
  task_budget : cluster_id -> option duration ;   
  }.


(* JOB-RELATED DATA *)

(* the type of the lock request info of a job: that is, the request,
   the request time, and received service at request time (unvaried at
   granting time) *) 
Definition ReqInfo : Type := (list ReqMs * (time * duration)).

(* lock manager info. *)
Record Lock_info : Type := LFI {
  (* 1: notice, all access requests must come at the same time *)    
  li_lock_reqs : option ReqInfo ; 

  (* 2: lock request history - needed for consistency checking *)
  li_request_history : list ReqInfo ;

  (* 3: locked resources, with granting time *) 
  li_held_locks : list (res_id * time) ;

  (* 4: concurrently blocked jobs; needed for priority inheritance
     protocols *)
  li_concur_jobs : list job_id ;
  }.                               

(* scheduling manager info *)
Record Sched_info : Type := SFI {
  (* 1: core on which the job is either arrived, or on which it needs
        to start execution; only used to forbid job-level migration *)
  si_assigned_core : option core_id ;  

  (* 2 : affinity to which the job is assigned (notice: this needs to
         be unique and exclusive; given two jobs, either they can run
         on the same set of cores, or the sets they can run on are
         disjoint) *)
  si_affinity : aff_id ;

  (* 3: cluster to which the job is assigned *)
  si_designated_cluster : clus_id ;
    
  (* 4: job priority, as used with job-based policies *)
  si_job_priority : option nat ;
  
  (* 5: full job budget, as used with RR *)
  si_job_budget : option duration ;  
  }.                              

(* time manager info *)
Record Time_info : Type := TMI {
  (* 1: last enqueing time (to define priority in RR) *)
  tm_last_ready : option instant ;

  (* 2: remaining budget (used in RR) *)
  tm_rem_budget : option duration ;  
  
  (* 3: received service (used to define priority in LLF) *)
  tm_service : duration ;
  }.


(* Critical section priority, used in locking protocols *)
Variant LPPS := PSNil
                | NP (s: Sched_info) (b: bool)  
                | PSBoost (s: Sched_info) (b: bool) 
                | PSInherit (s: Sched_info) (b: bool).


(* Job extended with scheduling info *)
Record Job_info : Type := JFI {
  (* 1: immutable job data *)
  job : Job ;

  (* 2: job arrival synchronised with the scheduling cycle *) 
  sync_arrival : instant ;

  (* MUTABLE *)
  (* 3: SCHEDULING MANAGER *)
  sched_info : Sched_info ;                            

  (* 4: LOCK MANAGED *)
  lock_info : Lock_info ;
 
  (* 5: TIME MANAGER *)
  time_info : Time_info ; 
  
  (* 7: SCHEDULING AND LOCK MANAGER *)
  crs_sched_info : LPPS
}.                     

Record TimeMod : Type := TMM {
(* 1: clock *)
  tmm_SchedTime : instant ;

(* 2: preceeding slice duration *)
  tmm_LastSlice : duration ;

(* 3: next activation *)
  tmm_NextActBound : duration ;                         
}.                             

(***** MODEL POLICIES *************************************************)

(*** ARCHITECTURE *****************************************************)

(** Multicore and scheduling architecture: cores, partitioned by
   affinities, partitioned by clusters. Clusters induce partitioned
   scheduling, affinities do not. *)
Record Arch : Type := AA {
  (* 1: core list *)
  arch_core_list : list core_id ;  
  (* 2: maps cores to affinities *)
  arch_core2affinity : core_id -> aff_id ;
  (* 3: maps affinities to clusters *)
  arch_affinity2cluster : aff_id -> clus_id ;  
}. 

(* NOTE: we consider two variants of partitioning with respect to
  global resources. One, based on clusters, gives cluster
  scheduling. The other one constrains global scheduling using
  affinities. *)

(*** ACTIVATION POLICY *********************************************)

(* gives the next scheduler activation (relative time), based on
   current time, processor state and activation events *)

Definition JEnv : Type -> Type := Env job_id.
Definition TEnv : Type -> Type := Env task_id.
Definition CEnv : Type -> Type := Env core_id.
Definition LEnv : Type -> Type := Env clus_id.
Definition AEnv : Type -> Type := Env aff_id.
Definition SEnv : Type -> Type := Env sec_id.
Definition REnv : Type -> Type := Env res_id.


Definition activs_type := list (job_id * list (time * time)).

Definition ActBoundPol : Type := CEnv Job_info ->
                                 activs_type -> time -> duration.

Definition EventActPol : Type := time -> act_type -> bool.

Record ActPol : Type := {
  act_bound_pol : ActBoundPol ;
  event_act_pol : EventActPol 
 }. 


(*** SCHEDULING POLICIES *********************************************)

(* task scheduling policies; TDMA requires clusters *)
Variant TPSpec := TDMA (bdg: clus_id -> option duration)
                 | FP (prt: task_id -> clus_id -> option nat)
                 | NoTP.

(* job scheduling policies *)
Variant JPSpec := FCFS | EDF
                 | LLF | RR (bdg: task_id -> clus_id -> option duration). 

(* Scheduling policy record *)
Record SchedPol : Type := SchedP { 
                              task_pol : TPSpec ;
                              job_pol : JPSpec ;
  }.                              

(* wrappers and auxiliary definitions *)

Definition No2Map : task_id -> clus_id -> option nat := fun _ _ => None.

Definition NoMap : nat -> option nat := fun _ => None.

(* includes task policy info and clustering info *)
Record TaskPolicy := TSP {
       task_priority_asgnm : task_id -> clus_id -> option nat ;
       task_budget_asgnm : clus_id -> option nat ;
       init_active_tasks : clus_id -> list task_id ;
}.       

Definition NoTaskPolicy (fc: clus_id -> list task_id) :
  TaskPolicy := TSP No2Map (fun _ => None) fc.

(* includes job policy info *)
Record JobPolicy := JSP {
       job_priority_asgnm : job_id -> option nat ;
       job_budget_asgnm : job_id -> option nat ;
}.       

(* defines the task priority in the scheduler state *)
Definition mk_state_task_priority (TP: TPSpec) :
  task_id -> clus_id -> option nat :=
    match TP with
    | TDMA _ => fun _ _ => Some 1   (* check whether neeeded *)
    | FP prt => prt
    | NoTP => No2Map end.


(*** LOCKING PROTOCOL ***********************************************)

(* order on clusters; explicitly needed only in locking protocols *)
Definition ClusterPol : Type := clus_id -> nat.

(* protocol_pre: defines priority for lock requests; protocol_post:
   defines job priority in critical section *)
Record LockProtocol : Type := LP {
  (* 1 *)                                
  lp_cluster_pol : ClusterPol ;
  (* 2 *)                                
  lp_protocol_pre : Job_info -> Job_info -> option bool ;
  (* 3 *)
  lp_protocol_post : JEnv Job_info -> job_id -> option Job_info ;
  
  (* computed *)
(*  lp_protocol_post_env : JEnv Job_info -> job_id -> JEnv :=
      fun env i => updateEO env i (lp_protocol_post env i) ;  *)
  }.

Definition cluster_id : clus_id -> nat :=
  fun x => match x with LId n => n end.
  
Definition NoLP : LockProtocol :=
  LP cluster_id (fun _ _ => None) findE.

Definition NPTrivLP : LockProtocol :=
  LP cluster_id (fun _ _ => None)
     (fun env x => match (findE env x) with
                   | None => None   
                   | Some ji => 
                     match ji with
                     | JFI v1 v2 v3 v4 v5 v6 =>
                         Some (JFI v1 v2 v3 v4 v5 (NP v3 false)) end end).  


(*** MIGRATION POLICIES ********************************************)

(* load balancing policy, mapping jobs to targets (either clusters,
   affinities or cores), relying on TC (an env for tasks), CC
   (associates each target with the number of scheduled jobs for each
   task), and the current target assignment. *)
Definition MigrPol (T: Type) : Type :=
  forall (TC: list (task_id * list T))
           (CC: list (T * list (task_id * nat)))
           (ls: list (job_id * (task_id * T))),
    job_id -> option T.

Definition ClusterMigrPol := MigrPol clus_id.
Definition AffinityMigrPol := MigrPol affinity_id.
Definition CoreMigrPol := MigrPol core_id.

Record LoadBalPol : Type := LBPol {
                                cluster_migr_pol : ClusterMigrPol ;
                                affinity_migr_pol : AffinityMigrPol ;
                                core_migr_pol : CoreMigrPol ;
                                }.

(* trivial balancing policy *)
Definition noMigration T : MigrPol T := fun _ _ ls j => 
      findE (map (fun x => (fst x, snd (snd x))) ls) j.           

(*
(* specialization of the target balancing policy *)
Definition TargetReAssgn (gg: TEnv Task_info -> list (task_id * list nat))
           (ff: Job_info -> nat)
           (P: MigrPol nat) (tenv: TEnv Task_info) (env: JEnv Job_info)
           (cs: list nat) (ts: list task_id) : job_id -> option nat :=
  P (gg tenv) (TargetCount ff env cs ts) (TargetAssgn ff env).

Definition TargetReAssgnP (gg: TEnv -> list (task_id * list nat))
           (ff: Job_info -> option nat)
           (P: MigrPol nat) (tenv: TEnv) (env: JEnv)
           (cs: list nat) (ts: list task_id) : job_id -> option nat :=
  P (gg tenv) (TargetCountP ff env cs ts) (TargetAssgnP ff env).

Definition SFI_cluster_update (si: Sched_info)
           (x: clus_id) : Sched_info :=
  match si with
  | SFI z1 z2 z3 z4 z5 => SFI z1 z2 x z4 z5 end.

Definition SFI_affinity_update (si: Sched_info)
           (x: aff_id) : Sched_info :=
  match si with
  | SFI z1 z2 z3 z4 z5 => SFI z1 x z3 z4 z5 end.  

Definition SFI_core_update (si: Sched_info)
           (x: option core_id) : Sched_info :=
  match si with
  | SFI z1 z2 z3 z4 z5 => SFI x z2 z3 z4 z5 end.  

(* migrate jobs according to partial policy f (currently not used) *)
Definition AbsTargetMigrate (hh: Sched_info -> nat -> Sched_info)
           (env: JEnv) (f: job_id -> option nat) : JEnv :=
  let g := (fun x => match (f x, findE env x) with
                    | (Some y, Some (JFI x1 x2 x3 x4 x5 x6 x7)) =>
                         Some (JFI x1 x2 (hh x3 y) x4 x5 x6 x7)
                    | _ => None end) in       
  opt_mapE g env.

Definition AbsTargetMigrateP (hh: Sched_info -> option nat -> Sched_info)
           (env: JEnv) (f: job_id -> option nat) : JEnv :=
  let g := (fun x => match (findE env x) with
                    | (Some (JFI x1 x2 x3 x4 x5 x6 x7)) =>
                         Some (JFI x1 x2 (hh x3 (f x)) x4 x5 x6 x7)
                    | _ => None end) in       
  opt_mapE g env.

Definition ClusterReAssgn (A: Arch) :=
  let ff := arch_affinity2cluster A
  in TargetReAssgn (TaskClusters ff) designated_cluster.

Definition CoreReAssgn (A: Arch) (lenv: LEnv) :=
             let ff := arch_affinity2cluster A
             in TargetReAssgnP (TaskCores ff lenv) assigned_core.

(* concrete application of the balancing policiy P *)
Definition ClusterMigrate (A: Arch) (P: ClusterMigrPol)
           (tenv: TEnv) (env: JEnv)
           (cs: list cluster_id) (ts: list task_id) : JEnv :=
  AbsTargetMigrate SFI_cluster_update env (ClusterReAssgn A P tenv env cs ts).

Definition AffinityMigrate (A: Arch) (P: AffinityMigrPol)
           (tenv: TEnv) (env: JEnv)
           (cs: list aff_id) (ts: list task_id) : JEnv :=
  AbsTargetMigrate SFI_affinity_update env (ClusterReAssgn A P tenv env cs ts).

Definition CoreMigrate (A: Arch) (P: CoreMigrPol) (lenv: LEnv)
           (tenv: TEnv) (env: JEnv)
           (cs: list core_id) (ts: list task_id) : JEnv :=
  AbsTargetMigrateP SFI_core_update env (CoreReAssgn A lenv P tenv env cs ts).
*)


(***** THE MODEL including the static information **********************)

Variant Algo : Type := V1 | V2 | V3 | V4 | V5.

(* model providing the immutable information about the policies, and
   by associating identifiers with values (for clusters, tasks, and
   resources). environments are key-value association lists (we
   enforce no duplicates). *)
Record Model : Type := MM {
  (* 1 - 3 *)
  model_cluster_env : LEnv Cluster ;
  model_task_env : TEnv Task ;
  model_resource_env : REnv Resource ;
  (* 4 *)                           
  model_arch : Arch ;
  (* 5 *)
  model_activation_pol : ActPol ;
  (* 6 *)
  model_scheduling_pol : SchedPol ;
  (* 7 *)
  model_lock_protocol : LockProtocol ;
  (* 8 *)
  model_load_balancing_pol : LoadBalPol ;
  (* 9 *)
  model_algorithm : Algo ;
  
  (* derived *) 
  model_task_pol : TPSpec := task_pol model_scheduling_pol ;
  model_job_pol : JPSpec := job_pol model_scheduling_pol ;  
  model_core_list := arch_core_list model_arch ;
  model_core2affinity := arch_core2affinity model_arch ;
  model_affinity2cluster := arch_affinity2cluster model_arch ;
 
  model_core2cluster : core_id -> clus_id :=
    fun x => model_affinity2cluster (model_core2affinity x) ;
  
(*  model_cores : list core_id := nodupN model_core_list ; *)
(*  model_clusters : list clus_id := nodupN (map fst model_cluster_env) ; *)
(*  model_tasks : list task_id := nodupN (map fst model_task_env) ; *)
(*  model_resources : list res_id := nodupN (map fst model_resource_env) ; *)

  model_affinities := nodupN (concat
              (map snd (mapE cluster_affinities model_cluster_env))) ;
  
  tasks : task_id -> option Task := findE model_task_env ;
(*  resources : res_id -> option Resource := findE model_resource_env ; *)

  LockPPre := lp_protocol_pre model_lock_protocol ;
  LockPPost := lp_protocol_post model_lock_protocol ;
  model_cluster_pol := lp_cluster_pol model_lock_protocol ;
}. 


(*********************************************************************)

(** record tags *)

(* useful? *)
(* Variant RTag := ClusterT | CoreT | ResT | TaskT | LockT | SchedT
                | TimeT | JobT | StateT | FrameT.
 *)

(* Critical section priority, used in locking protocols 
Variant LPPS := PSNil | NP (b: bool)
                | PSBoost (b: bool) | PSInherit (b: bool).
*)

Variant ClusT := L_cluster | L_active | L_budget.

(* 3 task, 4 job *)
Variant CoreT := C_cluster | C_task | C_job | C_service | C_speed. 

Variant ResT := R_resource | R_locked | R_hist. 

Variant TaskT := T_task | T_affinities | T_priority | T_budget.

(* concurrently blocked can be computed *)
Variant LockT := LK_reqs | LK_held | LK_concur | LK_req_hist. 

Variant SchedT := SJ_core | SJ_affinity | SJ_cluster
                  | SJ_priority | SJ_budget.

Variant TimeT := TM_last | TM_budget | TM_service.

(* job and sync_arrival packed together; td_info not needed *) 
Variant JobT := J_job | J_arrival | J_sched | J_lock | J_time | J_csec.

Variant StateT := ST_t | ST_j | ST_c | ST_l
                  | ST_r | ST_tm.

(**************************************************************)

Variant RTag : nat -> Type :=
  clusT  : RTag 0
| coreT  : RTag 0
| resT   : RTag 0
| taskT  : RTag 0
| lockT  : RTag 0
| schedT : RTag 0
| timeT  : RTag 0 
| jobT   : RTag 1
| stateT : RTag 2.

Variant FTag0 : RTag 0 -> Type :=
  L0_cluster    : FTag0 clusT
| L0_active     : FTag0 clusT
| L0_budget     : FTag0 clusT 
| C0_cluster    : FTag0 coreT 
| C0_task       : FTag0 coreT 
| C0_job        : FTag0 coreT 
| C0_service    : FTag0 coreT 
| C0_speed      : FTag0 coreT 
| R0_resource   : FTag0 resT 
| R0_locked     : FTag0 resT 
| R0_hist       : FTag0 resT 
| T0_task       : FTag0 taskT  
| T0_affinities : FTag0 taskT  
| T0_priority   : FTag0 taskT  
| T0_budget     : FTag0 taskT  
| LK0_reqs      : FTag0 lockT 
| LK0_held      : FTag0 lockT 
| LK0_concur    : FTag0 lockT 
| LK0_req_hist  : FTag0 lockT 
| SJ0_core      : FTag0 schedT 
| SJ0_affinity  : FTag0 schedT 
| SJ0_cluster   : FTag0 schedT 
| SJ0_priority  : FTag0 schedT 
| SJ0_budget    : FTag0 schedT 
| TM0_last      : FTag0 timeT   
| TM0_budget    : FTag0 timeT  
| TM0_service   : FTag0 timeT.

Variant FTag1 : RTag 1 -> Type :=
  J1_job       : FTag1 jobT  
| J1_sched     : FTag1 jobT  
| J1_lock      : FTag1 jobT  
| J1_time      : FTag1 jobT  
| J1_csec      : FTag1 jobT.  

Variant FTag2 : RTag 2 -> Type :=
  ST2_t   : FTag2 stateT  
| ST2_j   : FTag2 stateT  
| ST2_c   : FTag2 stateT  
| ST2_l   : FTag2 stateT  
| ST2_r   : FTag2 stateT  
| ST2_tm  : FTag2 stateT.

Definition FTag0_map (r: RTag 0) (x: FTag0 r) : Type :=
  match x with 
  | L0_cluster    => LEnv Cluster
  | L0_active     => LEnv (list task_id)                  
  | L0_budget     => LEnv (option duration)
  | C0_cluster    => CEnv clus_id
  | C0_task       => CEnv (option task_id)
  | C0_job        => CEnv (option job_id)
  | C0_service    => CEnv duration
  | C0_speed      => CEnv nat
  | R0_resource   => REnv Resource
  | R0_locked     => REnv (list (job_id * time))
  | R0_hist       => REnv (list (NotMs * duration))
  | T0_task       => TEnv Task
  | T0_affinities => TEnv (list aff_id) 
  | T0_priority   => TEnv (clus_id -> option nat)
  | T0_budget     => TEnv (clus_id -> option duration)
  | LK0_reqs      => JEnv (option ReqInfo)
  | LK0_held      => JEnv (list res_id * time)
  | LK0_concur    => JEnv (list job_id)
  | LK0_req_hist  => JEnv (list ReqInfo)
  | SJ0_core      => JEnv (option core_id)
  | SJ0_affinity  => JEnv aff_id
  | SJ0_cluster   => JEnv clus_id
  | SJ0_priority  => JEnv (option nat)
  | SJ0_budget    => JEnv (option duration)
  | TM0_last      => JEnv (option instant)  
  | TM0_budget    => JEnv (option duration)
  | TM0_service   => JEnv duration end.

Inductive GField (TT: Type) (F: TT -> Type) : Type :=
  FLD (c: TT) (x: F c).

Definition update_GField (TT: Type) (X: BDT TT) (F: TT -> Type)
           (x0: TT) (f: F x0 -> F x0) 
           (v: GField TT F) : GField TT F :=
 match v with
 | FLD _ _ c x1 =>
         match (T_eq_dec _ c) with
         | left e =>
             let x2 := eq_rect_r (fun c0 : TT => F c0) x1 e in
             FLD TT F x0 (f x2)
         | right _ => FLD TT F c x1
         end
 end.

Definition GField0 (r: RTag 0) := GField (FTag0 r) (FTag0_map r).

Definition RTag_eqb (n: nat) (x y: RTag n) : bool :=
  match (x, y) with
  | (clusT, clusT) => true
  | (coreT, coreT) => true
  | (resT, resT) => true
  | (taskT, taskT) => true
  | (lockT, lockT) => true
  | (schedT, schedT) => true
  | (timeT, timeT) => true
  | (jobT, jobT) => true
  | (stateT, stateT) => true
  | _ => false
  end.   

Lemma RTag_eq_dec (n: nat) : forall (x y: RTag n), {x = y} + {x <> y}.
  destruct x;
  dependent destruction y; intuition; try (right; congruence).
Qed.

Lemma RTag_eqb_eq (n: nat) : forall x y,
    RTag_eqb n x y = true <-> @Logic.eq (RTag n) x y.
  destruct x;
  dependent destruction y; intuition; eauto ; (try congruence).
Qed.  

Instance RTag_BDT (n: nat) : BDT (RTag n).
  econstructor.
  eapply RTag_eq_dec; eauto.
  eapply RTag_eqb_eq; eauto.
Qed.

Definition FTag0_eqb (r: RTag 0) (x y: FTag0 r) : bool :=
  match (x, y) with
  | (L0_cluster, L0_cluster)    => true
  | (L0_active, L0_active)     => true                   
  | (L0_budget, L0_budget)     => true 
  | (C0_cluster, C0_cluster)    => true 
  | (C0_task, C0_task)       => true 
  | (C0_job, C0_job)        => true
  | (C0_service, C0_service)    => true 
  | (C0_speed, C0_speed)      => true 
  | (R0_resource, R0_resource)   => true
  | (R0_locked, R0_locked)     => true
  | (R0_hist, R0_hist)       => true 
  | (T0_task, T0_task)       => true 
  | (T0_affinities, T0_affinities) => true 
  | (T0_priority, T0_priority)   => true 
  | (T0_budget, T0_budget)     => true 
  | (LK0_reqs, LK0_reqs) => true
  | (LK0_held, LK0_held) => true
  | (LK0_concur, LK0_concur) => true
  | (LK0_req_hist, LK0_req_hist) => true
  | (SJ0_core, SJ0_core) => true
  | (SJ0_affinity, SJ0_affinity) => true
  | (SJ0_cluster, SJ0_cluster) => true
  | (SJ0_priority, SJ0_priority) => true
  | (SJ0_budget, SJ0_budget) => true
  | (TM0_last, TM0_last) => true
  | (TM0_budget, TM0_budget ) => true
  | (TM0_service, TM0_service) => true
  | _ => false
  end.   

Lemma FTag0_eq_dec (r: RTag 0) : forall (x y: FTag0 r), {x = y} + {x <> y}.
  destruct x;
  dependent destruction y; intuition; try (right; congruence).
Qed.

Lemma FTag0_eqb_eq (r: RTag 0) : forall x y,
    FTag0_eqb r x y = true <-> @Logic.eq (FTag0 r) x y.
  destruct x;
  dependent destruction y; intuition; eauto ; (try congruence).
Qed.  

Instance FTag0_BDT (r: RTag 0) : BDT (FTag0 r).
  econstructor.
  eapply FTag0_eq_dec; eauto.
  eapply FTag0_eqb_eq; eauto.
Qed.

Definition update_GField0 (r: RTag 0) :
  forall (x0: FTag0 r) (f: FTag0_map r x0 -> FTag0_map r x0) 
           (v: GField0 r), GField0 r :=
  update_GField (FTag0 r) (FTag0_BDT r) (FTag0_map r).

Record Clus_Rec := L_R {
  L_cluster_f    : GField0 clusT ;
  L_active_f     : GField0 clusT ;
  L_budget_f     : GField0 clusT ;
}.

Record Core_Rec := C_R {
  C_cluster_f    : GField0 coreT ;
  C_task_f       : GField0 coreT ;
  C_job_f        : GField0 coreT ;
  C_service_f    : GField0 coreT ;
  C_speed_f      : GField0 coreT ;
}.

Record Res_Rec := R_R {
  R_resource_f   : GField0 resT ;
  R_locked_f     : GField0 resT ;
  R_hist_f       : GField0 resT ;
}.                      

Record Task_Rec := T_R {
  T_task_f       : GField0 taskT ; 
  T_affinities_f : GField0 taskT ;  
  T_priority_f   : GField0 taskT ; 
  T_budget_f     : GField0 taskT ; 
}.                       

Record Lock_Rec := LK_R {
  LK_reqs_f     : GField0 lockT ;
  LK_held_f     : GField0 lockT ;
  LK_concur_f   : GField0 lockT ;
  LK_req_hist_f : GField0 lockT ;                       
}.                       

Record Sched_Rec := SJ_R {
  SJ_core_f      : GField0 schedT ;
  SJ_affinity_f  : GField0 schedT ;
  SJ_cluster_f   : GField0 schedT ;
  SJ_priority_f  : GField0 schedT ;
  SJ_budget_f    : GField0 schedT ;

}.         

Record Time_Rec := TM_R {
  TM_last_f      : GField0 timeT ;   
  TM_budget_f    : GField0 timeT ; 
  TM_service_f   : GField0 timeT ;
}.                       

Definition Lock_Trafo (x0: FTag0 lockT)
           (f: FTag0_map lockT x0 -> FTag0_map lockT x0)
           (lr: Lock_Rec) : Lock_Rec :=
  let f1 := update_GField0 lockT x0 f 
  in match lr with
     | LK_R x1 x2 x3 x4 =>
          LK_R (f1 x1) (f1 x2) (f1 x3) (f1 x4) end.

Definition FTag1_map (r: RTag 1) (x: FTag1 r) : Type :=
  match x with 
  | J1_job   => JEnv (Job * instant)  
  | J1_sched => Sched_Rec 
  | J1_lock  => Lock_Rec   
  | J1_time  => Time_Rec   
  | J1_csec  => Sched_Rec 
end.

Definition FTag1_eqb (r: RTag 1) (x y: FTag1 r) : bool :=
  match (x, y) with
  | (J1_job, J1_job)     => true
  | (J1_sched, J1_sched) => true                   
  | (J1_lock, J1_lock)   => true 
  | (J1_time, J1_time)   => true        
  | (J1_csec, J1_csec)   => true
  | _ => false
  end.       

Definition GField1 (r: RTag 1) := GField (FTag1 r) (FTag1_map r).

Definition FTag2_map (r: RTag 2) (x: FTag2 r) : Type :=
  match x with 
  | ST2_t   => Task_Rec 
  | ST2_j   => GField1 jobT  
  | ST2_c   => Core_Rec 
  | ST2_l   => Clus_Rec  
  | ST2_r   => Res_Rec   
  | ST2_tm  => TimeMod
end.

Definition FTag2_eqb (r: RTag 2) (x y: FTag2 r) : bool :=
  match (x, y) with
  | (ST2_t, ST2_t)     => true
  | (ST2_j, ST2_j)     => true
  | (ST2_c, ST2_c)     => true
  | (ST2_l, ST2_l)     => true
  | (ST2_r, ST2_r)     => true
  | (ST2_tm, ST2_tm)     => true
  | _ => false
  end.       

Definition GField2 (r: RTag 2) := GField (FTag2 r) (FTag2_map r).

Lemma FTag1_eq_dec (r: RTag 1) : forall (x y: FTag1 r), {x = y} + {x <> y}.
  destruct x;
  dependent destruction y; intuition; try (right; congruence).
Qed.

Lemma FTag1_eqb_eq (r: RTag 1) : forall x y,
    FTag1_eqb r x y = true <-> @Logic.eq (FTag1 r) x y.
  destruct x;
  dependent destruction y; intuition; eauto ; (try congruence).
Qed.  

Instance FTag1_BDT (r: RTag 1) : BDT (FTag1 r).
  econstructor.
  eapply FTag1_eq_dec; eauto.
  eapply FTag1_eqb_eq; eauto.
Qed.

Lemma FTag2_eq_dec (r: RTag 2) : forall (x y: FTag2 r), {x = y} + {x <> y}.
  destruct x;
  dependent destruction y; intuition; try (right; congruence).
Qed.

Lemma FTag2_eqb_eq (r: RTag 2) : forall x y,
    FTag2_eqb r x y = true <-> @Logic.eq (FTag2 r) x y.
  destruct x;
  dependent destruction y; intuition; eauto ; (try congruence).
Qed.  

Instance FTag2_BDT (r: RTag 2) : BDT (FTag2 r).
  econstructor.
  eapply FTag2_eq_dec; eauto.
  eapply FTag2_eqb_eq; eauto.
Qed.

Record Job_Rec := J_R {
  J_job_f       : GField1 jobT ; 
  J_arrival_f   : GField1 jobT ; 
  J_sched_f     : GField1 jobT ; 
  J_lock_f      : GField1 jobT ; 
  J_time_f      : GField1 jobT ; 
  J_csec_f      : GField1 jobT ; 
}.

Record State_Rec := ST_R {
  ST_t_f   : GField2 stateT ;  
  ST_j_f   : GField2 stateT ; 
  ST_c_f   : GField2 stateT ; 
  ST_l_f   : GField2 stateT ;  
  ST_r_f   : GField2 stateT ;  
  ST_tm_f  : GField2 stateT ;
}.


Variable chg2 : JEnv (list res_id * time) -> JEnv (list res_id * time).

Variable lck : Lock_Rec.

Definition chg2_trafo := Lock_Trafo LK0_held chg2 lck.

(*******************************************************************)

Inductive HField (TT: Type) (F: TT -> Type) (c: TT) : Type :=
  HFLD (x: F c).

Definition update_HField' (TT: Type) (X: BDT TT) (F: TT -> Type)
           (c0: TT) (f: F c0 -> F c0) 
           (c1: TT) (v: HField TT F c1) : HField TT F c1.
  destruct v.
  destruct X.
  specialize (T_eq_dec0 c0 c1).
  destruct T_eq_dec0.
  rewrite <- e in x.
  rewrite <- e.
  exact (HFLD _ _ _ (f x)).
  exact (HFLD _ _ _ x).
Defined.  
  
Definition update_HField (TT: Type) (X: BDT TT) (F: TT -> Type)
           (c0: TT) (f: F c0 -> F c0) 
           (c1: TT) (v: HField TT F c1) : HField TT F c1 :=
 match v with
 | HFLD _ _ _ x =>
   match (T_eq_dec c0 c1) with
   | left e =>
     let x0 := eq_rect_r (fun c2 : TT => F c2) x e  (* turns x to c0 *)
     in eq_rect c0 (fun c2 : TT => HField TT F c2)  (* turns _ to c1 *)
                (HFLD TT F c0 (f x0)) c1 e          
   | right _ => HFLD TT F c1 x end
 end.

Definition HField0 (r: RTag 0) := HField (FTag0 r) (FTag0_map r).

Definition HField1 (r: RTag 1) := HField (FTag1 r) (FTag1_map r).

Definition HField2 (r: RTag 2) := HField (FTag2 r) (FTag2_map r).

Definition update_HField0 (r: RTag 0) :
  forall (x0: FTag0 r) (f: FTag0_map r x0 -> FTag0_map r x0) 
         (x1: FTag0 r) (v: HField0 r x1), HField0 r x1 :=
  update_HField (FTag0 r) (FTag0_BDT r) (FTag0_map r).


Record Clus_HRec := L_HR {
  L_cluster_hf    : HField0 clusT L0_cluster ;
  L_active_hf     : HField0 clusT L0_active ;
  L_budget_hf     : HField0 clusT L0_budget ;
}.

Definition Clus_HTrafo (x0: FTag0 clusT)
           (f: FTag0_map clusT x0 -> FTag0_map clusT x0)
           (lr: Clus_HRec) : Clus_HRec :=
  let f1 := update_HField0 clusT x0 f 
  in match lr with
     | L_HR x1 x2 x3 =>
          L_HR (f1 L0_cluster x1) (f1 L0_active x2) (f1 L0_budget x3) end.



(*********************************************************************)
(*********************************************************************)

Variant FTag : forall n: nat, RTag n -> Type :=
  L1_cluster : FTag 1 clusT
| L1_active  : FTag 1 clusT
| L1_budget  : FTag 1 clusT 
| C1_cluster : FTag 1 coreT 
| C1_task    : FTag 1 coreT 
| C1_job     : FTag 1 coreT 
| C1_service : FTag 1 coreT 
| C1_speed   : FTag 1 coreT 
| R1_resource : FTag 1 resT 
| R1_locked   : FTag 1 resT 
| R1_hist     : FTag 1 resT 
| T1_task       : FTag 1 taskT  
| T1_affinities : FTag 1 taskT  
| T1_priority   : FTag 1 taskT  
| T1_budget     : FTag 1 taskT  
| LK0_reqs      : FTag 0 lockT 
| LK0_held      : FTag 0 lockT 
| LK0_concur    : FTag 0 lockT 
| LK0_req_hist  : FTag 0 lockT 
| SJ0_core      : FTag 0 schedT 
| SJ0_affinity  : FTag 0 schedT 
| SJ0_cluster   : FTag 0 schedT 
| SJ0_priority  : FTag 0 schedT 
| SJ0_budget    : FTag 0 schedT 
| TM0_last      : FTag 0 timeT   
| TM0_budget    : FTag 0 timeT  
| TM0_service   : FTag 0 timeT 
| J1_job       : FTag 1 jobT  
| J1_arrival   : FTag 1 jobT  
| J1_sched     : FTag 1 jobT  
| J1_lock      : FTag 1 jobT  
| J1_time      : FTag 1 jobT  
| J1_csec      : FTag 1 jobT  
| ST2_t   : FTag 2 stateT  
| ST2_j   : FTag 2 stateT  
| ST2_c   : FTag 2 stateT  
| ST2_l   : FTag 2 stateT  
| ST2_r   : FTag 2 stateT  
| ST2_tm  : FTag 2 stateT.


Fixpoint FTag_map (n: nat) (r: RTag n) (x: FTag r) {struct n} : Type :=
  match x with 
    L1_cluster => LEnv Cluster
  | L1_active  => LEnv (list task_id)                  
  | L1_budget  => LEnv (option duration)
  | C1_cluster => CEnv clus_id
  | C1_task    => CEnv (option task_id)
  | C1_job     => CEnv (option job_id)
  | C1_service => CEnv duration
  | C1_speed   => CEnv nat
  | R1_resource => REnv Resource
  | R1_locked   => REnv (list (job_id * time))
  | R1_hist     => REnv (list (NotMs * duration))
  | T1_task       => TEnv Task
  | T1_affinities => TEnv (list aff_id) 
  | T1_priority   => TEnv (clus_id -> option nat)
  | T1_budget     => TEnv (clus_id -> option duration)
  | LK1_reqs      => JEnv (option ReqInfo)
  | LK1_held      => JEnv (list res_id * time)
  | LK1_concur    => JEnv (list job_id)
  | LK1_req_hist  => JEnv (list ReqInfo)
  | SJ1_core      => JEnv (option core_id)
  | SJ1_affinity  => JEnv aff_id
  | SJ1_cluster   => JEnv clus_id
  | SJ1_priority  => JEnv (option nat)
  | SJ1_budget    => JEnv (option duration)
  | TM1_last      => JEnv (option instant)  
  | TM1_budget    => JEnv (option duration)
  | TM1_service   => JEnv duration
  | J1_job        => GField (FTag jobT) (FTag_map jobT)
  | _ => bool end.
                            
  | J1_arrival   : FTag jobT 
  | J1_sched     : FTag jobT 
  | J1_lock      : FTag jobT 
  | J1_time      : FTag jobT 
  | J1_csec      : FTag jobT 
| ST1_t   : FTag stateT 
| ST1_j   : FTag stateT 
| ST1_c   : FTag stateT 
| ST1_l   : FTag stateT 
| ST1_r   : FTag stateT 
| ST1_tm  : FTag stateT.
                      



(**************************************************************)

Inductive GField (TT FT: Type) (c: TT) : Type :=
  FLD (x: FT).

Definition EField (TT ID FT: Type) (c: TT) : Type := 
  GField TT (Env ID FT) c. 

Definition updt_field (TT FT: Type) (f: FT -> FT) (c: TT)
           (x: GField TT FT c) : GField TT FT c :=
  match x with
  | FLD _ _ _ y => FLD TT FT c (f y) end.  

(*************************************************************)

Inductive GField2 (TT FT: Type) : Type :=
  FLD2 (x: FT) (c: TT).

Definition EField2 (TT ID FT: Type) : Type := 
  GField2 TT (Env ID FT). 

Definition updt_field2 (TT FT: Type) (X: BDT TT) (f: FT -> FT) (c: TT)
           (x: GField2 TT FT) : GField2 TT FT :=
  match x with
  | FLD2 _ _ y c0 => if (T_eqb c c0) then FLD2 TT FT (f y) c0 else x end.  

(* equality here does not make sense. *)
Definition updt_field3 (TT FT: Type) (f: FT -> FT) (c: TT)
           (x: GField2 TT FT) : GField2 TT FT :=
  match x with
  | FLD2 _ _ y c0 => match (c = c0) with
                     | eq_refl => FLD2 TT FT (f y) c0 end end.  

(******************)

Inductive GField4 (TT: Type) (F: TT -> Type) : Type :=
  FLD4 (c: TT) (x: F c).

Lemma updt_field4 (TT: Type) (X: BDT TT) (F: TT -> Type)
           (tr: sigT (fun (c: TT) => F c -> F c)) 
           (x: GField4 TT F) : GField4 TT F.
  destruct tr.
  destruct x.
  destruct X.
  specialize (T_eq_dec0 x0 c).
  destruct T_eq_dec0.
  Show Proof.
  rewrite <- e in x.
  exact (FLD4 _ _ x0 (f x)).
  exact (FLD4 _ _ c x).
  Show Proof.
Defined.

Definition updt_field4a (TT: Type) (X: BDT TT) (F: TT -> Type)
           (tr: sigT (fun (c: TT) => F c -> F c)) 
           (x: GField4 TT F) : GField4 TT F :=
 let (x0, f) := tr in
 match x with
 | FLD4 _ _ c x1 =>
         match (T_eq_dec _ c) with
         | left e =>
             let x2 := eq_rect_r (fun c0 : TT => F c0) x1 e in
             FLD4 TT F x0 (f x2)
         | right _ => FLD4 TT F c x1
         end
 end.
  
(******************)

Inductive HField (R: Type) (TT: R -> Type)
          (F: forall r, TT r -> Type) : Type :=
    HFLD (r: R) (c: TT r) (x: F r c).

Lemma updt_fieldH (R: Type) (X: BDT R) (TT: R -> Type)
          (Y: forall r, BDT (TT r))
          (F: forall r, TT r -> Type)
           (tr: sigT (fun (r: R) => sigT (fun (c: TT r) => F r c -> F r c)))
           (x: HField R TT F) : HField R TT F.
  destruct tr.
  destruct s.
  destruct x.
  destruct X.
  specialize (T_eq_dec0 x0 r).
  destruct T_eq_dec0.
  - inversion e; subst.
    specialize (Y r).
    destruct Y.
    specialize (T_eq_dec0 x1 c).
    destruct T_eq_dec0.
    + rewrite e in f.
      exact (HFLD _ _ _ r c (f x)). 
    + exact (HFLD _ _ _ r c x).
  - exact (HFLD _ _ _ r c x).
Show Proof.    
Defined.

Definition updt_fieldH1 (R: Type) (X: BDT R) (TT: R -> Type)
          (Y: forall r, BDT (TT r))
          (F: forall r, TT r -> Type)
           (tr: sigT (fun (r: R) => sigT (fun (c: TT r) => F r c -> F r c)))
           (x: HField R TT F) : HField R TT F :=
let (x0, s) := tr in
 let (x1, f) := s in
 match x with
 | HFLD _ _ _ r c x2 =>
         match (T_eq_dec x0 r) with 
         | left e =>
             let X0 :=
               match e in (_ = y) return (y = r -> HField R TT F) with
               | Logic.eq_refl =>
                   fun H : x0 = r =>
                   (fun H0 : x0 = r =>
                    let H1 : x0 = r := H0 in
                    eq_rect_r (fun _ : R => HField R TT F)
                      (eq_rect_r
                         (fun x3 : R =>
                          forall x4 : TT x3,
                          (F x3 x4 -> F x3 x4) -> x3 = r -> HField R TT F)
                         (fun (x3 : TT r) (f0 : F r x3 -> F r x3) (_ : r = r)
                          =>
                              match (@T_eq_dec (TT r) (Y r) x3 c) with   
                              | left e0 =>
                                  let f1 :=
                                    eq_rect x3
                                      (fun x4 : TT r => F r x4 -> F r x4) f0 c
                                      e0 in
                                  HFLD R TT F r c (f1 x2)
                              | right _ => HFLD R TT F r c x2
                              end) e x1 f H0) H1) H
               end in
             X0 Logic.eq_refl
         | right _ => HFLD R TT F r c x2
         end
     end.
  
Inductive PPP : Type -> Type :=
   pp1 : PPP bool
 | pp2 : PPP bool
 | pp3 : PPP nat
 | pp4 : PPP unit
 | pp5 : PPP (list nat).

Definition chechit (x: PPP bool) : nat :=
  match x with
  | pp1 => 1
  | pp2 => 2
  | _ => 3 end.           
                                     


(*
Definition updt_field3a (TT FT: Type) (f: FT -> FT) (c: TT)
           (x: GField2 TT FT) : GField2 TT FT.
refine(
  match x with
  | FLD2 _ _ y c0 => (fun (pf: c = c0) => match pf in (_ = c0) with
                                          | eq_refl => FLD2 TT FT (f y) c0 end) _ end).
exact Logic.eq_refl.

Check eq_refl.
Print Reflexive. 
Print Logic.eq.

  exact eq_refl.
*)


(*
Lemma updt_field4b (TT: Type) (X: BDT TT) (F: TT -> Type)
           (tr: sigT (fun (c: TT) => F c -> F c)) 
           (x: GField3 TT F) : GField3 TT F.
  destruct tr.
  destruct x.
  destruct X.
  remember (T_eqb0 x0 c) as e.
  destruct e.
  destruct T_eq_dec0.
  Show Proof.
  rewrite <- e in x.
  exact (FLD3 _ _ x0 (f x)).
  exact (FLD3 _ _ c x).
  Show Proof.
Defined.


Definition updt_field4 (TT: Type) (F: TT -> Type)
           (tr: sigT (fun (c: TT) => F c -> F c)) 
           (x: GField3 TT F) : GField3 TT F :=
  match (x, tr) return (_ = _ -> GField3 TT F) with
  | (FLD3 _ _ c0 y, existT _ c f) =>
    (fun (pf: c0 = c) => match pf with
                     | eq_refl => FLD3 TT F c0 (f y) end) end eq_refl.  
 *)
                 
(*************************************************************)

Definition ClusField (T: Type) (t: ClusT) :=
  EField ClusT clus_id (Env clus_id T) t.

Definition CoreField (T: Type) (t: CoreT) :=
  EField CoreT core_id (Env core_id T) t.

Definition ResField (T: Type) (t: ResT) :=
  EField ResT res_id (Env res_id T) t.

Definition TaskField (T: Type) (t: TaskT) :=
  EField TaskT task_id (Env task_id T) t.

Definition LockField (T: Type) (t: LockT) :=
  EField LockT job_id (Env job_id T) t.

Definition SchedField (T: Type) (t: SchedT) :=
  EField SchedT job_id (Env job_id T) t.

Definition TimeField (T: Type) (t: TimeT) :=
  EField TimeT job_id (Env job_id T) t.

Record Lock_envs := LK_envs {
  lock_reqs : LockField (option ReqInfo) LK_reqs ;
  lock_held : LockField (list res_id * time) LK_held ;
  lock_concur : LockField (list job_id) LK_concur ; 
  lock_req_hist : LockField (list ReqInfo) LK_req_hist 
}.                        

Record Sched_envs := SJ_envs {
  sched_core : SchedField (option core_id) SJ_core ;
  sched_affinity : SchedField (aff_id) SJ_affinity ;
  sched_cluster : SchedField (clus_id) SJ_cluster ; 
  sched_priority : SchedField (option nat) SJ_priority ;
  sched_budget : SchedField (option duration) SJ_budget            
}.                        

Record Time_envs := TM_envs {
  time_last : TimeField (option instant) TM_last ;
  time_budget : TimeField (option duration) TM_budget ;
  tenv_service : TimeField (duration) TM_service
}.                        

Record Task_envs := T_envs {
  tenv_task : TaskField Task T_task ;
  tenv_affinities : TaskField (list aff_id) T_affinities ;
  tenv_priority : TaskField (clus_id -> option nat) T_priority ; 
  tenv_budget : TaskField (clus_id -> option duration) T_budget
}.                        

Record Clus_envs := L_envs {
  lenv_cluster : ClusField Cluster L_cluster ;
  lenv_active : ClusField (list task_id) L_active ;
  lenv_budget : ClusField (option duration) L_budget 
}.                        

Record Core_envs := C_envs {
  cenv_cluster : CoreField clus_id C_cluster ;
  cenv_task : CoreField (option task_id) C_task ;
  cenv_job : CoreField (option job_id) C_job ; 
  cenv_service : CoreField duration C_service ;  
  cenv_speed : CoreField nat C_speed
}.

Record Res_envs := R_envs {
  renv_resource : ResField Resource R_resource ;
  renv_locked : ResField (list (job_id * time)) R_locked ;
  renv_hist : ResField (list (NotMs * duration)) R_hist 
}.                        

Record Job_envs := J_envs {
  job:   
}.


(*
Record Sched_envs := L_envs {
  lock_task : LockField L_lock_reqs (option ReqInfo) ;
  lock_affinities : LockField L_held_locks (list res_id * time);
  lock_priority : LockField L_concur_jobs (list job_id); 
  lock_budget : LockField L_req_hist (list ReqInfo) 
}.                        



Record Job_envs := T_envs {
  jenv_task : TaskField T_task Task ;
  jenv_affinities : TaskField T_affinities (list aff_id);
  jenv_priority : TaskField T_priority (clus_id -> option nat); 
  jenv_budget : TaskField T_budget (clus_id -> option duration) 
}.                        



Record Task_envs := T_envs {
  tenv_task : TaskField T_task Task ;
  tenv_affinities : TaskField T_affinities (list aff_id);
  tenv_priority : TaskField T_priority (clus_id -> option nat); 
  tenv_budget : TaskField T_budget (clus_id -> option duration) 
}.                        


Record Task_envs := T_envs {
  tenv_task : TaskField T_task Task ;
  tenv_affinities : TaskField T_affinities (list aff_id);
  tenv_priority : TaskField T_priority (clus_id -> option nat); 
  tenv_budget : TaskField T_budget (clus_id -> option duration) 
}.                        
*)

(** SCHEDULER STATE *)
(* scheduler state type; updated at scheduler activation time *)
Record SchedState (model : Model) : Type := SST {
(* 1: task environment *)                                
  task_env : TEnv ; 

(* 2: job environment *)  
  job_env : JEnv ;
  
(* 3: core environment *)                                
  core_env : CEnv ; 

(* 4: resource environment *)  
  res_env : REnv ;

(* 5: cluster environment *)  
  cluster_env : LEnv ;

(* 6: time module *)
  time_mod : TimeMod ;   

(* 7: model *)
(*  model : Model ;   *)
  
(* DERIVED *)
  SchedTime := tmm_SchedTime time_mod ;

  LastSlice := tmm_LastSlice time_mod ;

  NextActBound := tmm_NextActBound time_mod ; 
  
  exec_tasks : core_id -> option task_id := mk_exec_tasks core_env ;
  
  currently_executing : cex_type := mk_cur_executing core_env ;

  locking_map : lckm_type := mk_locking_map res_env ;
    
  task_pspec : TPSpec := model_task_pol model ;   

  job_pspec : JPSpec := model_job_pol model ;

  act_pspec : ActPol := model_activation_pol model ;
  
  mcores : list core_id := model_cores model ;

  mclusters : list cluster_id := model_clusters model ;

  mtasks : list task_id := model_tasks model ;

  mresources : list res_id := model_resources model ;

  maffinities : list affinity_id := model_affinities model ;
  
  mcore2affinity : core_id -> affinity_id := model_core2affinity model ;

  maffinity2cluster : affinity_id -> cluster_id :=
    model_affinity2cluster model ;

  mcore2cluster : core_id -> cluster_id :=
    model_core2cluster model ;

  preemptive_sections : list (job_id * (list (time * time))) :=
    mapE preemptive_secs job_env ;
 
(* full environment *)  
  full_env : FEnv := mkFEnv task_env job_env ;

(* TDMA or FP task priority *)  
  state_task_priority : task_id -> core_id -> option nat :=
    mk_state_task_priority task_pspec ;

  job_ids : list job_id := nodupN (map fst job_env) ;

  prev_time : time := SchedTime - LastSlice ;
}.


(** ABSTRACT SYSTEM STATE *)
(* updated at each time unit *)
Record ModelData : Type := MD {
  (* 1: arriving jobs *)
  job_arrivals : arvs_type ;

  (* 2: arriving lock events *)
  res_int_arrivals : larvs_type ;

  (* 3: activation events *)
  act_arrivals : acts_type ;
  }.

(*
Record ActivationMod (MM: Model) : Type := AM {
  (* 1: point in time realtive to the slice start *)
  ASliceTime : duration ; 

  (* 2: next activation *)
  ANextAct : duration                          
  }.                                             
*)

(** ABSTRACT SYSTEM STATE *)
(* updated at each time unit *)
Record ModelFrame (MM: Model) : Type := MF {
  (* 1: system time *)                                         
  model_data : ModelData ; 

  (* 2: scheduler state *)
  sched_state : SchedState MM ;

  (* 3: point in time realtive to the slice start *)
  slice_time : duration ; 

  (* computed *)
  MNextActBound := NextActBound MM sched_state ;

  NLastSlice := LastSlice MM sched_state ;

(*
  NextAct := ANextAct MM activation_mod ;

  SliceTime := ASliceTime MM activation_mod ;
*)  
  LastSchedTime := SchedTime MM sched_state ;

  NextSchedTime := SchedTime MM sched_state + MNextActBound ;

  ModelTime := LastSchedTime + slice_time ;

(*  is_start_frame : bool := eqb NextAct slice_time ;  *)
  }.




(*********************************************************************)

(*********************************************************************)

Variant SST_ft : Type := SST_ft1 (bb: Type) | SST_ft2 (bb: Type).

Variant MD_ft : Type := MD_ft1 (bb: Type) | MD_ft2 (bb: Type).

Variant FldTy : Type := FT1 (x: SST_ft) | FT2 (x: MD_ft).

(* Variant FldTy (T: RecTy) : Type := Fld. *)



(*********************************************************************)

Variant RTag : Type := ST_tag | MD_tag | SU_tag.

Variant SU_fd : Type := SU_f1 (x: bool) | SU_f2 (x: nat). 

Variant ST_fd : Type := ST_f1 (x: bool) | ST_f2 (x: SU_fd).

Variant MD_fd : Type := MD_f1 (x: bool) | MD_f2 (x: nat).

Variant FD : Type := FD1 (x: SU_fd) | FD2 (x: ST_fd) | FD3 (x: MD_fd).

Definition ppp : FD := FD2 (ST_f2 (SU_f1 true)).


(*********************************************************************)

Inductive Tag : Type := SST_tag.
Inductive SST_fd : Type := SST_f1 | SST_f2.
Definition map_Tag (t: Tag) : Type :=
  match t with
  | SST_tag => SST_fd
  end.              
Definition map_SST_fd (t: SST_fd) : Type :=
  match t with
  | SST_f1 => bool
  | SST_f2 => nat
  end.             

Definition eq_FD (T: Tag) (T0: Type) (pf: T0 = map_Tag T) :
    T0 = SST_fd.
  destruct T.
  simpl in pf.
  auto.
Defined.  

Inductive SST_fd : Type := SST_f1 | SST_f2.

Definition eq_FD'' (T: Tag) (T0: Set) (pf: map_Tag T = T0) :
    SST_fd = T0.
  destruct T.
  simpl in pf.
  auto.
  exact pf.
Defined.  


Definition map_FD' (T: Tag) (T0: Type) (pf: map_Tag T = T0) :
   T0 -> Set :=
  (match T with
  | SST_tag => (match (eq_FD T T0 pf) in (_ = T0) with
                  | eq_refl => 
                 fun T0' =>
                 fun pf' => 
                 fun t => match t with
                             | SST_f1 => bool
                             | SST_f2 => nat
                             end 
                end)               
  end) T0 pf.              



Definition map_FD' (T: Tag) (T0: Type) (pf: T0 = map_Tag T) :
   T0 -> Set :=
  (match T with
  | SST_tag => (fun T0' =>
                 fun pf' => 
                   match (eq_FD T T0' pf') in (_ = SST_fd)
                         return (T0' -> Set) with
               | eq_refl => (fun t => match t with
                             | SST_f1 => bool
                             | SST_f2 => nat
                             end) 
                end)               
  end) T0 pf.              


Definition map_FD' (T: Tag) (T0: Type) (pf: T0 = map_Tag T) :
   T0 -> Set :=
  (match T as T2 return (forall T0':Type, T0' = map_Tag T2 -> T0' -> Set) with
  | SST_tag => (fun T' =>
                 fun pf' => 
                  match pf' in (_ = T1) return (T1 -> Set) with
               | eq_refl => (fun t => match t with
                             | SST_f1 => bool
                             | SST_f2 => nat
                             end) 
                end)               
  end) T0 pf.              



(*********************************************************************)

Variant Tag : Type := SST_tag | MMD_tag.
Variant SST_fd : Type := SST_f1 | SST_f2.
Variant MMD_fd : Type := MMD_f1 | MMD_f2.
Definition map_Tag (t: Tag) : Type :=
  match t with
  | SST_tag => SST_fd
  | MMD_tag => MMD_fd
  end.              
Definition map_SST_fd (t: SST_fd) : Type :=
  match t with
  | SST_f1 => bool
  | SST_f2 => nat
  end.             
Definition map_MMD_fd (t: MMD_fd) : Type :=
  match t with
  | MMD_f1 => bool
  | MMD_f2 => nat
  end.             
Definition map_FD (T: Tag) : map_Tag T -> Type :=
  match T with
  | SST_tag => map_SST_fd
  | MMD_tag => map_MMD_fd
  end.              

Definition map_FD' (T0: Type) (T: Tag) (pf: map_Tag T = T0) :
   map_Tag T -> option Set :=
  (match T with
  | SST_tag => (fun T' =>
                 fun pf' => (fun t => 
                  match pf' in (_ = T1) return (option Set) with
               | eq_refl => (match t with
                             | SST_f1 => Some bool
                             | SST_f2 => Some nat
                             end) 
                end))               
  | MMD_tag => fun _ _ _ => None                       
  end) T pf.              



Definition map_FD' (T0: Type) (T: Tag) (pf: T0 = map_Tag T) :
  T0 -> Type :=
  match T with
  | SST_tag => (fun T' =>
                 fun pf' => 
                  match pf' in (_ = T1) return (T1 -> Type) with
               | eq_refl => fun t => (match t with
                                     | SST_f1 => fun x => bool
                                     | SST_f2 => fun x => list nat
                                     end) t
                end)               
  | MMD_tag => (fun T' =>
                 fun pf' =>
                  match pf' in (_ = T1) return (T1 -> Type) with
               | eq_refl => fun t => (match t with
                                     | MMD_f1 => fun x => bool
                                     | MMD_f2 => fun x => nat
                                     end) t
               end)                          
  end T pf.              




Definition map_FD' (T: Tag) (T0: Type) (pf: T0 = map_Tag T) :
  T0 -> Type :=
  match T with
  | SST_tag => match pf in (_ = T1) return (T1 -> Type) with
               | eq_refl => fun (t: SST_fd) => match t with
                                     | SST_f1 => bool
                                     | SST_f2 => list nat
                                     end
                        end               
  | MMD_tag => match pf in (_ = T1) return (T1 -> Type) with
               | eq_refl => fun t => match t with
                                     | MMD_f1 => bool
                                     | MMD_f2 => nat
                                     end
               end                        
  end.              



Definition map_FD' (T: Tag) (T0: Type) (pf: T0 = map_Tag T) :
  T0 -> Type :=
  match T with
  | SST_tag => match pf in (_ = T1) return (T1 -> Type) with
               | eq_refl => fun t => match t with
                                     | SST_f1 => bool
                                     | SST_f2 => list nat
                                     end
               end               
  | MMD_tag => match pf in (_ = T1) return (T1 -> Type) with
               | eq_refl => fun t => match t with
                                     | MMD_f1 => bool
                                     | MMD_f2 => nat
                                     end
               end                        
  end.              

Variant RField (T: Tag) (t: map_Tag T) (t0: map_FD T t) : Type :=
  RF.


Definition map_FD' (T: Tag) (t: map_Tag T) : Type :=
  match T with
  | SST_tag =>
    (fun (pf: map_Tag T = SST_fd) =>
       match pf in (_ = SST_fd) return Type with
              | eq_refl => match t with
                           | SST_f1 => bool
                           | SST_f2 => list nat
                           end
              end) eq_refl                
  | MMD_tag => match t with
              | MMD_f1 => bool
              | MMD_f2 => nat
              end             
  end.              



Definition map_FD' (T: Tag) (t: map_Tag T) : Type :=
  match T with
  | SST_tag => match t with
               | SST_f1 => bool
               | SST_f2 => list nat
               end               
  | MMD_tag => match t with
              | MMD_f1 => bool
              | MMD_f2 => nat
              end             
  end.              

Record MModel := MM {
                     fd1 : RField MMD_tag MMD_f1 bool;

                     fd2 : RField MMD_tag MMD_f2 nat;
}.



Variant FTag : RTag -> Type :=
  fun T => match T with
  | SST_tag =>                                         


(*

Class BDT (T: Type) : Type := {
  T_eq_dec : forall (x y: T), {x = y} + {x <> y} ;
  T_eqb : T -> T -> bool ;
  T_eqb_eq : forall x y, T_eqb x y = true <-> @Logic.eq T x y ;
  T_eq_equiv : Equivalence (@Logic.eq T) :=
    Logic_eq_equiv T 
}.  

Instance JId_BDT : BDT job_id := {|
  T_eq_dec := JId_eq_dec ;
  T_eqb := JId_eqb ;
  T_eqb_eq := JId_eqb_eq 
|}.  
  
Lemma mkk {T: Type} (X: BDT T) : BDT (option T). 
  destruct X.
  econstructor.
  
  

Lemma JId_eq_dec : forall (x y: job_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  assert ({x = x0} + {x <> x0}) as k.
  eapply eq_dec.
  destruct k.
  inversion e; subst.
  left; auto.
  right; congruence.
Qed.  

Definition JId_eqb (x y: job_id) : bool :=
  match (x, y) with
  | (JId n1, JId n2) => eqb n1 n2 end.   

Lemma JId_eqb_eq : forall x y, JId_eqb x y = true <-> @Logic.eq job_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  unfold JId_eqb in H.
  eapply eqb_eq in H.
  inversion H; subst; auto.

  unfold JId_eqb.
  eapply Nat.eqb_eq.
  congruence.
Qed.  

Instance JId_eq_equiv : Equivalence (@Logic.eq job_id).
  econstructor; eauto.
  unfold Transitive; intros.
  rewrite H; auto.
Qed.  
  

Module JId9 : BooleanDecidableType.
  Definition t := job_id.
  Definition eq :=  @Logic.eq job_id.
  Definition eq_dec := JId_eq_dec.
  Definition eqb := JId_eqb.
  Definition eqb_eq := JId_eqb_eq.
  Definition eq_equiv := eq_equiv.
End JId9.

*)
(*
Lemma pp : JId5.t = job_id.
  auto.
Qed.  
(*
Lemma pp1 : JId7.t = job_id.
  auto.
Qed.  
*)

Import Nat.

Module JId7 <: HasEqb JId5.
(*  Definition t := JId5.t.
  Definition eq := JId5.eq.*)
  Definition eqb := JId_eqb.
End JId7.

Module JId5 <: Eq'.
Definition t := job_id.
Definition eq :=  @Logic.eq job_id.
End JId5.

Export JId5.

Module JId6 <: HasEqDec JId5.
(*  Definition t := JId5.t.
  Definition eq := JId5.eq.*)
  Definition eq_dec := JId_deq.
End JId6.

Export JId6.

Export JId7.

Module JId8 : EqbSpec JId5 JId5 JId7.
  Definition eqb_eq := JId_eqb_eq.
End JId8.

*)
(*
Module JId1 <: Typ.
Definition t := job_id.
End JId1.

Export JId1.

Module JId2 <: HasEq JId1.
Definition eq := @Logic.eq t. (* job_id. *)
End JId2.

Export JId2.

Module JId3 <: Eq.
   Definition t := job_id.
   Definition eq :=  @Logic.eq t. 
End JId3.

Export JId3.

Module JId4 <: EqNotation JId3.
End JId4.

Export JId4.
*)

(* OK *)
(*
Require Import FunctionalExtensionality.

Check functional_extensionality.

Lemma JId_eqb_eq1 : forall x y, JId7.eqb x y = JId_eqb x y.
  intros.
  assert (JId7.eqb = JId_eqb).
  auto.
  unfold JId7.eqb.
  
  rewrite functional_extensionality_dep.
  

Lemma JId_eqb_eq1 : forall x y, JId7.eqb x y = true <-> @Logic.eq job_id x y.
  intros.
  generalize JId_eqb_eq.
  intros.
  specialize (H x y).
  assert (eqb = JId_eqb).
  
   
  destruct x; eauto.
  destruct y; eauto.
  destruct x; eauto.
  destruct x0; eauto.
 
  
Module JId8 : EqbSpec JId1 JId2 JId7.
  Definition eqb_eq := JId_eqb_eq.
End JId8.


Module JId3 <: Eq JId1.
End JId3.

(***)

Module JId1 <: Typ.
Definition t := job_id.
End JId1.

Module JId2 <: HasEq JId1.
Definition eq :=  @Logic.eq job_id.
End JId2.

Module JId3 <: Eq.
Definition t := job_id.
Definition eq :=  @Logic.eq job_id.
End JId3.

Module JId4 <: EqNotation JId3.
End JId4.

Module JId5 <: Eq'.
Definition t := job_id.
Definition eq :=  @Logic.eq job_id.
End JId5.

Lemma JId_deq : forall (x y: job_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  assert ({x = x0} + {x <> x0}) as k.
  eapply eq_dec.
  destruct k.
  inversion e; subst.
  left; auto.
  right; congruence.
Qed.  

Module JId6 <: HasEqDec JId5.
  Definition eq_dec := JId_deq.
End JId6.

Definition JId_eqb (x y: job_id) : bool :=
  match (x, y) with
  | (JId n1, JId n2) => eqb n1 n2 end.   

Module JId7 : HasEqb JId1.
  Definition eqb := JId_eqb.
End JId7.

Check Nat.eqb_eq.

Export JId7.

Lemma JId_eqb_eq : forall x y, JId_eqb x y = true <-> @Logic.eq job_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  unfold JId_eqb in H.
  eapply eqb_eq in H.
  inversion H; subst; auto.

  unfold JId_eqb.
  eapply Nat.eqb_eq.
  congruence.
Qed.  

Lemma JId_eqb_eq1 : forall x y, JId7.eqb x y = true <-> @Logic.eq job_id x y.
  intros.
  generalize JId_eqb_eq.
  intros.
  specialize (H x y).
  assert (eqb = JId_eqb).
  
   
  destruct x; eauto.
  destruct y; eauto.
  destruct x; eauto.
  destruct x0; eauto.
 
  
Module JId8 : EqbSpec JId1 JId2 JId7.
  Definition eqb_eq := JId_eqb_eq.
End JId8.


Module JId3 <: Eq JId1.
End JId3.




Module JId2 <: HasUsualEq JId1.
Definition eq :=  @Logic.eq job_id.
End JId2.




  HasUsualEq.



Module JId_m <: UsualDecidableTypeFull.

  
End JId_m.

  
Print eqb.

Class DecEq (A: Type) := {
  Dec_eq : forall (x y: A), {x = y} + {x <> y} ;
  Bool_eq : A -> A -> bool ;
}.

*)

(***********************************************************************)

(*** DATASTRUCTURES for the mutable information managed by the
     scheduler *)

(* CORE-RELATED DATA *)

(* cluster extended with mutable data: the active tasks and the
   remaining task budget (used in task budget-based policies such as
   TDMA). The budget is meant to be the same for all the active
   tasks. In the usual TDMA, there is a single active task at each
   time. *)
Record Cluster_info : Type := CLS {
  (* 1 *)                                
  cluster : Cluster ;
  (* 2 *)
  active_tasks : list task_id ;
  (* 3 *)
  task_rem_budget : option duration ;

  (* derived *)
  cls_cores : list core_id := cluster_cores cluster ;
  affinities : list aff_id := cluster_affinities cluster ;

  affinity_map : core_id -> option affinity_id :=
    cluster_affinity_map cluster ;
  
  cls_tasks : list task_id := cluster_tasks cluster ;
  affinity_tasks : aff_id -> list task_id :=
    cluster_affinity_tasks cluster ;

  (* computed *)
  affinity_cores : aff_id -> list core_id :=
    cluster_affinity_cores cluster ;
}.                            

(* Execution data: used to identify what is executing, job id and task
   id, both optional. With TDMA, the task id may be defined while the
   job id is not.  *)
Record TJ_info : Type := TJI {
   tj_job : option job_id ;
   tj_task : option task_id ;                          
 }.                            

(* mutable core data: cluster; speed; exec data; locally received 
   service *)
Record Core_info : Type := CFI {
   core_cluster : cluster_id ;            (* 1 *)
   core_speed : nat ;                     (* 2 *)                           
   tjob : TJ_info ;                       (* 3 *)
   running_service : duration ;           (* 4 *)

   (* computed *)
   ci_job : option job_id := tj_job tjob ;
   ci_task : option task_id := tj_task tjob ;
   just_scheduled : bool := match running_service with
                            | 0 => true | _ => false end ;  
 }.

(* LOCK-RELATED DATA *)

(* resource extended with mutable data. ri_locked: says whether the
   resource is locked and in case, by which job and from which time
   (lock request granting time). history (for trace consistency
   checking): list of relase notifications annotated with received
   service of the releasing job at release time. *)
Record Res_info : Type := RFI {
   ri_res : Resource ;
                              
   ri_locked : option (job_id * time) ;

   release_history : list (NotMs * duration) ;
   
   (* computed *)
   is_locked : bool := match ri_locked with
                       | Some x => true
                       | _ => false end ;
                            
   locking_job : option job_id := match ri_locked with
                                  | Some x => Some (fst x)
                                  | _ => None end ;
   locking_time : option job_id := match ri_locked with
                                  | Some x => Some (snd x)
                                  | _ => None end ;
 }.                             

(* TASK-RELATED DATA *)

(* task extended with mutable data *)
Record Task_info : Type := TKI {
  (* 1: the task *)                             
  tk_task : Task ;
                               
  (* 2: affinities associated with the task (clusters can be derived,
      and so the cores on which the task can run) *)
  task_affinities : list affinity_id ;  

  (* 3: used for task-based policies; defined for the task clusters,
    to allow for partitioned TDMA *)
  task_priority : cluster_id -> option nat ; 

  (* 4: full budget (used in TDMA); defined for all and only the
     task clusters *)
  task_budget : cluster_id -> option duration ;   
  
  (* computed *)
  blocked_task : cluster_id -> bool := fun c =>
    match (task_priority c) with
    | Some _ => false 
    | None => true end ;  
  }.


(* JOB-RELATED DATA *)

(* the type of the lock request info of a job: that is, the request,
   the request time, and received service at request time (unvaried at
   granting time) *) 
Definition ReqInfo : Type := (list ReqMs * (time * duration)).

(* lock manager info. *)
Record Lock_info : Type := LFI {
  (* 1: notice, all access requests must come at the same time *)    
  li_lock_reqs : option ReqInfo ; 

  (* 2: lock request history - needed for consistency checking *)
  li_request_history : list ReqInfo ;

  (* 3: locked resources, with granting time *) 
  li_held_locks : list (res_id * time) ;

  (* 4: concurrently blocked jobs; needed for priority inheritance
     protocols *)
  li_concur_jobs : list job_id ;
  }.                               

(* scheduling manager info *)
Record Sched_info : Type := SFI {
  (* 1: core on which the job is either arrived, or on which it needs
        to start execution; only used to forbid job-level migration *)
  si_assigned_core : option core_id ;  

  (* 2 : affinity to which the job is assigned (notice: this needs to
         be unique and exclusive; given two jobs, either they can run
         on the same set of cores, or the sets they can run on are
         disjoint) *)
  si_affinity : affinity_id ;

  (* 3: cluster to which the job is assigned *)
  si_designated_cluster : cluster_id ;
    
  (* 4: job priority, as used with job-based policies *)
  si_job_priority : option nat ;
  
  (* 5: full job budget, as used with RR *)
  si_job_budget : option duration ;  
  }.                              

(* time manager info *)
Record Time_info : Type := TMI {
  (* 1: last enqueing time (to define priority in RR) *)
  tm_last_ready : option instant ;

  (* 2: remaining budget (used in RR) *)
  tm_rem_budget : option duration ;  
  
  (* 3: received service (used to define priority in LLF) *)
  tm_service : duration ;
  }.
                               
(* default info given by the task, possibly overridden by the job; and
   event-based, preemptive sections *)
Record Task_dep_info : Type := TDI { 
  td_deadline : duration ;              (* 1 *) 
  td_cost : duration ;                  (* 2 *) 

  td_np_slices : list (time * time) ;   (* 3 *)
  td_crt_secs : list (sec_id * CSec) ;  (* 4 *)

  (* preemptive sections *)
  td_preemptive_secs : list (time * time) ; (* 5 *)
  }.

(* Critical section priority, used in locking protocols *)
Variant LPPS := PSNil
                | NP (s: Sched_info) (b: bool)  
                | PSBoost (s: Sched_info) (b: bool) 
                | PSInherit (s: Sched_info) (b: bool).


(********************************************************************)
(* Auxiliary functions *)

Definition switch_sched_info (u: Sched_info) (v: LPPS) : Sched_info :=
  match v with
  | NP x _ => x  
  | PSBoost x _ => x
  | PSInherit x _ => x   
  | PSNil => u end.

Definition mk_switched_prior (v: LPPS) : bool :=
  match v with
  | NP x _ => true  
  | PSBoost x _ => true
  | PSInherit x _ => true   
  | PSNil => false end.

Definition LPPS_on (x: LPPS) : bool :=
  match x with
  | NP _ b => b
  | PSBoost _ b => b
  | PSInherit _ b => b
  | _ => false end.                     

Definition base_switch_sched_info (u: Sched_info) (v: LPPS) :
  Sched_info := if (LPPS_on v) then (switch_sched_info u v) else u.

Definition switch_on (v: LPPS) : LPPS :=
  match v with
  | NP x b => NP x true
  | PSBoost x b => PSBoost x true
  | PSInherit x b => PSInherit x true
  | PSNil => PSNil end.                     
                                                     

(* Functions about critical sections *)

(* returns the locks required by a critical section (implicitly
   related to a job) *)
Definition csec_to_locks (css: list (sec_id * CSec)) (cc: sec_id) :
  list res_id :=
  match (findE css cc) with
  | Some x => cs_locks x
  | None => nil
  end.            

(* resources required by a list of critical sections in a job *)
Definition map_csec_to_locks (css: list (sec_id * CSec))
           (ls: list sec_id) : list res_id := 
  concat (map (csec_to_locks css) ls).

(**********************************************************************)

(* Job extended with scheduling info *)
Record Job_info : Type := JFI {
  (* 1: immutable job data *)
  job : Job ;

  (* 2: job arrival synchronised with the scheduling cycle *) 
  sync_arrival : instant ;

  (* MUTABLE *)
  (* 3: SCHEDULING MANAGER *)
  sched_info : Sched_info ;                            

  (* 4: LOCK MANAGED *)
  lock_info : Lock_info ;
 
  (* 5: TIME MANAGER *)
  time_info : Time_info ; 
  
  (* 6: INFO DEPENDING ON TASK ENVIRONMENT *)
  td_info : Task_dep_info ;

  (* 7: SCHEDULING AND LOCK MANAGER *)
  crs_sched_info : LPPS ;
  
  (** DERIVED *)
  (* scheduling manager *)
   
  current_sched_info : Sched_info :=
    switch_sched_info sched_info crs_sched_info ;

  base_sched_info : Sched_info :=
    base_switch_sched_info sched_info crs_sched_info ;

  switched_prior : bool := mk_switched_prior crs_sched_info ; 
  
  assigned_core : option core_id := si_assigned_core current_sched_info ;  
  
  affinity : affinity_id := si_affinity current_sched_info ;

  designated_cluster : cluster_id :=
    si_designated_cluster current_sched_info ;
  
  job_priority : option nat := si_job_priority current_sched_info ;

  job_budget : option duration := si_job_budget current_sched_info ;

  base_assigned_core : option core_id := si_assigned_core base_sched_info ;  
  
  base_affinity : affinity_id := si_affinity base_sched_info ;

  base_designated_cluster : cluster_id :=
    si_designated_cluster base_sched_info ;
  
  base_job_priority : option nat := si_job_priority base_sched_info ;

  base_job_budget : option duration := si_job_budget base_sched_info ;

  (* time manager *)
  last_ready : option instant := tm_last_ready time_info ;

  rem_budget : option duration := tm_rem_budget time_info ; 

  service : duration := tm_service time_info ;      

 (* task and event dependent *)
  deadline : duration := td_deadline td_info ;

  cost : duration := td_cost td_info ;

  np_slices : list (time * time) := td_np_slices td_info ;

  crt_secs : list (sec_id * CSec) := td_crt_secs td_info ; 

  preemptive_secs : list (time * time) := td_preemptive_secs td_info ;
  
  (* lock manager *)
  lock_reqs : option (list ReqMs * (time * duration)) :=
    li_lock_reqs lock_info ;
                               
  request_history : list ReqInfo := li_request_history lock_info;

  held_locks := li_held_locks lock_info ;

  concur_jobs := li_concur_jobs lock_info ;
  
  resource_reqs : list res_id :=
    map_csec_to_locks crt_secs (match lock_reqs with
                                | None => nil
                                | Some rs =>             
                                   map_ReqMs2csecs (fst rs) end) ;

  entry_locks : sec_id -> list res_id := csec_to_locks crt_secs ;

(*  lock_request_list : list res_id := let mxs := lock_reqs  
  in match mxs with
     | None => nil
     | Some xs => let ys := fst xs
                  in map_ReqMs2ress crt_secs ys end ;
*)

  lock_request_time : option time := let mxs := lock_reqs  
  in match mxs with
     | None => None
     | Some xs => Some (fst (snd xs)) end ;
  
  timed_lock_request_list : list (res_id * time) :=
    map_TimedReqMs2ress crt_secs lock_reqs ;

  missing_locks : list (res_id * time) :=
    let rs0 := timed_lock_request_list 
    in let rs1 := map fst held_locks
    in filter (fun x => negb (inList rs1 (fst x))) rs0 ;                  

  first_request_time (j: job_id) (ji: Job_info) : option time :=
    let ts := map snd missing_locks
    in min_list ts ;
  
  (* inherited job records *)
  incoming_core : core_id := arrival_core job ;

  ji_task_id : task_id := job_task (base_job job) ;
 
  (* computed *)
  blocked : bool := match (lock_reqs) with
                    | None => false
                    | Some (nil, _) => false            
                    | _ => true end ;

  abs_deadline : nat := sync_arrival + deadline ;
  
  jitter := sync_arrival - arrival_time job ; 

  remaining_cost : duration := cost - service ;

  latency : time -> duration := fun t => abs_deadline - t ;
  
  laxity : time -> duration := fun t => latency t - remaining_cost ;

  pending : bool := Nat.ltb service cost ;

  completed : bool := negb pending ;

  just_arrived : bool := Nat.eqb service 0 ;

  is_NP : bool := match crs_sched_info with
                  | NP _ _ => true
                  | _ => false end ;            
  }.

