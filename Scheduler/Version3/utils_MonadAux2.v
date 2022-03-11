Require Import Nat.
Require Import List.

Require Export utils_DecEqAux2.

Import ListNotations.
Import Nat.

(***********************************************************************)

(*** Monads *)

Class Monad (M: Type -> Type) : Type := {
  Ret : forall {A: Type}, A -> M A ;
  Bind : forall {A B: Type}, M A -> (A -> M B) -> M B ;
(*  Fail : forall {A: Type}, M A ;  *)

  BindRet_simpl1 {A B: Type} : 
    forall (a: A) (f: A -> M B), Bind (Ret a) f = f a ;

  BindRet_simpl2 {A B: Type} :
    forall (x: M A), Bind x Ret = x ;

  Bind_assoc {A B C: Type} : forall (x: M A) (f1: A -> M B)
                                    (f2: B -> M C),
      Bind (Bind x f1) f2 = Bind x (fun v => Bind (f1 v) f2) ;

(*  Fail_axiom {A B: Type} : forall (f: A -> M B), Bind Fail f = Fail ; *)
  
  Seq : forall {A B: Type}, M A -> M B -> M B :=
    fun _ _ x y => Bind x (fun _ => y) ;
  
  Lift : forall {A B: Type}, (A -> B) -> M A -> M B :=
    fun _ _ f x => let g := fun y => Ret (f y) in Bind x g                     
}.  

Notation "A >>= F" := (Bind A F) (at level 42, left associativity).

Notation "A >> B" := (Seq A B) (at level 42, left associativity).

Notation "'do' X <- A ; B" := (Bind A (fun X => B))
          (at level 200, X ident, A at level 100, B at level 200).

Definition Bind2 {A1 A2 B: Type} {M: Type -> Type} (K: Monad M)
           (f: A1 -> A2 -> B)
           (x1: M A1) (x2: M A2) : M B :=
  Bind x1 (fun y1 => Bind x2 (fun y2 => Ret (f y1 y2))).

Definition Bind3 {A1 A2 A3 B: Type} {M: Type -> Type} (K: Monad M)
           (f: A1 -> A2 -> A3 -> B)
           (x1: M A1) (x2: M A2) (x3: M A3) : M B :=
  Bind x1 (fun y1 =>
       Bind x2 (fun y2 =>
            Bind x3 (fun y3 => Ret (f y1 y2 y3)))).

Definition Bind4 {A1 A2 A3 A4 B: Type} {M: Type -> Type} (K: Monad M)
           (f: A1 -> A2 -> A3 -> A4 -> B)
           (x1: M A1) (x2: M A2) (x3: M A3) (x4: M A4) : M B :=
  Bind x1 (fun y1 =>
       Bind x2 (fun y2 =>
            Bind x3 (fun y3 =>
                 Bind x4 (fun y4 => Ret (f y1 y2 y3 y4))))).

Definition Bind5 {A1 A2 A3 A4 A5 B: Type} {M: Type -> Type} (K: Monad M)
           (f: A1 -> A2 -> A3 -> A4 -> A5 -> B)
           (x1: M A1) (x2: M A2) (x3: M A3) (x4: M A4) (x5: M A5) : M B :=
  Bind x1 (fun y1 =>
       Bind x2 (fun y2 =>
            Bind x3 (fun y3 =>
                 Bind x4 (fun y4 =>
                      Bind x5 (fun y5 =>
                           Ret (f y1 y2 y3 y4 y5)))))).

Definition Bind6 {A1 A2 A3 A4 A5 A6 B: Type} {M: Type -> Type} (K: Monad M)
           (f: A1 -> A2 -> A3 -> A4 -> A5 -> A6 -> B)
           (x1: M A1) (x2: M A2) (x3: M A3) (x4: M A4)
           (x5: M A5) (x6: M A6) : M B :=
  Bind x1 (fun y1 =>
       Bind x2 (fun y2 =>
            Bind x3 (fun y3 =>
                 Bind x4 (fun y4 =>
                      Bind x5 (fun y5 =>
                           Bind x6 (fun y6 =>             
                                Ret (f y1 y2 y3 y4 y5 y6))))))).

(*********************************************************************)

Variant RS (A: Type) := OK (a: A) | Error (s: option nat). 

Definition RS_Ret : forall {A: Type}, A -> RS A := fun _ x => OK _ x.  

Definition RS_Bind {A B: Type } (x: RS A) (f: A -> RS B) : RS B :=
  match x with
  | OK _ a => f a
  | Error _ n => Error B n end.                  

(* Definition RS_Fail {A: Type} : RS A := Error _ None. *)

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

(* Lemma RS_Fail_axiom {A B: Type} :
  forall (f: A -> RS B), 
*)

Global Instance RS_Monad : Monad RS := {|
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

Global Instance option_Monad : Monad option := {|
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

Global Instance SM_Monad {S: Type} : Monad (SM S) := {|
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

Definition SA (T: Type) := T -> RS T.

Definition SRet {S: Type} : SA S := fun x => OK S x.

Definition SSeq {S: Type} : SA S -> SA S -> SA S :=
  fun x y s => match (x s) with
             | OK _ s' => y s'
             | Error _ _ => Error _ None end.                     

Definition SComp {T1 T2 T3: Type} : (T1 -> T2) -> (T2 -> T3) -> (T1 -> T3) :=
  fun x y s => y (x s).                     

Definition SLift {T: Type} (f: T -> T) : SA T :=
  fun x => OK _ (f x).

(*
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
 *)

Notation "A >s> B" := (SSeq A B)
                        (at level 42, left associativity).

Notation "A >c> B" := (SComp A B)
                        (at level 42, left associativity).

Notation "A >sl> B" := (SSeq A (SLift B))
                        (at level 42, left associativity).


Lemma SSeq_assoc {S: Type} : forall (v1: SA S)
                                         (v2: SA S) (v3: SA S),
    v1 >s> v2 >s> v3 = v1 >s> (v2 >s> v3).
  unfold SSeq.
  intros.
  eapply functional_extensionality.
  intros.
  destruct (v1 x); simpl; eauto.
Qed.  

Lemma SComp_assoc {T1 T2 T3 T4: Type} : forall (v1: T1 -> T2)
                                         (v2: T2 -> T3) (v3: T3 -> T4),
    v1 >c> v2 >c> v3 = v1 >c> (v2 >c> v3).
  unfold SComp.
  intros.
  eapply functional_extensionality.
  intros; eauto.
Qed.  


(********************************************************************)

(* Require Import PeanoNat. *)
(*
Require Import ListSet. 
Require Import Equalities.

Require Import Equality.
Require Import Eqdep.
Require Import Omega.
Require Import Eqdep FunctionalExtensionality Tactics.
Require Import JMeq.
Require Import ProofIrrelevance.
*)

