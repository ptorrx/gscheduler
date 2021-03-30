Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Import ListNotations.

(*******************************************************************)

(* Decidable equality with option types*)

Lemma lift_eq_Some {A: Type} (x y: A) : x = y -> Some x = Some y.
  intro H. rewrite H. reflexivity.
Defined.
  
Definition lift_eq {A: Type}
     : (forall x y : A, {x = y} + {x <> y}) -> 
       forall m m' : A, {Some m = Some m'} + {Some m <> Some m'}.
  intros. specialize (X m m'). destruct X.
  left. eapply lift_eq_Some; auto.
  right. injection. auto.
Defined.  

Lemma option_eq_dec {A: Type}
     : (forall x y : A, {x = y} + {x <> y}) ->
       forall m m' : option A, {m = m'} + {m <> m'}.
  intros.
  destruct m.
  destruct m'.
  eapply lift_eq; eauto.
  right; discriminate.
  destruct m'.
  right; discriminate.
  left; auto.
Defined.  

(***********************************************************************)
(** Environment types *)

Definition GEnvr (K V: Type) : Type := list (K * V).

Definition Envr (V: Type) : Type := list (nat * V).

Definition emptyE {V: Type}: Envr V := nil.

Definition updateE {V: Type} (g: Envr V) (z: nat) (t: V) :
    Envr V := map (fun x => if (Nat.eqb (fst x) z) then (fst x, t) else x) g.

Definition updateEO {V: Type} (g: Envr V) (z: nat) (t: option V) :
  Envr V := map (fun x => match (Nat.eqb (fst x) z, t) with
                          | (true, Some v) => (fst x, v)
                          | _ => x end) g.                      

Definition singleE {V: Type} (z: nat) (t: V) : 
   Envr V := cons (z, t) emptyE. 

Fixpoint findE {V: Type} (m: Envr V) (k: nat) : option V :=
  match m with
     | nil => None
     | cons (k', x) ls => match (Nat.eqb k k') with
                            | true => Some x
                            | false => findE ls k
                            end               
    end.

Fixpoint findE' {V: Type} (m: Envr V) (k: nat) : option V :=
  match m with
     | nil => None
     | cons (k', x) ls => match (Nat.eq_dec k k') with
                            | left _ => Some x
                            | right _ => findE' ls k
                            end               
    end.

Fixpoint isInE {V: Type} (m: Envr V) (k: nat) : bool :=
  match m with
     | nil => false
     | cons (k', x) ls => match (Nat.eqb k k') with
                            | true => true
                            | false => isInE ls k
                            end               
    end.

Definition nodupN := nodup Nat.eq_dec. 

Definition map_updateE {V: Type} (g: Envr V) (zs: list nat) (f: nat -> V) :
  Envr V := fold_right (fun z env => updateE env z (f z)) g zs.    

Definition map_updateEO {V: Type} (g: Envr V) (zs: list nat)
           (f: nat -> option V) :
  Envr V := fold_right (fun z env => updateEO env z (f z)) g zs.    

Inductive disjoint {V: Type} (m1 m2: Envr V) : Prop :=
   disjoint1 : (forall x: nat, or (findE m1 x = None) (findE m2 x = None)) -> 
                   disjoint m1 m2.

Inductive includeEnv {V: Type} (m1 m2: Envr V) : Prop :=
  includeEnv1 : (forall x: nat, or (findE m1 x = None)
                                 (findE m1 x = findE m2 x)) -> 
                   includeEnv m1 m2.

(* Check list_eq_dec *)
Definition env_OK {V: Type} (m: Envr V) : bool :=
  let ls := map fst m in
  let ms := nodupN ls in
  match (list_eq_dec Nat.eq_dec ls ms) with
  | left _ => true
  | right _ => false
  end.             

Definition env_OK_prop {V: Type} (m: Envr V) : Prop :=
  let ls := map fst m in
  NoDup ls.

Definition mapE {A V1 V2: Type} (f: V1 -> V2) (m: GEnvr A V1) : GEnvr A V2 :=
  let f1 := fun x : A * V1 => (fst x, f (snd x)) in   
  map f1 m. 

Definition mapE2 {V1 V2: Type} (f: nat -> V1 -> V2) (m: Envr V1) : Envr V2 :=
  let f1 := fun x : nat * V1 => (fst x, f (fst x) (snd x)) in   
  map f1 m. 

Definition unoptionE {K V} (ls: GEnvr K (option V)) : GEnvr K V :=
  fold_right 
  (fun x k => match x with | (i, Some y) => (i, y) :: k | _ => k end) nil ls. 

Definition unoptionE2 {K V1 V2} (ls: GEnvr K (V1 * option V2)) :
  GEnvr K (V1 * V2) :=
  fold_right 
    (fun x k => match x with | (i, (v, Some y)) => (i, (v, y)) :: k
                        | _ => k end) nil ls. 

Definition unoptionRevE {K V} (ls: GEnvr (option K) V) : GEnvr K V :=
  fold_right 
  (fun x k => match x with | (Some i, y) => (i, y) :: k | _ => k end) nil ls. 

Definition unoptionL {V: Type} (ls: list (option V)) : list V :=
  @fold_right (list V) (option V)
  (fun x k => match x with | Some y => y :: k | _ => k end) nil ls. 

Definition nodupE {A} (env: Envr A) : Envr A :=
  let ls := nodupN (map fst env) in
  unoptionE (map (fun x => (x, findE env x)) ls).

Definition opt_bind_env {V1 V2: Type} (env: Envr V1)
           (f: V1 -> option V2) : nat -> (option V2) :=
  fun (j: nat) => match (findE env j) with
                   | Some ji => f ji
                   | None => None
                   end. 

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

Definition opt_mapE {A B} (f: A -> option B) (env: GEnvr A B) : GEnvr A B :=
  map (fun x => match (f (fst x)) with
                       | Some y => (fst x, y)
                       | _ => x end) env.

Definition PMapToEnv {A B} (f: A -> option B) (ls: list A) : GEnvr A B :=
  unoptionE (map (fun x => (x, f x)) ls). 

Definition LMapToLEnv {A B} (f: A -> list B) (ls: list A) :
  GEnvr A (list B) :=
  fold_right (fun x y => (x, f x) :: y) nil ls.

Definition LEnvToEnv {A B} (env: GEnvr A (list B)) : GEnvr A B :=
  concat (map (fun x => map (fun y => ((fst x), y)) (snd x)) env).

Definition LMapToEnv {A B} (f: A -> list B) (ls: list A) : GEnvr A B :=
  LEnvToEnv (LMapToLEnv f ls).

Definition Map2ToEnv2 {A1 A2 B} (f: A1 -> A2 -> B)
           (ls1: list A1) (ls2: list A2) : GEnvr A1 (GEnvr A2 B) :=
  map (fun x => (x, map (fun y => (y, f x y)) ls2)) ls1.

Definition findLMap {A B} (f: A -> Envr B) (x: A) (y: nat) : option B :=
  findE (f x) y.

Definition findE4PMap {A B} (f: A -> option nat) (env: Envr B) (x: A) :
  option B := match (f x) with
              | Some y => findE env y  
              | _ => None end.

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
(*
Variant Res (T: Type) := OK (t: T) | Error (s: option nat). 

Definition retR {T: Type} : T -> Res T := fun x => OK T x.

Definition bindR {T1 T2: Type} : Res T1 -> (T1 -> Res T2) -> Res T2 :=
  fun x f => match x with
             | OK _ y => f y
             | Error _ z => Error T2 z
             end.                     

Definition liftR {T1 T2 T3: Type} (f: T1 -> T2 -> T3)
           (a: Res T1) (b: Res T2) : Res T3 :=
  match (a, b) with
  | (OK _ x, OK _ y) => OK T3 (f x y)
  | _ => Error T3 None
  end.             

Fixpoint mapR {A B : Type} (f: A -> Res B) (ls: list A) : Res (list B) := 
  match ls with
  | nil => OK (list B) nil
  | x :: xs => liftR cons (f x) (mapR f xs)
  end.                   
*)
(************************************************************************)

Definition in_dom {T1 T2} (x: T1) (f: T1 -> option T2) : bool :=
  match (f x) with
  | Some _ => true
  | None => false
  end.            

Definition InD {T} (x: nat) (f: nat -> option T) : Prop :=
  @in_dom nat T x f = true.

Fixpoint inList (ls: list nat) (n: nat) : bool :=
  match ls with
  | nil => false
  | x :: xs => match (Nat.eq_dec x n) with
               | left _ => true
               | _ => inList xs n end end.

(* turns partial function into a list of pairs (association list) *)
Fixpoint mk_graph {A B} (cs: list A) (cex: A -> option B) :
  list (A * B) :=
  match cs with
  | nil => nil
  | x :: xs => let ws := mk_graph xs cex in
               match (cex x) with
               | Some y => (x, y) :: ws
               | _ => ws end end.                   

(* turns partial function into an association list, while threading it
   through an environment *)
Fixpoint mk_graph2 {A B} (cs: list A) (cex: A -> option nat) (env: Envr B) :
  list (A * B) :=
  match cs with
  | nil => nil
  | x :: xs => let ws := mk_graph2 xs cex env in
               let v := cex x in 
               match v with
               | Some y => match (findE env y) with
                           | Some z => (x, z) :: ws
                           | _ => ws end                   
               | _ => ws end end.                   

(* given an association lists, returns the list of the values
   that have a given key *)
Definition k_filter_vs {A} (ws: list (nat * A)) (k: nat) : list A  :=
  map snd (filter (fun x => Nat.eqb (fst x) k) ws).

(* given an association lists, returns the list of the keys
   that have a given value *)
Definition v_filter_ks {A} (ws: list (A * nat)) (j: nat) : list A :=
  map fst (filter (fun x => Nat.eqb j (snd x)) ws).

(* delates all the entries with value j from the list *) 
Definition v_delete_entry {A} (ls: list (A * nat)) (j: nat) :
  list (A * nat) :=
  filter (fun x => negb (Nat.eqb j (snd x))) ls.

Definition curry2 {A B C} (f: A * B -> C) : A -> B -> C :=
  fun x y => f (x, y).

Definition uncurry2 {A B C} (f: A -> B -> C) : A * B -> C :=
  fun x => f (fst x) (snd x).


(*******************************************************************)

Definition update_partial_function {A B: Type}
           (f: B -> option A) (b: bool) (d: A) (c: B) : option A :=
  match f c with
  | Some y => match b with
              | true => Some d
              | _ => Some y end
  | _ => None end.  

Definition add_1queue_entry {A}
           (qs: nat -> list A) (c1: nat) (j1: A) :
              nat -> list A := fun c =>
             match qs c with
             | js => match (Nat.eq_dec c c1) with
                         | left _ => j1 :: js
                         | _ => js
                         end 
             end.               

Definition add_2queue_entry {A}
           (qs: nat -> nat -> list A) (c1 k1: nat) (j1: A) :
              nat -> nat -> list A := fun c k =>
             match qs c k with
             | js => match (Nat.eq_dec c c1, Nat.eq_dec k k1) with
                         | (left _, left _) => j1 :: js
                         | _ => js
                         end 
             end.               

Definition ifdefelse {A} (p: option A) (y: A) : A :=
  match p with
    | Some x => x
    | None => y end.

(**********************************************************************)

Definition collectE {A} (cs: list nat) (ls: list (nat * A)) :
  list (nat * list A) :=
  map (fun x => (x, map snd (filter (fun y => Nat.eqb x (fst y)) ls))) cs.

Definition collectE2 {A B} (ls: list (A * list (nat * B)))
           (ts: list nat) : list (A * list (nat * list B)) :=
  mapE (collectE ts) ls.
(* map (fun x => (fst x, collectE ts (snd x))) ls. *)

Definition countE2 {A B} (ls: list (A * list (nat * list B))) :
             list (A * list (nat * nat)) :=
  mapE (mapE (fun zs => length zs)) ls.

(*
  map (fun x => (fst x, mapE (fun zs => length zs) (snd x))) ls.
  map (fun x => (fst x, map (fun y => (fst y, length (snd y))) (snd x))) ls.
*)

(*******************************************************************)
(*******************************************************************)

(*** Error and State Monad *)

Variant RS (T A: Type) := OK (a: A) (t: T) | Error (s: option nat). 

Definition SM (T A: Type) := T -> RS T A.

Definition Ret {S A: Type} (a: A) : SM S A := fun x => OK S A a x.

Definition Bind {S A B: Type} : SM S A -> (A -> SM S B) -> SM S B :=
  fun x f s => match (x s) with
             | OK _ _ a s' => f a s'
             | Error _ _ z => Error S B z end.                     

Definition Seq {S A B: Type} : SM S A -> SM S B -> SM S B :=
  fun x y s => match (x s) with
             | OK _ _ _ s' => y s'
             | Error _ _ z => Error S B z end.                     

Definition RS_Lift {S A B: Type} : (A -> B) -> RS S A -> RS S B :=
  fun f x => match x with
             | OK _ _ a s => OK S B (f a) s
             | Error _ _ z => Error S B z end.                    

Definition RSB_Lift {S1 S2 A: Type} : (S1 -> S2) -> RS S1 A -> RS S2 A :=
  fun f x => match x with
             | OK _ _ a s => OK S2 A a (f s)
             | Error _ _ z => Error S2 A z end.                    

Definition SM_Lift {S A B: Type} : (A -> B) -> SM S A -> SM S B :=
  fun f x s => match (x s) with
               | OK _ _ a s' => OK S B (f a) s'
               | Error _ _ z => Error S B z end.                    

Definition RunState {S A: Type} (m : SM S A) (s : S)  : option S :=
   match m s with 
   | Error _ _ _ => None 
   | OK _ _ _ s' => Some s'
   end. 

Definition put {S: Type} (s : S) : SM S unit :=
  fun _ => OK _ _ tt s.

Definition get {S: Type} : SM S S :=
  fun s => OK _ _ s s.

Notation "'perform' x ':=' m 'in' e" := (Bind m (fun x => e))
  (at level 60, x ident, m at level 200, e at level 60, format "'[v' '[' 'perform'  x  ':='  m  'in' ']' '/' '[' e ']' ']'") : state_scope.

Notation "m1 ;; m2" := (Bind m1 (fun _ => m2)) (at level 60, right associativity) : state_scope.

Open Scope state_scope.

Definition modify {S: Type} (f : S -> S) : SM S unit :=
  perform s := get in put (f s).


Notation "A >>= F" := (Bind A F) (at level 42, left associativity).

Notation "A >> B" := (Seq A B) (at level 42, left associativity).

Notation "'do' X <- A ; B" := (Bind A (fun X => B))
          (at level 200, X ident, A at level 100, B at level 200).


(* monad laws *)

Lemma BindRet_simpl1 {S A B: Type} : forall (a: A) (f: A -> SM S B),
    Bind (Ret a) f = f a.
  intros.
  unfold Bind.
  unfold Ret.
  auto.
Qed.

Require Import FunctionalExtensionality.

Lemma BindRet_simpl2 {S A B: Type} : forall (x: SM S A),
    Bind x Ret = x.
  intros.
  unfold Bind.
  unfold Ret.
  eapply functional_extensionality; intro.
  destruct (x x0); auto.
Qed.

Lemma Bind_assoc {S A B C: Type} : forall (x: SM S A)
                                    (f1: A -> SM S B) (f2: B -> SM S C),
    Bind (Bind x f1) f2 = Bind x (fun v => Bind (f1 v) f2).
  intros.
  unfold Bind.
  eapply functional_extensionality; intro.
  destruct (x x0); auto.
Qed.  
  
Lemma Seq_assoc {S A B C: Type} : forall (v1: SM S A)
                                         (v2: SM S B) (v3: SM S C),
    v1 >> v2 >> v3 = v1 >> (v2 >> v3).
  unfold Seq.
  intros.
  eapply functional_extensionality; intro.
  destruct (v1 x); auto.
Qed.  
  
(* Hoare logic (weak) *)

Definition HoareTripleF {S A : Type} (P : S -> Prop)
           (m : SM S A) (Q : A -> S -> Prop) : Prop :=
  forall s, P s -> match m s with
    | OK _ _ a s' => Q a s'
    | Error _ _ _ => True
    end.

Definition HoareTriple {S A : Type} (P : S -> Prop)
           (m : SM S A) (Q : S -> Prop) : Prop :=
  forall s, P s -> match m s with
    | OK _ _ _ s' => Q s'
    | Error _ _ _ => True
    end.

Notation "{{{ P }}} m {{{ Q }}}" := (HoareTriple P m Q)
  (at level 90, format "'[' '[' {{{  P  }}}  ']' '/  ' '[' m ']' '['  {{{  Q  }}} ']' ']'") : state_scope.


Definition Wkst_precF {S A : Type} (P : A -> S -> Prop)
           (m : SM S A) :=
  fun s => match m s with OK _ _ a s' => P a s' |
                       Error _ _ _ => True end.  

Definition Wkst_prec {S A : Type} (P : S -> Prop)
           (m : SM S A) :=
  fun s => match m s with OK _ _ _ s' => P s' |
                       Error _ _ _ => True end.

Lemma Wkst_prec_is_prec {S A : Type} (P : S -> Prop)
      (m : SM S A) :
  {{{ Wkst_prec P m }}} m {{{ P }}}.
Proof.
  unfold Wkst_prec.
  congruence.
Qed.

Lemma Wkst_prec_is_wkst
  (S A : Type) (P Q : S -> Prop) (m : SM S A) :
  {{{ Q }}} m {{{ P }}} -> forall s, Q s -> (Wkst_prec P m) s.
Proof.
trivial.
Qed.


Require Import Specif.

Definition Stst_post {S A : Type} (P : S -> Prop)
           (m : SM S A) :=
  fun s => sig (fun s' => P s' /\ match m s' with
                                   | OK _ _ _ s'' => s'' = s
                                   | Error _ _ _ => False end).

Lemma Stst_post_is_post {S A : Type} (P : S -> Prop)
      (m : SM S A) :
  forall s, P s -> match m s with
                   | OK _ _ _ s' => (Stst_post P m) s'
                   | Error _ _ _ => True end.
  intros.
  unfold Stst_post.
  remember (m s) as k1.
  destruct k1.
  econstructor.
  econstructor.
  exact H.
  rewrite <- Heqk1; auto.
  auto.
Qed.

Lemma Stst_prec_is_stst
  (S A : Type) (P Q : S -> Prop) (m : SM S A) :
  {{{ P }}} m {{{ Q }}} -> forall s, (Stst_post P m) s -> Q s.
Proof.
  unfold HoareTriple.
  unfold Stst_post.
  intros.
  destruct X.
  destruct a.
  eapply H in H0.
  destruct (m x).
  subst; auto.
  intuition.
Qed.


Lemma Hoare_seq_comp (S A B: Type) (P1 P2 P3: S -> Prop)
      (m1 : SM S A) (m2: SM S B) :
      {{{ P1 }}} m1 {{{ P2 }}} -> {{{ P2 }}} m2 {{{ P3 }}} ->
      {{{ P1 }}} (m1 >> m2) {{{ P3 }}}.
  unfold HoareTriple.
  unfold Seq.
  intros.
  eapply (H s) in H1.
  destruct (m1 s) as [a1 s1 H1 | _].
  eapply (H0 s1) in H1; auto.
  auto.
Qed.  
  
Lemma Hoare_pre_or (S A: Type) (P1 P2 Q: S -> Prop)
      (m : SM S A) :
      {{{ P1 }}} m {{{ Q }}} -> {{{ P2 }}} m {{{ Q }}} ->
      {{{ fun s => P1 s \/ P2 s }}} m {{{ Q }}}.
  unfold HoareTriple.
  intros.
  destruct H1.
  eapply H in H1; auto.
  eapply H0 in H1; auto.
Qed.

Lemma Hoare_post_and (S A: Type) (P1 P2 Q: S -> Prop)
      (m : SM S A) :
      {{{ Q }}} m {{{ P1 }}} -> {{{ Q }}} m {{{ P2 }}} ->
      {{{ Q }}} m {{{ fun s => P1 s /\ P2 s }}}.
  unfold HoareTriple.
  intros.
  generalize H1; intro.
  eapply H in H1.
  eapply H0 in H2.
  destruct (m s); auto.
Qed.


(* Hoare logic (strong) *)

Definition hoareTripleF {S A : Type} (P : S -> Prop)
           (m : SM S A) (Q : A -> S -> Prop) : Prop :=
  forall s, P s -> match m s with
    | OK _ _ a s' => Q a s'
    | Error _ _ _ => False 
    end.

Definition hoareTriple {S A : Type} (P : S -> Prop)
           (m : SM S A) (Q : S -> Prop) : Prop :=
  forall s, P s -> match m s with
    | OK _ _ _ s' => Q s'
    | Error _ _ _ => False 
    end.

Notation "{{ P }} m {{ Q }}" := (hoareTriple P m Q)
  (at level 90, format "'[' '[' {{  P  }}  ']' '/  ' '[' m ']' '['  {{  Q  }} ']' ']'") : state_scope.


Definition wkst_precF {S A : Type} (P : A -> S -> Prop)
           (m : SM S A) :=
  fun s => match m s with OK _ _ a s' => P a s' |
                       Error _ _ _ => False end.  

Definition wkst_prec {S A : Type} (P : S -> Prop)
           (m : SM S A) :=
  fun s => match m s with OK _ _ _ s' => P s' |
                     Error _ _ _ => False end. 

Lemma wkst_prec_is_prec {S A : Type} (P : S -> Prop)
      (m : SM S A) :
  {{ wkst_prec P m }} m {{ P }}.
Proof.
  unfold wkst_prec.
  congruence.
Qed.

Lemma wkst_prec_is_wkst
  (S A : Type) (P Q : S -> Prop) (m : SM S A) :
  {{ Q }} m {{ P }} -> forall s, Q s -> (wkst_prec P m) s.
Proof.
trivial.
Qed.


Definition stst_post {S A : Type} (P : S -> Prop)
           (m : SM S A) :=
  fun s => sig (fun s' => P s' /\ match m s' with
                                   | OK _ _ _ s'' => s'' = s
                                   | Error _ _ _ => True end). 


Lemma stst_post_is_post {S A : Type} (P : S -> Prop)
      (m : SM S A) :
  forall s, P s -> match m s with
                   | OK _ _ _ s' => (stst_post P m) s'
                   | Error _ _ _ => True end. 
  intros.
  unfold stst_post.
  remember (m s) as k1.
  destruct k1.
  econstructor.
  econstructor.
  exact H.
  rewrite <- Heqk1; auto.
  auto.
Qed.  


Lemma stst_prec_is_stst
  (S A : Type) (P Q : S -> Prop) (m : SM S A) :
  {{ P }} m {{ Q }} -> forall s, (stst_post P m) s -> Q s.
Proof.
  unfold hoareTriple.
  unfold stst_post.
  intros.
  destruct X.
  destruct a.
  eapply H in H0.
  destruct (m x).
  subst; auto.
  intuition.
Qed.


Lemma seq_comp (S A B: Type) (P1 P2 P3: S -> Prop)
      (m1 : SM S A) (m2: SM S B) :
      {{ P1 }} m1 {{ P2 }} -> {{ P2 }} m2 {{ P3 }} ->
      {{ P1 }} (m1 >> m2) {{ P3 }}.
  unfold hoareTriple.
  unfold Seq.
  intros.
  eapply (H s) in H1.
  destruct (m1 s) as [a1 s1 H1 | _].
  eapply (H0 s1) in H1; auto.
  auto.
Qed.  
  
Lemma pre_or (S A: Type) (P1 P2 Q: S -> Prop)
      (m : SM S A) :
      {{ P1 }} m {{ Q }} -> {{ P2 }} m {{ Q }} ->
      {{ fun s => P1 s \/ P2 s }} m {{ Q }}.
  unfold hoareTriple.
  intros.
  destruct H1.
  eapply H in H1; auto.
  eapply H0 in H1; auto.
Qed.

Lemma post_and (S A: Type) (P1 P2 Q: S -> Prop)
      (m : SM S A) :
      {{ Q }} m {{ P1 }} -> {{ Q }} m {{ P2 }} ->
      {{ Q }} m {{ fun s => P1 s /\ P2 s }}.
  unfold hoareTriple.
  intros.
  generalize H1; intro.
  eapply H in H1.
  eapply H0 in H2.
  destruct (m s); auto.
Qed.


(* fixing the return type *)

Definition RS1 (T: Type) := RS T unit.
Definition OK1 {S: Type} (s: S) := OK S unit tt s. 
Definition Error1 {S: Type} : RS S unit := Error S unit None.
Definition Ret1 {S: Type} : SM S unit := fun x => OK S unit tt x.
Definition Lift1 {S1 S2: Type} : (S1 -> S2) -> RS S1 unit -> RS S2 unit :=
  fun f x => RSB_Lift f x.

Definition SM1 (T: Type) := T -> RS T unit.


(*******************************************************************)

Definition updateF {V: Type} (g: Envr V) (z: nat) (f: V -> V) :
  Envr V := map (fun x => if (Nat.eqb (fst x) z) then (fst x, f (snd x))
                          else x) g.

Fixpoint findL {V: Type} (m: Envr (list V)) (k: nat) : list V :=
  match m with
     | nil => nil
     | cons (k', xs) ls => match (Nat.eqb k k') with
                            | true => xs
                            | false => findL ls k
                            end               
    end.

Fixpoint find1L {V: Type} (m: Envr V) (k: list nat) : option V :=
  match k with
  | [x] => findE m x
  | _ => None               
  end.

Fixpoint findH {V: Type} (m: Envr V) (k: list nat) : option V :=
  match k with
  | x :: _ => findE m x
  | _ => None               
  end.

Definition findP {A} (env: Envr A) (x: option nat) : option A :=
  match x with
  | Some y => findE env y
  | _ => None end.                  

Definition inListP (xs: list nat) (x: option nat) : bool :=
  match x with
  | Some y => inList xs y
  | _ => false end.                   

Definition fold_rightP {A B}
           (f: B -> A -> option A) (a: A) (ls: list B) : option A :=
  let f1 := fun x y => match y with
                       | Some z => f x z
                       | None => None end in
  fold_right f1 (Some a) ls.

Definition fold_rightRS {A B}
           (f: B -> A -> RS1 A) (a: A) (ls: list B) : RS1 A :=
  let f1 := fun x y => match y with
                       | OK _ _ _ z => f x z
                       | Error _ _ _ => Error1 end in
  fold_right f1 (OK1 a) ls.

Definition fold_rightRSP {A B}
           (f: B -> A -> RS1 (option A)) (a: A) (ls: list B) :
        RS1 (option A) :=
  let f1 := fun x y => match y with
                       | OK _ _ _ (Some z) => f x z
                       | OK _ _ _ None => Ret1 None                          
                       | Error _ _ _ => Error1 end in
  fold_right f1 (OK1 (Some a)) ls.

Fixpoint fold_leftRS {A B}
           (f: A -> B -> RS1 A) (ls: list B) (a: A) : RS1 A :=
  match ls with
  | nil => OK1 a
  | x :: xs => match f a x with
               | OK _ _ _ z => fold_leftRS f xs z
               | _ => Error1                             
               end end.  

Definition EnvToPMap {A B} (f: A -> B) (env: Envr A) :
   nat -> option B := fun x => 
   match (findE env x) with
   | Some a => Some (f a)
   | _ => None end.              

Definition EnvToPMapM {A B} (f: A -> option B) (env: Envr A) :
   nat -> option B := fun x => 
   match (findE env x) with
   | Some a => f a
   | _ => None end.              

Definition EnvToPMapL {A B} (f: A -> list B) (env: Envr A) :
   nat -> list B := fun x => 
   match (findE env x) with
   | Some a => f a
   | _ => nil end.              

Fixpoint next_rec (ms: list nat) (k0 k1: nat) : nat :=
  match ms with
  | nil => k0 
  | x :: xs => if (Nat.eqb x k1) then (hd k0 xs) else (next_rec xs k0 k1)
  end.                                                        

(* return the element of the list that follows x, or else the first if
x is the last (using for TDMA) *)
Definition next (ls: list nat) (x: nat) : option nat :=
  match ls with
  | y :: ys => Some (next_rec ls y x)
  | nil => None
  end.           

Definition nextL (ls: list nat) (x: nat) : list nat :=
  match ls with
  | y :: ys => [next_rec ls y x]
  | nil => nil
  end.           

Definition nextP (ls: list nat) (x: option nat) : option nat :=
  match x with
  | Some y => next ls y | _ => None end.  


(* computes the preemptible sections (time points ouside from the NP
   intervals) *)
Fixpoint outside_intvs (t: nat) (ls: list (nat * nat)) : bool :=
  match ls with
  | nil => true
  | (x1, x2) :: xs => if (andb (Nat.leb x1 t) (Nat.leb t x2)) then false
                      else outside_intvs t xs end.                              

Fixpoint within_intvs (t: nat) (ls: list (nat * nat)) : bool :=
  match ls with
  | nil => false
  | (x1, x2) :: xs => if (andb (Nat.leb x1 t) (Nat.leb t x2)) then true
                      else outside_intvs t xs end.                              

(* abtract priority relation *)
Definition AbsP4Rel {A} (f1: option (A -> option nat))
           (f2: A -> option nat) (f3 f4: A -> nat)
           (x y: A) : comparison :=
  comparePP f1 x y (compareP f2 x y (compareF f3 x y (compareB f4 x y))). 

Definition mapP {A B} (f: A -> option B) (ls: list A) : list B :=
  let g := fun x => match (f x) with
                    | Some y => [y] | _ => nil end
  in concat (map g ls).

Definition lift_eqb (x y: option nat) : bool :=
  match (x,y) with
  | (Some v, Some w) => eqb v w
  | (None, None) => true                          
  | _ => false end.                          

(*******************************************************************)

Fixpoint min_list (ls: list nat) : option nat :=
  match ls with
  | nil => None
  | [x] => Some x
  | x :: xs => let m := min_list xs
               in match m with
                  | Some y => Some (min x y)
                  | None => None end end.           


(* and-or list, to help represent branching control-flow points in a
   task or job *)
Inductive bunch (T: Type) : Type := BNil
                                    | AndCons (x: T) (y: bunch T)      
                                    | OrCons (x: T) (y: bunch T).

(*******************************************************************)

Definition leq_list (ls: list (nat * nat)) (t: nat) :
  list (nat * nat) :=
  filter (fun x => let y := snd x in eqb y (min y t)) ls.

