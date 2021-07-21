Require Import Nat.
Require Import List.

Require Export utils_DecEqAux.
Require Export utils_MonadAux. 

Import ListNotations.
Import Nat.

(********************************************************************)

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
  Env K (V1 * V2) :=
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


(************************************************************************)

Definition env_add_new {K V: Type} {X: BDT K}
           (j: K) (t: V) (env: Env K V) : RS (Env K V) :=
  match (findE env j) with
  | Some _ => Error _ None
  | None => OK _ ((j, t) :: env) end.                  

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

Definition opt_mapE {A B} (f: A -> option B) (env: Env A B) : Env A B :=
  map (fun x => match (f (fst x)) with
                       | Some y => (fst x, y)
                       | _ => x end) env.

(*******************************************************************)

Definition PMapToEnv {A B} (f: A -> option B) (ls: list A) : Env A B :=
  unoptE (map (fun x => (x, f x)) ls). 

Definition MapToEnv {A B} (f: A -> B) (ls: list A) :
  Env A B :=
  fold_right (fun x y => (x, f x) :: y) nil ls.

Definition LEnvToEnv {A B} (env: Env A (list B)) : Env A B :=
  concat (map (fun x => map (fun y => ((fst x), y)) (snd x)) env).

Definition LMapToEnv {A B} (f: A -> list B) (ls: list A) : Env A B :=
  LEnvToEnv (MapToEnv f ls).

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


(* turns partial function into an association list, while threading it
   through an environment *)
Fixpoint mk_graph2 {A B} (cs: list A) (cex: A -> option nat)
         (env: Env nat B) :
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

(* given an association lists, returns the list of the values
   that have a given key *)
Definition k_filter_vs {K A} {X: BDT K} (ws: Env K A) (k: K) : list A  :=
  map snd (filter (fun x => T_eqb (fst x) k) ws).

(* given an association lists, returns the list of the keys
   that have a given value *)
Definition v_filter_ks {K A} {X: BDT K} (ws: list (A * K))
           (j: K) : list A :=
  map fst (filter (fun x => T_eqb j (snd x)) ws).

(* delates all the entries with value j from the list *) 
Definition v_delete_entry {K A} {X: BDT K} (ls: list (A * K)) (j: K) :
  list (A * K) :=
  filter (fun x => negb (T_eqb j (snd x))) ls.

(*******************************************************************)

Definition Map_ct_image {A B} {X: BDT B}
           (f: A -> B) (ls: list A) (v: B) : list A :=
  fold_right (fun x ys => if T_eqb (f x) v then x :: ys else ys) nil ls.


(********************************************************************)

Definition option_bool_flatten (x: option bool) : bool :=
  match x with
  | None => false
  | Some b => b
  end.              

Definition fold_rightP {A B}
           (f: B -> A -> option A) (a: A) (ls: list B) : option A :=
  let f1 := fun x y => match y with
                       | Some z => f x z
                       | None => None end in
  fold_right f1 (Some a) ls.

Definition fold_rightRS {A B}
           (f: B -> A -> RS A) (a: A) (ls: list B) : RS A :=
  let f1 := fun x y => match y with
                       | OK _ z => f x z
                       | Error _ _ => Error _ None end in
  fold_right f1 (OK _ a) ls.

Definition filterE {K V: Type} {X: BDT K} (f: K -> bool) (env: Env K V) :=
  filter (fun x => f (fst x)) env.

Definition filterE1 {K: Type} {X: BDT K} (f: K -> bool) (V: Type)
           (env: Env K V) :=
  filter (fun x => f (fst x)) env.

Definition filterPE {K V: Type} {X: BDT K} (f: K -> option bool)
           (env: Env K V) :=
  filter (fun x => option_bool_flatten (f (fst x))) env.

Definition filterPE1 {K: Type} {X: BDT K} (f: K -> option bool) (V: Type)
           (env: Env K V) :=
  filter (fun x => option_bool_flatten (f (fst x))) env.


(* Require Import PeanoNat. *)
(* Require Import ListSet.  *)
(* Require Import Equalities. *)
(* Require Import Equality. *)
(*
Require Import Eqdep.
Require Import Omega.
Require Import Eqdep FunctionalExtensionality Tactics.
Require Import JMeq.
Require Import ProofIrrelevance.
*)
