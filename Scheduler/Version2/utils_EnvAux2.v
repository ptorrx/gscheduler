Require Import Nat.
Require Import List.
Require Import PeanoNat.

Require Export utils_BaseAux2.
Require Export utils_DecEqAux2.
Require Export utils_MonadAux2. 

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

Definition Keys {K V: Type} (X: BDT K) (env: Env K V) : list K :=
  nodupL X (map fst env).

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

Fixpoint deleteE {K V: Type} {X: BDT K} (k: K) (m: Env K V) : Env K V :=
  match m with
  | nil => nil
  | cons (k', x) ls => let ws := deleteE k ls 
                       in match (T_eqb k k') with
                          | true => ws
                          | false => cons (k', x) ws end end.                   

Definition emptyE {K V: Type}: Env K V := nil.

Definition singleE {K V: Type} (z: K) (t: V) : 
   Env K V := (z, t) :: emptyE. 

(* was unoptE2 *)
Definition unoptE2 {K V1 V2} (ls: Env K (V1 * option V2)) :
  Env K (V1 * V2) :=
  fold_right 
    (fun x k => match x with | (i, (v, Some y)) => (i, (v, y)) :: k
                        | _ => k end) nil ls. 

(* was findE2 - returns optional pair *)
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

(* make env with value lists; ensures lists are not empty *)
Definition mkLEnv {K V: Type} {X: BDT K} (m: Env K V) :
  Env K (list V) :=
  mkEnv (findEL m) (nodupL X (map fst m)). 

(* map over env *)
Definition mapE {K V1 V2: Type} (f: V1 -> V2) (m: Env K V1) : Env K V2 :=
  let f1 := fun x : K * V1 => (fst x, f (snd x)) in   
  map f1 m. 

(* map over env, with f depending on keys *)
Definition mapEf2 {K V1 V2: Type} (f: K -> V1 -> V2) (m: Env K V1) :
  Env K V2 :=
  let f1 := fun x : K * V1 => (fst x, f (fst x) (snd x)) in   
  map f1 m. 

Fixpoint map2 {V1 V2 V3: Type} (f: V1 -> V2 -> V3)
           (m1: list V1) (m2: list V2) : list V3 :=
  match m1 with
  | nil => nil  
  | x :: xs => match m2 with
               | nil => nil
               | y :: ys => (f x y) :: map2 f xs ys end end.

Definition map2E {K V1 V2 V3: Type} {X: BDT K} (f: V1 -> V2 -> V3)
           (m1: Env K V1) (m2: Env K V2) : K -> option V3 :=
  fun x => option_Bind (findE m1 x) (fun v1 => option_Bind (findE m2 x)
             (fun v2 => Ret (f v1 v2))).                                              
Fixpoint map2Ef {K V1 V2 V3: Type} {X: BDT K} (f: V1 -> V2 -> V3)
         (m1: Env K V1) (m2: Env K V2) : Env K V3 :=
  match m1 with
  | nil => nil
  | (x, v1) :: ws => match (findE m2 x) with
                    | None => nil
                    | Some v2 => (x, f v1 v2) :: map2Ef f ws m2 end end.        

Fixpoint seq1_map {K1 K2 V1 V2 V3: Type} {X: BDT K2} (f: V1 -> K2)
         (g: V2 -> V3)
         (m1: Env K1 V1) (m2: Env K2 V2) : Env K1 V3 := 
  match m1 with
  | nil => nil
  | (x, v1) :: ws => match (findE m2 (f v1)) with
                     | None => nil
                     | Some v2 => (x, g v2) :: seq1_map f g ws m2 end end.            

(*********************************************************************)

Definition get_image {A B} {X: BDT B} (f: A -> B) (ls: list A) : list B :=
  nodupL X (Map_image f ls).

Definition get_flat_image {A B} {X: BDT B}
           (f: A -> list B) (ls: list A) : list B :=
  nodupL X (LMap_flatten f ls).

Definition intersect {A} {X: BDT A} (ls1 ls2 : list A) : list A :=
  filter (InList ls1) ls2.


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
(* updating *)

(* in-place update *)
Definition updateE {K V: Type} {X: BDT K}
           (z: K) (t: V) (g: Env K V) : Env K V :=
  map (fun x => if (T_eqb (fst x) z) then (fst x, t) else x) g.

Definition strict_updateE {K V: Type} {X: BDT K} 
           (z: K) (v: V) (env: Env K V) : RS (Env K V) :=
  match (findE env z) with
  | None => Error _ None
  | Some x => Ret (updateE z v env) end.                
  
(* not-in-place update *)
Definition nip_updateE {K V: Type} (z: K) (t: V) (g: Env K V) :
    Env K V := (z,t) :: g.

Definition env_add_new {K V: Type} {X: BDT K}
            (j: K) (t: V) (env: Env K V) : RS (Env K V) :=
  match (findE env j) with
  | Some _ => Error _ None
  | None => OK _ ((j, t) :: env) end.                  

Definition updateE_opt {K V: Type} {X: BDT K} 
            (z: K) (t: option V) (g: Env K V) :
  Env K V := match t with
             | Some v => updateE z v g
             | _ => g end.                    

Definition updateE_RS {K V: Type} {X: BDT K} 
            (z: K) (t: RS V) (g: Env K V) :
  Env K V := match t with
             | OK _ v => updateE z v g
             | _ => g end.                    

(* map updateE *)
Definition map_updateE {K V: Type} {X: BDT K}
            (zs: list K) (f: K -> V) (g: Env K V) :
  Env K V := fold_right (fun z => updateE z (f z)) g zs.    

(* map_updateE with options *) 
Definition map_updateE_opt {K V: Type} {X: BDT K}
           (zs: list K) (f: K -> option V) (g: Env K V) :
  Env K V := fold_right (fun z => updateE_opt z (f z)) g zs.    

Definition map_updateE_RS {K V: Type} {X: BDT K}
            (zs: list K) (f: K -> RS V) (g: Env K V) :
  Env K V := fold_right (fun z => updateE_RS z (f z)) g zs.    

(*******************************************************************)

Definition unoptE {K V} (ls: Env K (option V)) : Env K V :=
  fold_right 
  (fun x k => match x with | (i, Some y) => (i, y) :: k | _ => k end) nil ls. 

(* no-duplicates environment: picks the first entries *)
Definition nodupE {K V} {X: BDT K} (env: Env K V) : Env K V :=
  let ls := nodupL X (map fst env) in
  unoptE (map (fun x => (x, findE env x)) ls).

Definition nodupECond {K V} {X: BDT K} (env: Env K V) : bool :=
  let ls := nodupL X (map fst env)
  in T_eqb ls (nodupL X ls).

(* environment packaged with equality class and no-duplicates env *)
Record Envr (K V: Type) : Type := ENV {
  bdt : BDT K ;
  envr : Env K V ;
  nd_envr : Env K V := nodupE envr }.

Definition unoptKeyE {K V} (ls: Env (option K) V) : Env K V :=
  fold_right 
  (fun x k => match x with | (Some i, y) => (i, y) :: k | _ => k end) nil ls. 

Definition opt_bind_env {K V1 V2: Type} {X: BDT K} (env: Env K V1)
           (f: V1 -> option V2) : K -> (option V2) :=
  fun (j: K) => match (findE env j) with
                   | Some ji => f ji
                   | None => None
                   end. 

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

(********************************************************************)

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

Definition fold_rightRSP {A B} (f: B -> A -> RS (option A)) (a: A)
           (ls: list B) : RS (option A) :=
  let f1 := fun x y => match y with
                       | OK _ (Some z) => f x z
                       | OK _ None => Ret None
                       | Error _ _ => Error _ None end
  in fold_right f1 (OK _ (Some a)) ls.

Definition fold_leftP {A B}
           (f: A -> B -> option A) (ls: list B) (a: A) : option A :=
  let f1 := fun x y => match x with
                       | Some z => f z y
                       | None => None end in
  fold_left f1 ls (Some a).

(********************************************************************)

Definition option_bool_flatten (x: option bool) : bool :=
  match x with
  | None => false
  | Some b => b
  end.              

Definition filterE {K V: Type} (f: K -> bool)
           (env: Env K V) : Env K V :=
  filter (fun x => f (fst x)) env.

Definition filterE1 {K: Type} (f: K -> bool) (V: Type) 
           (env: Env K V) : Env K V := filterE f env.

Definition filterE2 {K V: Type} (f: V -> bool) (env: Env K V) :
  Env K V := filter (fun x => f (snd x)) env.

Definition LEnvNE {K V: Type} (ls: Env K (list V)) : Env K (list V) :=
  filterE2 (fun x => match x with | nil => false | _ => true end) ls.

Definition filterFPE {K V: Type} (f: K -> option bool)
           (env: Env K V) : Env K V :=
  filter (fun x => option_bool_flatten (f (fst x))) env.

Definition filterFPE1 {K: Type} (f: K -> option bool) (V: Type)
           (env: Env K V) : Env K V :=
  filterFPE f env.

Fixpoint filterPE {K V: Type} 
         (f: K -> option bool) (env: Env K V) : RS (Env K V) :=
  match env with
  | nil => Ret nil
  | x :: xs => match (f (fst x)) with
               | None => Error _ None
               | Some b => let ws := filterPE f xs
                           in match b with
                              | true => RS_Bind ws (fun ys => Ret (x :: ys))
                              | false => ws end end end.

Definition filterPE1 {K: Type} (f: K -> option bool) (V: Type)
           (env: Env K V) : RS (Env K V) :=
  filterPE f env.

Definition filterP {K: Type} (f: K -> option bool) (ls: list K) : list K :=
  filter (fun x => match (f x) with | Some b => b | _ => false end) ls.

Definition filterEinL {K V: Type} {X: BDT K}
           (ls: list K) (env: Env K V) : Env K V := 
  filterE (fun x => InList ls x) env.

Definition filterEoutL {K V: Type} {X: BDT K}
           (ls: list K) (env: Env K V) : Env K V := 
  filterE (fun x => negb (InList ls x)) env.


(*******************************************************************)

(* given an association lists, returns the list of the values
   that have a given key *)
Definition k_filter_vs {K A} {X: BDT K} (ws: Env K A) (k: K) : list A  :=
  map snd (filterE (fun x => T_eqb x k) ws).
(*  map snd (filter (fun x => T_eqb (fst x) k) ws). *)

(* given an association lists, returns the list of the keys
   that have a given value *)
Definition v_filter_ks {K A} {X: BDT K} (ws: list (A * K))
           (j: K) : list A :=
  map fst (filterE2 (fun x => T_eqb j x) ws).
(*  map fst (filter (fun x => T_eqb j (snd x)) ws). *)

(* delates all the entries with value j from the list *) 
Definition v_delete_entry {K A} {X: BDT K} (j: K) (ls: list (A * K))  :
  list (A * K) :=
  filterE2 (fun x => negb (T_eqb j x)) ls.

Definition proper_deletion {A} {X: BDT A}
           (a: A) (ls: list A) : option (list A) :=
  if (InList ls a) then Some (remove T_eq_dec a ls) else None.  

Fixpoint is_before {J} {X: BDT J} (ls: list J) (j1 j2: J) : bool :=
  match ls with
  | nil => true
  | x :: xs => if T_eqb x j1 then true
               else if T_eqb x j2 then false
                    else is_before xs j1 j2 end.            


(*******************************************************************)

Definition Map_ct_image {A B} {X: BDT B} 
           (f: A -> B) (ls: list A) (v: B) : list A :=
  fold_right (fun x ys => if T_eqb (f x) v then x :: ys else ys) nil ls.

Definition Map_list_ct_image {A B} {X: BDT B}
           (f: A -> list B) (ls: list A) (v: B) : list A :=
  fold_right (fun x ys => if InList (f x) v then x :: ys else ys) nil ls.

Definition get_ct_image {A B} {X1: BDT A} {X2: BDT B}
           (f: A -> B) (ls: list A) (v: B) : list A :=
  nodupL _ (Map_ct_image f ls v).

Definition get_flat_ct_image {A B} {X1: BDT A} {X2: BDT B}
           (f: A -> list B) (ls: list A) (v: B) : list A :=
  nodupL _ (Map_list_ct_image f ls v).


(*******************************************************************)

Definition updateF {K V: Type} {X: BDT K} (z: K) (f: V -> V) (g: Env K V) :
  Env K V := map (fun x => if (T_eqb (fst x) z) then (fst x, f (snd x))
                          else x) g.

(* returns the list of all the values associated with a key; returns
nil both when the key is not present and when the associated list is
empty *)
Fixpoint findL {K V: Type} {X: BDT K} (m: Env K (list V)) (k: K) :
  list V := match m with
            | nil => nil
            | cons (k', xs) ls => match (T_eqb k k') with
                                  | true => xs
                                  | false => findL ls k end end.

Fixpoint find1L {K V: Type} {X: BDT K} (m: Env K V) (k: list K) :
         option V := match k with | [x] => findE m x | _ => None end.

Fixpoint findH {K V: Type} {X: BDT K} (m: Env K V) (k: list K) :
         option V := match k with | x :: _ => findE m x | _ => None
         end.

Definition findP {K A} {X: BDT K} (env: Env K A) (x: option K) :
  option A :=
  match x with | Some y => findE env y | _ => None end.

Definition inListP {K} {X: BDT K} (xs: list K) (x: option K) : bool :=
  match x with | Some y => InList xs y | _ => false end.

(* Definition fold_rightP {A B} (f: B -> A -> option A) (a: A) (ls:
list B) : option A := let f1 := fun x y => match y with | Some z => f
x z | None => None end in fold_right f1 (Some a) ls.

Definition fold_rightRS1 {A B} (f: B -> A -> RS1 A) (a: A) (ls: list
           B) : RS1 A := let f1 := fun x y => match y with | OK _ (_,
           z) => f x z | Error _ _ => Error1 end in fold_right f1 (OK1
           a) ls.

Definition fold_rightRS {A B} (f: B -> A -> RS A) (a: A) (ls: list B)
           : RS A := let f1 := fun x y => match y with | OK _ z => f x
           z | Error _ _ => ErrorN end in fold_right f1 (OK _ a) ls.

Definition fold_rightRSP1 {A B} (f: B -> A -> RS1 (option A)) (a: A)
           (ls: list B) : RS1 (option A) := let f1 := fun x y => match
           y with | OK _ (_, Some z) => f x z | OK _ (_, None) => Ret1
           None | Error _ _ => Error1 end in fold_right f1 (OK1 (Some
           a)) ls.  *)

(* Fixpoint fold_leftRS1 {A B} (f: A -> B -> RS1 A) (ls: list B) (a:
A) : RS1 A := match ls with | nil => OK1 a | x :: xs => match f a x
with | OK _ (_, z) => fold_leftRS1 f xs z | _ => Error1 end end.

Fixpoint fold_leftRS {A B} (f: A -> B -> RS A) (ls: list B) (a: A) :
           RS A := match ls with | nil => OK _ a | x :: xs => match f
           a x with | OK _ z => fold_leftRS f xs z | _ => ErrorN end
           end.  *)

Definition EnvToPMap {K A B} {X: BDT K} (f: A -> B) (env: Env K A) :
  K -> option B :=
  fun x => match (findE env x) with
           | Some a => Some (f a)
           | _ => None end.

Definition EnvToPMapM {K A B} {X: BDT K} (f: A -> option B)
           (env: Env K A) : K -> option B :=
  fun x => match (findE env x) with | Some a => f a | _ => None end.

Definition EnvToPMapL {K A B} {X: BDT K} (f: A -> list B)
           (env: Env K A) : K -> list B :=
  fun x => match (findE env x) with | Some a => f a | _ => nil end.

Fixpoint next_rec {K} {X: BDT K} (ms: list K) (k0 k1: K) : K :=
  match ms with
  | nil => k0
  | x :: xs =>
    if (T_eqb x k1) then (hd k0 xs) else (next_rec xs k0 k1) end.

(* return the element of the list that follows x, or else the first if
x is the last (using for TDMA) *)
Definition next {K} {X: BDT K} (ls: list K) (x: K) : option K :=
  match ls with
  | y :: ys => Some (next_rec ls y x)
  | nil => None end.

Definition nextL {K} {X: BDT K} (ls: list K) (x: K) : list K :=
  match ls with | y :: ys => [next_rec ls y x] | nil => nil end.

Definition nextP {K} {X: BDT K} (ls: list K) (x: option K) :
  option K := match x with | Some y => next ls y | _ => None end.


(**********************************************************************)

(* computes the preemptible sections (time points ouside from the NP
   intervals) *)
Fixpoint outside_intvs (t: nat) (ls: list (nat * nat)) : bool :=
  match ls with
  | nil => true
  | (x1, x2) :: xs => if (andb (Nat.leb x1 t) (Nat.leb t x2))
                      then false else outside_intvs t xs end.

Fixpoint within_intvs (t: nat) (ls: list (nat * nat)) : bool :=
  match ls with
  | nil => false
  | (x1, x2) :: xs => if (andb (Nat.leb x1 t) (Nat.leb t x2))
                      then true else outside_intvs t xs end.

Definition mapP {A B} (f: A -> option B) (ls: list A) : list B :=
  let g := fun x => match (f x) with
                    | Some y => [y]
                    | _ => nil end in concat (map g ls).

Definition lift_eqb (x y: option nat) : bool :=
  match (x,y) with
  | (Some v, Some w) => eqb v w
  | (None, None) => true
  | _ => false end.

Definition strict_lift_eqb (x y: option nat) : option bool :=
  match (x,y) with
  | (Some v, Some w) => Some (eqb v w)
  | _ => None end.

Definition leq_list (ls: list (nat * nat)) (t: nat) :
  list (nat * nat) :=
  filter (fun x => let y := snd x in eqb y (min y t)) ls.

(* Definition curry2 {A B C} (f: A * B -> C) : A -> B -> C := fun x y
=> f (x, y).

Definition uncurry2 {A B C} (f: A -> B -> C) : A * B -> C := fun x =>
  f (fst x) (snd x).  *)

(******************************************************************)

Definition opt_mapE {A B} (f: A -> option B) (env: Env A B) :
  Env A B := map (fun x => match (f (fst x)) with
                           | Some y => (fst x, y) | _ => x end) env.

(* Definition compare_option (m1 m2: option nat) : option comparison
:= match (m1, m2) with | (Some x1, Some x2) => Some (compare x1 x2) |
_ => None end.

Definition Map_permute {A B} (ls: list (A * B)) : list (B * A) := map
  (fun x => (snd x, fst x)) ls.

Definition Map_flip {A B C} (f: A -> B -> C) : B -> A -> C := fun y x
  => f x y.

Definition LMap_flatten {A B} (f: A -> list B) (ls: list A) : list B
  := fold_right (fun x y => (f x) ++ y) nil ls.

Definition LMap2_flatten {A1 A2 B} (f: A1 -> A2 -> list B) (ls1: list
           A1) (ls2: list A2) : list B := concat (map (fun f =>
           LMap_flatten f ls2) (fold_right (fun x y => [f x] ++ y) nil
           ls1)).

Definition opt_map {A} (f: A -> option A) (ls: list A) : list A := map
  (fun x => match (f x) with | Some y => y | _ => x end) ls.

Fixpoint zip {A B} (ls1: list A) (ls2: list B) : list (A * B) := match
  (ls1, ls2) with | (x :: xs, y :: ys) => (x, y) :: zip xs ys | _ =>
  nil end.

Definition compareP {A} (f: A -> option nat) (x y: A) (k: comparison)
           : comparison := match (f x, f y) with | (Some v, Some w) =>
           compare v w | (Some v, None) => Lt | (None, Some w) => Gt |
           (None, None) => k end.
  
Definition comparePP {A} (ff: option (A -> option nat)) (x y: A) (k:
           comparison) : comparison := match ff with | None => k |
           Some f => compareP f x y k end.

Definition compareB {A} (f: A -> nat) (x y: A) : comparison := compare
  (f x) (f y).

Definition compareF {A} (f: A -> nat) (x y: A) (k: comparison) :
           comparison := let v := compareB f x y in match v with | Eq
           => k | _ => v end.  *)

(******************************************************************)

Definition Abs2Prior {A} 
           (f0: A -> nat) (f1: A -> nat) (x: A) : (nat * nat) :=
   (f0 x, f1 x).
  

(* base priority, critical section priority, actual current priority
 *)
Variant PriorKind := BPrior | CSPrior | ACPrior.

(* abtract priority relation: pk - priority kind; bt - has task
priority; bd - forced to be deterministic; f0 - critical section
switch; f1 - critical priority; f2 - task priority; f3 - job priority;
f4 - deterministic-inducing priority *)
Definition AbsP3Prior {A} (pk: PriorKind) (bt bd: bool)
           (f0: A -> bool) (f1: A -> option nat)
           (f2: A -> option nat) (f3: A -> option nat)
           (f4: A -> nat) (x: A) : (option nat * option nat * option nat) :=
  let b0 := match pk with
            | BPrior => false
            | CSPrior => true
            | ACPrior => f0 x end
  in let nd := match (bt, b0) with
               | (true, true) => (f1 x, None)
               | (false, true) => (None, f1 x)
               | (true, false) => (f2 x, f3 x)
               | (false, false) => (None, f3 x) end
     in if bd then (nd, Some (f4 x)) else (nd, None).

Definition AbsP3PriorFI (pk: PriorKind) (bt bd: bool)
           (f0: bool) (f1: option nat)
           (f2: option nat) (f3: option nat) (f4: nat) :
  (option nat * option nat * option nat) :=
  let b0 := match pk with
            | BPrior => false
            | CSPrior => true
            | ACPrior => f0 end
  in let nd := match (bt, b0) with
               | (true, true) => (f1, None)
               | (false, true) => (None, f1)
               | (true, false) => (f2, f3)
               | (false, false) => (None, f3) end
     in if bd then (nd, Some f4) else (nd, None).

(*
Definition C2Rel (p1 p2: nat * nat) : comparison :=
  match (p1, p2) with
  | (Some x1, Some x2) => compare x1 x2
  | (Some _, None) => Gt
  | (None, Some _) => Lt
  | _ => Eq end.
*)

Definition PNRel (p1 p2: option nat) : comparison :=
  match (p1, p2) with
  | (Some x1, Some x2) => compare x1 x2
  | (Some _, None) => Gt
  | (None, Some _) => Lt
  | _ => Eq end.

(* abtract priority relation *)
Definition PN3Rel (p1 p2: option nat * option nat * option nat) :
  comparison := match (p1, p2) with
                | ((x1, x2, x3), (y1, y2, y3)) =>
                  match (PNRel x1 y1) with
                  | Eq => match (PNRel x2 y2) with
                          | Eq => PNRel x3 y3
                          | v => v end
                  | u => u end end.

(* (f1: option (A -> option nat)) (f2: A -> option nat) (f3 f4: A ->
           nat) (x y: A) : comparison := comparePP f1 x y (compareP f2
           x y (compareF f3 x y (compareB f4 x y))).  *)

(* abtract priority relation *)
Definition AbsP4Rel {A} (f1: option (A -> option nat))
           (f2: A -> option nat) (f3 f4: A -> nat) (x y: A) : comparison :=
  comparePP f1 x y (compareP f2 x y (compareF f3 x y (compareB f4 x y))).


(*******************************************************************)

Definition map_fun_env {K1 K2 V} {X1: BDT K1} (env: Env K1 (K2 -> option V)) :
  K2 -> K1 -> option V :=
  fun k2 k1 => match findE env k1 with
               | None => None
               | Some f => f k2 end.                           

Definition env_map_upd {K1 K2 V} (f: K1 -> K2 -> V -> V)
           (env: Env K1 (K2 -> V)) :
  Env K1 (K2 -> V) := mapEf2 (fun k1 v k2 => f k1 k2 (v k2)) env.


Definition update_fun {A B} {X: BDT A} (f: A -> B) (a: A) (b: B) : A -> B :=
  fun x => if T_eqb x a then b else f x.

Definition env_map_upd_one_local {K1 K2 V} {X1: BDT K1} {X2: BDT K2}
           (f: K1 -> K2 -> V -> V)
           (k1: K1) (k2: K2) (env: Env K1 (K2 -> V)) :
  Env K1 (K2 -> V) :=
  let pf := findE env k1
  in match pf with
     | None => env
     | Some f1 => let v1 := f1 k2 in                  
                  let nv := update_fun f1 k2 (f k1 k2 v1)
                  in updateE k1 nv env end.

Definition env_map_upd_one {K1 K2 V} {X1: BDT K1} {X2: BDT K2}
           (f: K1 -> K2 -> V)
           (k1: K1) (k2: K2) (env: Env K1 (K2 -> V)) :
  Env K1 (K2 -> V) :=
  match (findE env k1) with
  | None =>  env  
  | Some f1 => let nv := update_fun f1 k2 (f k1 k2)
   in updateE k1 nv env end.

Definition env_map_upd_one1 {K1 K2 V} {X1: BDT K1} {X2: BDT K2}
           (f: K1 -> V)
           (k1: K1) (k2: K2) (env: Env K1 (K2 -> V)) :
  Env K1 (K2 -> V) :=
  match (findE env k1) with
  | None =>  env  
  | Some f1 => let nv := update_fun f1 k2 (f k1)
   in updateE k1 nv env end.

Definition env_map_upd_one2 {K1 K2 V} {X1: BDT K1} {X2: BDT K2}
           (f: K2 -> V)
           (k1: K1) (k2: K2) (env: Env K1 (K2 -> V)) :
  Env K1 (K2 -> V) :=
  match (findE env k1) with
  | None =>  env  
  | Some f1 => let nv := update_fun f1 k2 (f k2)
   in updateE k1 nv env end.

Definition env_map_upd_list {K1 K2 V} {X1: BDT K1} {X2: BDT K2}
           (f: K1 -> K2 -> V)
           (k1: K1) (ks: list K2) (env: Env K1 (K2 -> V)) :
  Env K1 (K2 -> V) :=  
  fold_right (env_map_upd_one f k1) env ks.

(************************************************************************)

Definition abs_update_TB_cl1 {K1 K2 K3 V} (f: K1 -> K2 -> K3 -> V -> V)
         (v: K1 * (list (K2 * K3 * V))) : (K1 * (list (K2 * K3 * V))) :=
  let l := fst v
  in (l, mapEf2 (fun x => f l (fst x) (snd x)) (snd v)).             

Definition abs_update_TB {K1 K2 K3 V} (f: K1 -> K2 -> K3 -> V -> V)
           (ls: list (K1 * (list (K2 * K3 * V)))) :
  list (K1 * (list (K2 * K3 * V))) := 
  map (abs_update_TB_cl1 f) ls. 

(************************************************************************)

Fixpoint mk_allpaths {A} (ls: list (list A)) : list (list A) := 
  match ls with
  | nil => nil
  | xs :: xxs => let frst := mk_allpaths xxs
                 in concat (map (fun y => map (fun k => y :: k) frst) xs) end.

Definition mk_allpathsF {A} (ls: list (list A)) : list (list A) :=  
  fold_right (fun xs frst =>
                concat (map (fun y => map (fun k => y :: k) frst) xs)) nil ls.

Fixpoint mk_allpathsJ {J A} (ls: list (J * list A)) : (list (list (J * A))) :=
  match ls with
  | nil => nil
  | pp :: xxs => let frst := mk_allpathsJ xxs
      in let j := fst pp
      in let xs := snd pp                                   
      in concat (map (fun y => map (fun k => (j, y) :: k) frst) xs) end.

(************************************************************************)

Definition EEnv K1 K2 T := Env (K1 * K2) T.

Definition REEnv {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) : EEnv K2 K1 V := 
  map (fun x => let y := fst x in ((snd y, fst y), snd x)) ms.

Definition EEnvK1 {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) : Env K1 K2 := map fst ms.

Definition EEnvK2 {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) : Env K2 K1 := map fst (REEnv ms).

Definition EEnvK1L {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) : Env K1 (list K2) := mkLEnv (EEnvK1 ms).

Definition EEnvK2L {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) : Env K2 (list K1) := mkLEnv (EEnvK2 ms).

Definition findEE1to2 {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) (k1: K1) : list K2 :=
  findEL (EEnvK1 ms) k1.
  
Definition findEE2to1 {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) (k2: K2) : list K1 :=
  findEL (EEnvK2 ms) k2.

Definition EEnv1 {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) : Env K1 (K2 * V) :=
  map (fun x => let y := fst x in (fst y, (snd y, snd x))) ms.

Definition EEnv2 {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) : Env K2 (K1 * V) :=
  map (fun x => let y := fst x in (snd y, (fst y, snd x))) ms.

Definition EEnvE1 {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) : Env K1 (Env K2 V) :=
  mkLEnv (EEnv1 ms).

Definition EEnvE2 {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) : Env K2 (Env K1 V) :=
  mkLEnv (EEnv2 ms).

Definition EEnvE1L {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) : Env K1 (Env K2 (list V)) :=
  mapE mkLEnv (EEnvE1 ms).

Definition EEnvE2L {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) : Env K2 (Env K1 (list V)) :=
  mapE mkLEnv (EEnvE2 ms).

Definition findEE1 {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) (k1: K1) : Env K2 V :=
  findL (EEnvE1 ms) k1.

Definition findEE2 {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) (k2: K2) : Env K1 V :=
  findL (EEnvE2 ms) k2.

Definition findEE1L {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) (k1: K1) : Env K2 (list V) :=
  findL (EEnvE1L ms) k1.

Definition findEE2L {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) (k2: K2) : Env K1 (list V) :=
  findL (EEnvE2L ms) k2.

Definition findEE1L2 {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) (k1: K1) (k2: K2) : list V :=
  findL (findEE1L ms k1) k2.
  
Definition findEE2L2 {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) (k2: K2) (k1: K1) : list V :=
  findL (findEE2L ms k2) k1.

Definition interfK1 {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) (k1: K1) : list K1 :=
  let ls := EEnvK1 ms
  in let vs:= findEE1to2 ms k1 
  in concat (map (v_filter_ks ls) vs). 

(*
(* LEnvNE is actually not needed *)
Definition findEE1to2 {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) (k1: K1) : list K2 :=
  let ls := LEnvNE (findEE1L ms k1) in map fst ls.

(* LEnvNE is actually not needed *)
Definition findEE2to1 {K1 K2 V: Type} {X1: BDT K1} {X2: BDT K2}
           (ms: EEnv K1 K2 V) (k2: K2) : list K1 :=
  let ls := LEnvNE (findEE2L ms k2) in map fst ls.
*)

(********************************************************************)
(* Fixpoint min_list (ls: list nat) : option nat := match ls with |
nil => None | [x] => Some x | x :: xs => let m := min_list xs in match
m with | Some y => Some (min x y) | None => None end end.


(* and-or list, to help represent branching control-flow points in a
   task or job *) Inductive bunch (T: Type) : Type := BNil | AndCons
   (x: T) (y: bunch T) | OrCons (x: T) (y: bunch T).  *)
   (*******************************************************************)
   (* Definition update_partial_function {A B: Type} (f: B -> option
   A) (b: bool) (d: A) (c: B) : option A := match f c with | Some y =>
   match b with | true => Some d | _ => Some y end | _ => None end.

Definition add_1queue_entry {A} (qs: nat -> list A) (c1: nat) (j1: A)
           : nat -> list A := fun c => match qs c with | js => match
           (Nat.eq_dec c c1) with | left _ => j1 :: js | _ => js end
           end.

Definition add_2queue_entry {A} (qs: nat -> nat -> list A) (c1 k1:
           nat) (j1: A) : nat -> nat -> list A := fun c k => match qs
           c k with | js => match (Nat.eq_dec c c1, Nat.eq_dec k k1)
           with | (left _, left _) => j1 :: js | _ => js end end.

Definition ifdefelse {A} (p: option A) (y: A) : A := match p with |
  Some x => x | None => y end.  *)
  (*******************************************************************)

(* Require Import PeanoNat. *) (* Require Import ListSet.  *) (*
Require Import Equalities. *) (* Require Import Equality. *) (*
Require Import Eqdep.  Require Import Omega.  Require Import Eqdep
FunctionalExtensionality Tactics.  Require Import JMeq.  Require
Import ProofIrrelevance.  *)
