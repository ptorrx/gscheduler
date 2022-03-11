Require Import Nat.
Require Import PeanoNat.
Require Import List.

Import ListNotations.
Import Nat.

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

Definition Map_image {A B} (f: A -> B) (ls: list A) : list B :=
  fold_right (fun x ys => (f x) :: ys) nil ls.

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
Fixpoint qsort_R {A} (f: A -> A -> bool) (ls: list A) : list A :=
  match ls with
  | nil => nil
  | x :: xs => let ys := qsort_R f xs in 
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

Definition is_not_empty {T} (ls: list T) : bool :=
  match ls with
  | nil => false
  | _ => true
  end.         

Definition is_some {T} (ls: option T) : bool :=
  match ls with
  | None => false
  | _ => true
  end.         

(* min_list *)
Fixpoint list_minP (ls: list nat) : option nat :=
  match ls with
  | nil => None
  | [x] => Some x
  | x :: xs => let m := list_minP xs
               in match m with
                  | Some y => Some (min x y)
                  | None => None end end.           

Fixpoint list_min (ls: list nat) : nat :=
  match ls with
  | nil => 0
  | [x] => x
  | x :: xs => let y := list_min xs in (min x y) end.           


Fixpoint list_maxP (ls: list nat) : option nat :=
  match ls with
  | nil => None
  | [x] => Some x
  | x :: xs => let m := list_maxP xs
               in match m with
                  | Some y => Some (max x y)
                  | None => None end end.           

Fixpoint list_max (ls: list nat) : nat :=
  match ls with
  | nil => 0
  | [x] => x
  | x :: xs => let y := list_max xs in (max x y) end.           

(* and-or list, to help represent branching control-flow points in a
   task or job *)
Inductive bunch (T: Type) : Type := BNil
                                    | AndCons (x: T) (y: bunch T)      
                                    | OrCons (x: T) (y: bunch T).

(*******************************************************************)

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


Definition mk_prt_graph {A B} (f: A -> option B) (x: A) : option (A * B) :=
  match (f x) with
  | Some y => Some (x, y)
  | None => None end.                 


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

Definition option_default {T} (x: T) (y: option T) : T :=
  match y with Some x0 => x0 | _ => x end.

(**********************************************************************)

