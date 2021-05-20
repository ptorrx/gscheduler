Require Import Nat.
Require Import ListSet. 
Require Import PeanoNat.
Require Import List.

Require Import AuxLib.
Require Import ArrivalData.
Require Import DataStruct.
Require Import DataLib.
Require Import State.
Require Import SchedAuxLib.
Require Import SchedLib.
Require Import FuncSpec.
Require Import FuncSpecAlt.
Require Import FuncSpecTop.
Require Import Traces.
Require Import Soundness.

Import ListNotations.

(* basic nested datatypes *)
Inductive TT : Type := CC : list TT -> TT.

Definition listsum (ls: list nat) : nat :=
  fold_right (fun x y => x + y) 0 ls.     

Fixpoint size (t: TT) : nat :=
  match t with
    CC ts => listsum (map size ts)
  end.               

(* basic recursive definition on list TT *)
Fixpoint listsize (ts: list TT) : nat :=
  match ts with
  | nil => 0
  | x :: ys => 1 + size x + listsize ys
  end.                                   

(* alternative definition with anonymous fix *)
Fixpoint listsize1 (ts: list TT) : nat :=
  match ts with
  | nil => 0
  | x :: ys => 1 + (fix size1  (t: TT) : nat :=
  match t with
    CC ts => listsum (map size1 ts)
  end) x + listsize1 ys
  end.                                   

(*
(* original definition attempt (Martin's) *)

Fixpoint listsize0 (ts: list TT) : nat :=
  match ts with
  | nil => 0
  | (CC xs) :: ys => 1 + listsize0 xs + listsize0 ys
  end.                                   
*)

(* functorial definition *)

Definition FF (f: list TT -> nat) (ls: list TT) : nat :=
  match ls with
  | nil => 0
  | x :: xs => match x with
               | CC ys => 1 + f xs + f ys
               end
  end.


(* Alternative datatype *)

Inductive TTl := CC0 | CCl : TTl -> list TTl -> TTl.

Fixpoint listsizeL (t: TTl) : nat :=
  match t with
  | CC0 => 0
  | CCl x ls => 1 + listsizeL x + listsum (map listsizeL ls) end.

(*
Inductive TT : nat -> Type := CC : forall n, list (TT n) -> (TT (S n)).

Fixpoint size (n: nat) (t: TT n) :=
  match n with
  | 0 => 0
  | S m => fix sizes => 


    match t with
           | CC _ ls => map (size m) ls
           end end.                 
                                       

Fixpoint size n (ls: list (TT n)) : nat :=
  match n with
  | 0 => match ls with
         | xs => length xs
         end
  | S m => match ls with
           | nil => 0
           | x :: xs => match x with
                        | CC _ ys => 1 + size n xs + size _ ys  
                        end
           end
  end.           



  match ls with
  | nil => 0
  | x :: xs => let z := match n with
                        | 0 => 0
                        | S m => match x with
                                 | CC m ys => size m ys
                                 end
                        end
  in 1 + size n xs + z end.                        



Fixpoint size n (ls: list (TT n)) : nat :=
  match ls with
  | nil => 0
  | x :: xs => let z := match n with
                        | 0 => 0
                        | S m => match x with
                                 | CC m ys => size m ys
                                 end
                        end
  in 1 + size n xs + z end.                        

Inductive TT := CC : list TT -> TT.

Fixpoint size (ls: list TT) (n: nat) : nat :=
  match ls with
  | nil => 0
  | x :: xs => let z := match n with
               | 0 => 0
               | S m => match x with
                        | CC ys => size ys m
                        end
               end           
  in 1 + size xs n + z
  end.  

Fixpoint size1 :=

*)
