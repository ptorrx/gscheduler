Require Import Nat.
Require Import ListSet. 
Require Import PeanoNat.

From mathcomp Require Import ssrnat ssrbool fintype.
Require Export prosa.behavior.all.
Require Import prosa.model.task.concept. 

Require Import AuxLib.
Require Import FuncSpec. 

Record TIJob : Type := TJ {
  arrival_time : instant ;
  arrival_core : core_id ;
  ijob : IJob ;                            
  }.

Variable Type2eqType : Type -> eqType.

Definition JJ : JobType := Type2eqType TIJob.

Variable JJx : JJ -> TIJob.

Definition map_JJx (sq: seq JJ) : list TIJob :=
  map JJx sq.

Definition aseq_transl (arvs: arrival_sequence JJ) : Arrival_seq :=
  fun t =>
    let tjs := map_JJx (arvs t) in
    map (fun x => JA (arrival_time x) (arrival_core x) (ijob x)) tjs.

Instance PPState : ProcessorState JJ SchedState.
Admitted.

Definition PSchedule := schedule SchedState.

