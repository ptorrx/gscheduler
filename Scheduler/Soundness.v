Require Import Nat.
Require Import ListSet. 
Require Import PeanoNat.

From mathcomp Require Import ssrnat ssrbool fintype.
Require Export prosa.behavior.all.
Require Import prosa.model.task.concept. 

Require Import AuxLib.
Require Import FuncSpec2.
Require Import Traces.


Record TIJob : Type := TJ {
  arrival_time : instant ;
  arrival_core : core_id ;
  ijob : IJob ;                            
  }.

Variable Type2eqType : Type -> eqType.

Definition JJ : JobType := Type2eqType TIJob.

Variable JJext : JJ -> TIJob.

Definition map_JJext (sq: seq JJ) : list TIJob :=
  map JJext sq.

Definition aseq_transl (arvs: arrival_sequence JJ) : Arrival_seq :=
  fun t =>
    let tjs := map_JJext (arvs t) in
    map (fun x => JA (arrival_time x) (arrival_core x) (ijob x)) tjs.

Instance SStState : ProcessorState JJ SchedState.
Admitted.

Definition SStSchedule := schedule SchedState.

Instance MFrState : ProcessorState JJ ModelFrame.
Admitted.

Definition MFrSchedule := schedule ModelFrame.

