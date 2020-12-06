Require Import Nat.
Require Import ListSet. 
Require Import PeanoNat.
Require Import List.

From mathcomp Require Import ssrnat ssrbool fintype.
Require Export prosa.behavior.all.
Require Import prosa.model.task.concept. 

Require Import AuxLib.
Require Import FuncSpec.
Require Import Traces.

Import ListNotations.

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

Definition aseq_transl0 (arvs: arrival_sequence JJ) : Arrival_seq :=
  fun t =>
    let tjs := map_JJext (arvs t) in
    map (fun x => JA (arrival_time x) (arrival_core x) (ijob x)) tjs.

Definition aseq_transl (arvs: arrival_sequence JJ) : Arrival_seq :=
  fun t =>
    let tjs := map_JJext (arvs t) in
    match tjs with
    | nil => nil
    | _ =>            
      QI t ::
         map (fun x => JA (arrival_time x) (arrival_core x) (ijob x)) tjs end.

Instance IState : ProcessorState JJ SchedState.
Admitted.

Definition ISchedule := schedule SchedState.

Instance MState : ProcessorState JJ ModelFrame.
Admitted.

Definition MSchedule := schedule ModelFrame.

Fixpoint end_seq_time (M: Model) (arv: Arrival_seq)
         (sls: list (Slice M arv)) : time :=
  match sls with
  | nil => 0
  | [x] => ModelTime (slice_end M arv x)           
  | _ :: xs => end_seq_time M arv xs end.           

Lemma QI_in_arv (M: Model) (arv: Arrival_seq) :
   QI_in (arv (ModelTime (InitModelFrame M))).
Admitted.

Definition SchedProp (M: Model) (arv: Arrival_seq)
           (sls: list (Slice M arv)) : Type :=
  SliceSeq M arv (QI_in_arv M arv) sls -> Prop.

Definition sched_transl (M: Model) (arv: Arrival_seq)
           (sls: list (Slice M arv)) : MSchedule -> time -> Prop.
Admitted.
  
Variable TimedRel : Model -> arrival_sequence JJ -> MSchedule -> time -> Prop.

Definition Correct (M: Model) (arv: arrival_sequence JJ) : Prop :=
     let arvT := aseq_transl arv in  
     forall sls: list (Slice M arvT),  
       SliceSeq M arvT (QI_in_arv M arvT) sls ->
       let tm := end_seq_time M arvT sls in
       exists sch: MSchedule,
         sched_transl M arvT sls sch tm /\          
         forall t: time,
           t < tm ->
           TimedRel M arv sch t.


