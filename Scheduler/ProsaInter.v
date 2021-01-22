Require Import Nat.
Require Import ListSet. 
Require Import PeanoNat.
Require Import List.

Require Import AuxLib.
Require Import DataStruct.
Require Import FuncSpec.
Require Import Traces.
Require Import Soundness.

From mathcomp Require Import ssrnat ssrbool fintype.
Require Export prosa.behavior.all.
Require Import prosa.model.task.concept. 

Import ListNotations.

(********************************************************************)

(** Relation with Prosa *)

(* The job definition that corresponds more closely to the Prosa one
 *)
Record IJob : Type := IJ {
  jid : job_id ;
  inc_job : Job ;                            
  }.

(* FIXME: fantasy cast function from Type to eqType (ssreflect). In
fact, we need to define a cast for TIjob, first defining decidable
equality, etc.. *)
Variable Type2eqType : Type -> eqType.

(* The matching 'concrete' Prosa classic-style Job type *)
Definition JJ : JobType := Type2eqType IJob.

(* FIXME: to be replaced with a definition *)
Variable JJext : JJ -> IJob.

Definition map_JJext (sq: seq JJ) : list IJob :=
  map JJext sq.

(* basic translation of a Prosa arrival sequence into a scheduler one,
   ignoring scheduler activations. *)
Definition aseq_transl0 (arr_seq: arrival_sequence JJ) : Arrival_seq :=
  fun t =>
    let tjs := map_JJext (arr_seq t) in
    map (fun x => JA (arrival_time (inc_job x)) (arrival_core (inc_job x))
                     (jid x) (base_job (inc_job x))) tjs.

(* translation with the trivial activation model: the scheduler is
activated by each job arrival. *)
Definition aseq_transl (arr_seq: arrival_sequence JJ) : Arrival_seq :=
  fun t =>
    let tjs :=  aseq_transl0 arr_seq t in
    match tjs with
    | nil => nil
    | _ => QI t :: tjs end.

(* FIXME: to be replaced with a cast for (list core_id). *)
Variable Type2finType : forall A: Type, list A -> finType.

Definition CoreI (M: Model) := Type2finType core_id (model_cores M).

(* FIXME: to be replaced with definitions *)
Variable CoreIext : forall M: Model, CoreI M -> core_id.
Variable CoreIin : forall M: Model, core_id -> option (CoreI M).

(* instantiation of ProcessorState *)

Definition scheduled_onI (M: Model) (j: JJ) (cenv: CEnv)
           (k: CoreI M) : bool :=
  let i := jid (JJext j) in
  let c := CoreIext M k in   
  match (findE cenv c) with
  | Some x => Nat.eqb i (ci_job x)
  | _ => false end.                

Definition service_inI_aux (M: Model) (j: JJ) (cenv: CEnv)
           (c: core_id) (w: work) : work :=
  match (CoreIin M c) with
  | Some x => match scheduled_onI M j cenv x with
                      | true => w + 1
                      | false => w end
  | _ => w end.              

Definition service_inI (M: Model) (j: JJ) (cenv: CEnv) : work :=
  fold_right (service_inI_aux M j cenv) 0 (map fst cenv).


(* The concrete processor state is given by the core environment, 
   associating core ids with core info: 
      CEnv := list (core_id * Core_info)
*)
Program Instance CState (M: Model) : ProcessorState JJ CEnv :=
        {
           Core := CoreI M ;  
           scheduled_on := scheduled_onI M ; 
           service_in := service_inI M ;  
        }.
Next Obligation.
Admitted.

(* the concrete Prosa schedule type *) 
Definition CSchedule := instant -> CEnv. 

(* Associates scheduler trace to Prosa schedule, up to time tm.  It
   says that for each t up to tm, there is a slice that covers t, and
   the Prosa schedule for that time is the core_env of the slice. *)
Definition sched_transl (M: Model) (arv: Arrival_seq)
           (sls: list (Slice M arv)) (f: CSchedule) (tm: time) : Prop :=
  forall t, t < tm -> exists sl, In sl sls /\
                               slice_start_time M arv sl <= t /\
                               slice_end_time M arv sl > t /\
                               core_env (slice_sched_state M arv sl) = f t.

(* Prosa relation of interest, to be defined. This should be the
   translation of the correctness statement, parametried by the policy
   in M. *)  
Variable TimedRel : Model -> arrival_sequence JJ -> CSchedule -> time -> Prop.

(* Once TimedRel is appropriately instantiated, this gives the
statement of the refinement relation: for each Prosa arrival sequence
and for each scheduler trace relaed to its translation, there is a
Prosa schedule which corresponds to the trace, and which satisfies the
relation of interest. This means that the behaviour of the scheduler
is included in the behaviour of the Prosa model, i.e. that Prosa can
always simulate the scheduler, or equivalently, that the scheduler
backward-simulates the Prosa model. Once the Correctness therem is
proved, this one could be proved on its top, using the translation
definitions. *)
Definition Refinement (M: Model) (arr_seq: arrival_sequence JJ) : Prop :=
     let arvT := aseq_transl arr_seq in  
     forall sls: list (Slice M arvT),  
       SchedTrace M arvT sls ->
       let tm := end_seq_time M arvT sls in
       exists sch: CSchedule,
         sched_transl M arvT sls sch tm /\          
         forall t: time,
           t < tm ->
           TimedRel M arr_seq sch t.



