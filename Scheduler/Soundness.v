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

(** Scheduler correctness *)

(* we assume the scheduler is activated at time 0 *)
Parameter QI_start : forall arv: Arrival_seq, QI_in arv 0. 

Definition QI_asm (M: Model) (arv: Arrival_seq) :
  QI_in arv (ModelTime (InitModelFrame M)) :=
  QI_in_simpl M arv (QI_start arv).

(* Scheduler trace, associating an arrival sequence and a sequence of slices *)
Definition SchedTrace (M: Model) (arv: Arrival_seq)
           (sls: list (Slice M arv)) : Type :=
  SliceSeq M arv (QI_asm M arv) sls -> Prop.

(* In the scheduler state sst, j1 has higher priority than j2. j1 and
   j2 are actually identifiers, and they are associated to
   (incomplete) jobs in the job environment of sst. The scheduling
   policy is specified in the model M. *)
Definition HrPrior (M: Model) (sst: SchedState) (j1 j2: job_id) : Prop :=
  let fenv := full_env sst in
  let m1 := findE fenv j1 in
  let m2 := findE fenv j2 in
  forall (fi1 fi2: FInfo), (m1 = Some fi1) -> (m2 = Some fi2) ->
              DHEqPrior (model_ts_policy M) (j1, fi1) (j2, fi2) = true.

(* The scheduler state is correct from the point of view of
   scheduling: each scheduled job, if preemptible, has higher priority
   than all the ready jobs which are runnable on the same core. *)
Definition SchedState_correct (M: Model) (sst: SchedState) : Prop :=
  forall c: core_id, inList (mcores sst) c = true ->
  forall j1: job_id, currently_executing sst c = Some j1 ->
             is_preemptible sst j1 ->                                       
  forall j2: job_id, can_run_on M (full_env sst) j2 c ->
                     is_not_blocked sst j2 ->                                   
  HrPrior M sst j1 j2.                                    

(* Basic work conservation property: if no job is scheduled on a core,
   then all the jobs that are runnable on that core must be blocked. *)
Definition SchedState_wconserv (M: Model) (sst: SchedState) : Prop :=
  forall c: core_id,  inList (mcores sst) c = true ->
                      currently_executing sst c = None ->
  forall j: job_id, can_run_on M (full_env sst) j c ->
                     is_blocked sst j.                                    

(* The correctness statement for the scheduler: every scheduler state
in the trace is correct and work conserving. This definition should be
provable as a theorem. Since the scheduler state is preserved through
the slice, it suffices to consider one for each. *)
Definition Correctness (M: Model) (arv: Arrival_seq)
           (sls: list (Slice M arv))
           (p: SchedTrace M arv sls) : Prop :=
  forall sl: Slice M arv, In sl sls ->
                          let sst := slice_sched_state M arv sl in
                          SchedState_correct M sst /\
                          SchedState_wconserv M sst.


(********************************************************************)

(** Relation with Prosa *)

(* The job definition that corresponds more closely to the Prosa one
*)
Record TIJob : Type := TJ {
  arrival_time : instant ;
  arrival_core : core_id ;
  ijob : IJob ;                            
  }.

(* FIXME: dummy (inconsistent!) cast function from Type (CC) to eqType
(ssreflect). Needs to be replaced with an actual cast for TIjob. *)
Variable Type2eqType : Type -> eqType.

(* The matching 'concrete' Prosa classic-style Job type *)
Definition JJ : JobType := Type2eqType TIJob.

(* FIXME: to be replaced with a definition *)
Variable JJext : JJ -> TIJob.

Definition map_JJext (sq: seq JJ) : list TIJob :=
  map JJext sq.

(* basic translation of a Prosa arrival sequence into a scheduler one,
   ignoring scheduler activations. *)
Definition aseq_transl0 (arvs: arrival_sequence JJ) : Arrival_seq :=
  fun t =>
    let tjs := map_JJext (arvs t) in
    map (fun x => JA (arrival_time x) (arrival_core x) (ijob x)) tjs.

(* translation with the trivial activation model: the scheduler is
activated by each job arrival. *)
Definition aseq_transl (arvs: arrival_sequence JJ) : Arrival_seq :=
  fun t =>
    let tjs :=  aseq_transl0 arvs t in
    match tjs with
    | nil => nil
    | _ => QI t :: tjs end.


(* FIXME: another fluffy cast function, to be replaced with a serious
cast for (list core_id). *)
Variable Type2finType : Type -> finType.

Definition CoreI := Type2finType (list core_id).

(* FIXME: to be replaced with a definition *)
Variable CoreIext : CoreI -> core_id.
Variable CoreIin : core_id -> CoreI.

(* instantiation of ProcessorState *)

Definition scheduled_onI (j: JJ) (cenv: CEnv) (k: CoreI) : bool :=
  let i := i_id (ijob (JJext j)) in
  let c := CoreIext k in   
  match (findE cenv c) with
  | Some x => Nat.eqb i (xjob_id x)
  | _ => false end.                

Definition service_inI_aux (j: JJ) (cenv: CEnv) (c: core_id) 
  (w: work) : work := match scheduled_onI j cenv (CoreIin c) with
                      | true => w + 1
                      | false => w end.                

Definition service_inI (j: JJ) (cenv: CEnv) : work :=
  fold_right (service_inI_aux j cenv) 0 (map fst cenv).


(* The concrete processor state is given by the core environment, 
   associating core ids with core info: 
      CEnv := list (core_id * Core_info)
*)
Program Instance CState : ProcessorState JJ CEnv :=
        {
           Core := CoreI ;  
           scheduled_on := scheduled_onI ; 
           service_in := service_inI ;  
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
statement of the refinement relation: for each scheduler trace, there
is a Prosa schedule which corresponds to the trace, and which
satisfies the relation of interest. This means that the behaviour of
the scheduler is included in the behaviour of the Prosa model,
i.e. that Prosa can always simulate the scheduler, or equivalently,
that the scheduler backward-simulates the Prosa model. Once the
Correctness therem is proved, this should be proved on its top, using
the translation definitions. *)
Definition Refinement (M: Model) (arv: arrival_sequence JJ) : Prop :=
     let arvT := aseq_transl arv in  
     forall sls: list (Slice M arvT),  
       SchedTrace M arvT sls ->
       let tm := end_seq_time M arvT sls in
       exists sch: CSchedule,
         sched_transl M arvT sls sch tm /\          
         forall t: time,
           t < tm ->
           TimedRel M arv sch t.



