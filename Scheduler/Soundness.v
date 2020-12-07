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

Definition Refinement (M: Model) (arv: arrival_sequence JJ) : Prop :=
     let arvT := aseq_transl arv in  
     forall sls: list (Slice M arvT),  
       SliceSeq M arvT (QI_in_arv M arvT) sls ->
       let tm := end_seq_time M arvT sls in
       exists sch: MSchedule,
         sched_transl M arvT sls sch tm /\          
         forall t: time,
           t < tm ->
           TimedRel M arv sch t.

Definition GtPrior (M: Model) (sst: SchedState) (j1 j2: job_id) : Prop :=
  let fenv := full_env sst in
  let m1 := findE fenv j1 in
  let m2 := findE fenv j2 in
  forall (fi1 fi2: FInfo), (m1 = Some fi1) -> (m2 = Some fi2) ->
              DHEqPrior (model_ts_policy M) (j1, fi1) (j2, fi2) = true.

Definition is_not_blocked (sst: SchedState) (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env sst) j = Some x ->
                      blocked x = false.

Definition is_blocked (sst: SchedState) (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env sst) j = Some x ->
                      blocked x = true.

Definition is_preemptible (sst: SchedState) (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env sst) j = Some x ->
                      preemptible_cond x = true.

Definition SchedState_correct (M: Model) (sst: SchedState) : Prop :=
  forall c: core_id, inList (mcores sst) c = true ->
  forall j1: job_id, currently_executing sst c = Some j1 ->
             is_preemptible sst j1 ->                                       
  forall j2: job_id, can_run_on M (full_env sst) j2 c ->
                     is_not_blocked sst j2 ->                                   
  GtPrior M sst j1 j2.                                    

Definition SchedState_wconserv (M: Model) (sst: SchedState) : Prop :=
  forall c: core_id,  inList (mcores sst) c = true ->
                      currently_executing sst c = None ->
  forall j: job_id, can_run_on M (full_env sst) j c ->
                     is_blocked sst j.                                    

Definition Correctness (M: Model) (arv: Arrival_seq)
           (sls: list (Slice M arv))
           (p: SliceSeq M arv (QI_in_arv M arv) sls) : Prop :=
  forall sl: Slice M arv, In sl sls ->
                          let sst := slice_sched_state M arv sl in
                          SchedState_correct M sst /\
                          SchedState_wconserv M sst.

