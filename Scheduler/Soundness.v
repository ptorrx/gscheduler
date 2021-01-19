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

Check service.pending.

(** State properties *)

Definition is_blocked (sst: SchedState) (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env sst) j = Some x ->
                      blocked x = true.

Definition is_not_blocked (sst: SchedState) (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env sst) j = Some x ->
                      blocked x = false.

Definition is_preemptible_prop (sst: SchedState) (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env sst) j = Some x ->
  forall c: Core_info, ci_job c = Some j ->                     
                      preemptible_cond x = true \/
                      just_scheduled c = true.

Definition is_preemptible_gen_prop (sst: SchedState) (j: job_id) : Prop :=
  forall x: Job_info, findE (job_env sst) j = Some x ->
  forall c: Core_info, ci_job c = Some j ->                     
                      preemptible_cond x = true \/
                      just_scheduled c = true \/ 
                      blocked x = true \/
                      pending x = false.



(*****************************************************************)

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
Definition HrPrior (M: Model) (sst: SchedState) (c: cluster_id)
           (j1 j2: job_id) : Prop :=
  let fenv := full_env sst in
  let m1 := findE fenv j1 in
  let m2 := findE fenv j2 in
  forall (fi1 fi2: FInfo), (m1 = Some fi1) -> (m2 = Some fi2) ->
              DHEqPrior (model_task_pol M) c (j1, fi1) (j2, fi2) = true.

(* at the end of the scheduling cycle, every scheduled job is pending,
   runnable w.r.t to the cluster it is scheduled on, it is neither
   blocked nor task-blocked *)
Definition SchedState_safe (M: Model) (sst: SchedState) : Prop :=
  forall c: core_id, inList (mcores sst) c = true ->
  forall j: job_id, currently_executing sst c = Some j ->
            exists jj: Job_info, findE (job_env sst) j = Some jj /\    
            can_run_on M (cluster_env sst) (full_env sst) j c /\ 
            is_not_blocked sst j /\
            pending jj = true /\
            job_is_not_task_blocked_on_coreE (core_env sst)
                                             (cluster_env sst)
                                             (job_env sst) c j.

(* The scheduler state is correct from the point of view of
   scheduling: each scheduled job, if preemptible, has higher priority
   than all the ready jobs which are runnable in the same cluster and
   are not running. This is expressed by contraposing: if a job is
   ready and runnable in the cluster, and it has higher priority than
   the given, preemptible on, then it is executing.  Notice that (by
   our definitions) every job is instantly preemptible at the start of
   its execution. *)
Definition SchedState_correct (M: Model) (sst: SchedState) : Prop :=
  forall l: cluster_id, inList (mclusters sst) l = true ->
  forall c: core_id, mcore2cluster sst c = l ->                       
  forall j1: job_id, currently_executing sst c = Some j1 ->
             is_preemptible_prop sst j1 ->          
  forall j2: job_id,
    (exists jj: Job_info, findE (job_env sst) j2 = Some jj /\
                designated_cluster jj = l) /\          
    (exists c1: core_id, mcore2cluster sst c1 = l /\
                    can_run_on M (cluster_env sst) (full_env sst) j2 c1) ->
                is_not_blocked sst j2 ->
                job_is_not_task_blocked_in_clusterE 
                                             (cluster_env sst)
                                             (job_env sst) l j2 ->  
                HrPrior M sst l j2 j1 ->
                is_executing (cluster_env sst) (core_env sst) j2.

(*
Definition SchedState_correct (M: Model) (sst: SchedState) : Prop :=
  forall c: core_id, inList (mcores sst) c = true ->
  forall j1: job_id, currently_executing sst c = Some j1 ->
             is_preemptible_prop sst j1 ->          
  forall j2: job_id, can_run_on M (cluster_env sst) (full_env sst) j2 c ->
                     is_not_blocked sst j2 ->
                     job_is_not_task_blocked_on_coreE (core_env sst)
                                             (cluster_env sst)
                                             (job_env sst) c j2 ->  
                     HrPrior M sst j2 j1 ->
                     is_executing (core_env sst) j2.
*)

(* Basic conservation property: if no job is scheduled on a core, then
   all the jobs that are runnable on that core must be blocked, or
   task_blocked. *)
Definition SchedState_wconserv (M: Model) (sst: SchedState) : Prop :=
  forall c: core_id, inList (mcores sst) c = true ->
                     currently_executing sst c = None ->
  forall j: job_id, can_run_on M (cluster_env sst) (full_env sst) j c ->
                    is_blocked sst j \/
                    job_is_task_blocked_on_coreE
                      (core_env sst) (cluster_env sst)
                      (job_env sst) c j \/
                    is_executing (cluster_env sst) (core_env sst) j.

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
                          SchedState_wconserv M sst /\
                          SchedState_safe M sst.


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



