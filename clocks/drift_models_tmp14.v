Require Import Nat.
Require Import ListSet. 
Require Import PeanoNat.

From mathcomp Require Import ssrnat ssrbool fintype.
Require Export prosa.behavior.all.
Require Import prosa.model.task.concept. 

(* time as in Prosa.classic, either instant or duration *)
Definition time := nat.

Definition in_set := set_mem Nat.eq_dec.

(* Variable seq2set : forall T: Type, seq T -> (set T). *)

(*
Require Import prosa.classic.model.time prosa.classic.util.all.
Require Import prosa.classic.implementation.task.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.

Import Time.
*)

(* SUMMARY.

A plain model in Prosa is basically defined by a relation between
arrival sequences and schedules (functions on discrete time), given a
signature that includes tasks, jobs, and processor states. The
relation is basically a specification of the scheduling policy.

A drift model is obtained by extending the signature of a plain model
with clocks (or transaction identifiers, where each transaction is a
set of tasks executed on a processor), and a map from clocks to drift
factors. Schedules apply to buses (so, a processor here is actually a
bus). We can call base model (or ideal model) the plain one we start
from. Any drift model where either there is a single clock or all the
clocks have the same drift is trivially equivalent to the base model
(and we can call ideal model any of these, too).

In order to apply Prosa definitions and analysis to a drift model, we
need to translate it to a plain one somehow, i.e. we need to eliminate
clocks. Conceptually, we can do this by shifting from clock drifts to
a drift-sensitive rescaling of all the time values in the model
(periods, arrivals, costs, deadlines, etc.).

With pen and paper, we can define drifts as real numbers, translate
the drift model to one based on real time (multiplying each time value
by the associated drift), and then re-discretize the real model
somehow, to obtain a plain model that we call the embedded one.

  BaseModel <~~ DriftModel ===> RealModel ===> EmbeddedModel

In Coq, to save us from going through real numbers, we can use a
discrete definition of drift based on an implicit notion of rescaling.

  BaseModel <~~ DriftModel ===> EmbeddedModel
  
An embedded model can then be defined as a plain model on the rescaled
arrival sequences, using the base model relation (assuming this
relation does not depend on additional time values, which would
otherwise need to be rescaled). Rescaling arrival sequences may alter
the order of job arrival locally (though it is easy to constrain this
not to happen), and it will alter that order globally, in the long run
(by comulation of drifts). Still, arrival rescaling can be determined
in a compositional way. There is no comparably easy and precise way to
rescale the schedules, unless we implement the scheduler. In general,
the schedules of the embedded model may differ in non-compositional
ways from those in the base model, both because the drifts might lead
to schedule jobs in a different sequential order and because of idle
times.

Nonetheless, we can constrain the definition of embedded model so to
ensure that order preservation holds, locally, for arrivals as well as
for schedules. This definition can also work as an abstract constraint
on the drifts.  *)

(*******************************************************************)

(* CLOCK DRIFT MODELS *)

(* Simplified form of plain Prosa model.
   Concrete tasks and jobs, refactored from classic/implementation *)

Definition TaskId := nat.

Definition JobId := nat.

(* time information in a task *)
Record taskInfo :=
    {  
      task_cost: time;
      task_period: time;
      task_deadline: time       
    }.

(* concrete task *)
Record task :=
    {
      task_id: TaskId;   
      task_info: taskInfo      
    }.

(* additional time information in a job *)
Record jobInfo :=
    {
      job_arrival: time;
      job_cost: time;
      job_deadline: time;
    }.

(* concrete job *)
Record job :=
    {
      job_id: JobId;
      job_info: jobInfo;
      job_task: task
    }.

Definition JobTask (j: job) : TaskId := task_id (job_task j).

(* In a model, we assume we have a given set of tasks identifiers *)
Variable ModelTasks : set TaskId.

(* sanity condition on jobs wrt tasks *)
Hypothesis JobTaskHyp : forall j: job,
        in_set (JobTask j) ModelTasks.

(* simplified type for arrival sequences 
   (ignoring compatibility with ssrflect for now) *)
Definition arrival_seq := instant -> seq job.

(* the type of bus states. QUESTION: is there any relationship between
   buses and clocks? Is it possible to constrain a bus with respect to
   the clocks? *)
Variable PState : Type.

(* the base model relation *)
Variable base_model : arrival_seq -> schedule PState -> Prop.


(**********************************************************************)

(* Drift model *)

(* The type of clock identifiers. Each clock is implicitly associated
   to a transaction (a set of tasks executed on a processor). *)
Definition clock := nat.

(* The scaling factor by which discrete time granularity is encreased,
   large enough to allow for all the drifts in the model to be
   represented. We can call this also ideal (or basic) drift. We scale
   up base time by the ideal drift and identify it with the slowest
   clock in the model. *)
Variable Scale : nat.

(* A drift factor is associated to each clock. *)
Variable Drift : clock -> nat.

Variable Ideal : nat.

(* Main general condition on drifts. Drifts are bounded by Scale.
   Notice that, since ideal time is going to be rescaled by Scale, the
   larger is the drift factor, the smaller the actual drift.
 *)
Hypothesis DriftMainCondition: forall c, Drift c <= Scale.

Hypothesis IdealMainCondition: Ideal <= Scale.

(*
(* In order to constrain drifts, we introduce explicit bounds on them. *) 
Variable DriftBound : clock -> nat.

(* Drift bounds are constrained by Scale as muuch as drifts. *)
Hypothesis BoundMainCondition: forall c, DriftBound c <= Scale.

(* Drifts are constrained by the bounds. *)
Hypothesis DriftBoundCondition: forall c, Drift c >= DriftBound c. 
*)

(* In the model, we assume we have a given set of clocks *)
Variable ModelClocks : set clock.

(*
(* Just convenient: assume that at least one of the clocks in the
   drift model has the basic drift. *)
Hypothesis DriftId : exists c, in_set c ModelClocks
                            /\ Drift c = Scale.
*)

(* The main function to rescale time values (instants and durations)
   with respect to a clock.  *)
Definition time_drift (c: clock) (t: time) := t * (Drift c).

(* the model maps tasks to clocks (this gives the transactions) *)
Variable TaskClock : TaskId -> clock.

(* sanity condition on tasks wrt clocks *)
Hypothesis TaskClockHyp : forall i: TaskId,
        in_set i ModelTasks -> in_set (TaskClock i) ModelClocks.

(*
Definition taskDriftBound (tsk: task) : nat :=
   DriftBound (TaskClock (task_id tsk)).
*)

Definition TaskDrift (i: TaskId) : nat := Drift (TaskClock i).

Definition taskDrift (tsk: task) : nat := TaskDrift (task_id tsk).

Definition JobClock (j: job) : clock := TaskClock (JobTask j).

Definition JobDrift (j: job) : nat := Drift (JobClock j).

(***********************************************************************)

Section EMBED.

(* Embedding drift models *)

(* Rescaling functions for jobs and tasks, to translate from the 
   drift model to the embedded one.
*)

Definition rescale_task_info (tk: taskInfo) (c: clock) : taskInfo :=
  {| task_cost := time_drift c (task_cost tk) ;
     task_period := time_drift c (task_period tk) ;
     task_deadline := time_drift c (task_deadline tk)
  |}.                              

Definition translate_task (tk: task) (c: clock) : task :=
  {| task_id := task_id tk ;
     task_info := rescale_task_info (task_info tk) c
  |}.  

Definition transl_task (tk: task) : task :=
  translate_task tk (TaskClock (task_id tk)).

Definition rescale_job_info (j: jobInfo) (c: clock) : jobInfo :=
  {| job_arrival := time_drift c (job_arrival j) ;
     job_cost := time_drift c (job_cost j) ;
     job_deadline := time_drift c (job_deadline j)
  |}.                              

Definition translate_job (j: job) : job :=
  let c := JobClock j in
  {| job_id := job_id j ;
     job_info := rescale_job_info (job_info j) c ;
     job_task := translate_task (job_task j) c                          
  |}.  

(* Translation of arrival sequences *)

(* Projection from an arrival sequence: job arrivals on a clock *)
Definition arrival_seq_on (asq: arrival_seq) (c : clock) : arrival_seq :=
    fun t => [seq j <- asq t | JobClock j == c].

(* Relation between base arrival sequence asq1 and translated one
   asq2. asq2 is defined on finer-grained discrete time T2. For each
   clock c, asq2 arrivals at each T2 instant that matches a T1 instant
   for c agree with those on asq1.  *)
Definition transl_arr_seq (asq1 asq2: arrival_seq) : Prop :=
  forall t1 c, let ls := arrival_seq_on asq1 c t1 in
               let t2 := time_drift c t1 in
               arrival_seq_on asq2 c t2 = map translate_job ls /\
               forall t3, t2 < t3 < t2 + Drift c ->
                  arrival_seq_on asq2 c t3 = nil.        

(* General notion of drift model relation: we only constrain the
   arrival sequences to be the translation of base model ones; we do
   not constrain the resulting schedules, other than to comply with
   the base model policy. *)
Definition embedded_drift_model : arrival_seq -> schedule PState -> Prop :=
  fun asq sch => exists asq0 sch0, transl_arr_seq asq0 asq      
                           /\ base_model asq0 sch0 
                           /\ base_model asq sch.

(**********************************************************************)

(* Relations on arrival sequences (examples) *)

(* Temporary fix (replaces arrival_between). *)
Definition arrivals_between' (asq: arrival_seq) (t1 t2 : instant) : seq job. 
Admitted.

(* same arrivals on sequence asq1 and its transaltion asq2 
   in the same interval (rescaled wrt asq2) *)
Definition same_arrivals (asq1 asq2: arrival_seq)
           (t1 t2: time) : Prop :=
  arrivals_between' asq1 t1 t2 =
  arrivals_between' asq2 (t1 * Scale) (t2 * Scale). 

(* same order of arrival in the two sequences - quantitative notion:
   at each base time instant, the set of arrivals has to be the same
   (across the rescaling) *)
Definition ordered_same_arrivals (asq1 asq2: arrival_seq)
           (t1 t2: time) : Prop :=
  forall t, t1 <= t -> t <= t2 ->
            same_arrivals asq1 asq2 t1 t.

Definition jobArrival (j: job) := job_arrival (job_info j).

(* Less-than for job arrivals *)
Definition arrival_lt (asq: arrival_seq) 
           (jA jB: job) : Prop :=
    jobArrival jA < jobArrival jB.
  
(* Qualitative notion: equivalence of the less-than relation 
   across the two sequences. *) 
Definition arrival_lt_equiv (asq1 asq2: arrival_seq) (jA jB: job) : Prop :=
    arrival_lt asq1 jA jB <-> arrival_lt asq2 jA jB. 

(* The less-than relation is the same in an interval 
   across the two sequences (using the qualitative notion). *) 
Definition full_arrival_lt_equiv (asq1 asq2: arrival_seq)
           (t1 t2: time) : Prop :=
  same_arrivals asq1 asq2 t1 t2 /\ 
  forall jA jB,
    List.In jA (arrivals_between' asq1 t1 t2) ->
    List.In jB (arrivals_between' asq1 t1 t2) ->
    arrival_lt_equiv asq1 asq2 jA jB.

(*******************************************************************)

(* Relations on schedules (examples) *)

(* PROBLEMATIC: pointwise translation of a schedule. Defining it
   probably amounts to implementing an abstract machine for scheduling
   policies, but even there seems to be plenty of non-determinism. We
   know how to rescale jobs, but what about idle times?  *)
Definition pointwiseTranslationRelation (s1 s2: schedule PState) : Prop.
Admitted.
    
(* Start of job execution wrt a schedule *)
Definition start_exec (sch: schedule PState) (j: job) : time.
Admitted.

(* Completion of job execution wrt a schedule (to be treated
   similarly to start_exec) *)
Definition complete_exec (sch: schedule PState) (j: job) : time.
Admitted.

(* Job execution starts in interval wrt a schedule *)
Definition start_exec_between (sch: schedule PState) (t1 t2: time)
           (j: job) :=
  start_exec sch j <= t1 /\ start_exec sch j < t2.

(* Quantitaive notion: essentially, the set of the job starts is the
   same across the two schedules, modulo base time rescaling *)
Definition related_start_exec (sch1 sch2: schedule PState)
           (t1 t2: time) : Prop :=
  forall j, start_exec_between sch1 t1 t2 j <->
            start_exec_between sch2 (t1 * Scale) (t2 * Scale) j.

(* Probably too strong: precisely preserves start order, under a
   (somehow arbitrary) rescaling. *)
Definition eq_order_start_exec (sch1 sch2: schedule PState)
           (t1 t2: time) : Prop :=
  forall t, t1 <= t -> t <= t2 ->
            related_start_exec sch1 sch2 t1 t.

(* Less-than wrt execution start *)
Definition start_exec_lt (sch: schedule PState)
           (jA jB: job) : Prop :=
  start_exec sch jA < start_exec sch jB.

(* Qualitative notion: equivalence of the less-than relation 
   across the two schedules. *)
Definition start_exec_lt_equiv (sch1 sch2: schedule PState)
           (jA jB: job) : Prop :=
  start_exec_lt sch1 jA jB <-> start_exec_lt sch2 jA jB. 
 
(* The less-than relation is the same in an interval across the two
   sequences and the corresponding schedules (using the qualitative
   notion). *) 
Definition full_arrival_and_start_exec_lt_equiv (asq1 asq2: arrival_seq)
           (sch1 sch2: schedule PState)
           (t1 t2: time) : Prop :=
  same_arrivals asq1 asq2 t1 t2 /\ 
  forall jA jB,
    List.In jA (arrivals_between' asq1 t1 t2) ->
    List.In jB (arrivals_between' asq1 t1 t2) ->
    arrival_lt_equiv asq1 asq2 jA jB /\
    start_exec_lt_equiv sch1 sch2 jA jB.


(* Constrained notion of drift model relation (using the relation
   above). The definition should reflect on the drift bounds, thus
   abstractly constraining drifts. *)
Definition wb_embedded_drift_model :
      arrival_seq -> schedule PState -> time -> time -> Prop :=
  fun asq sch t1 t2 => exists asq0 sch0, transl_arr_seq asq0 asq
             /\ base_model asq0 sch0                
             /\ base_model asq sch
             /\ full_arrival_and_start_exec_lt_equiv asq0 asq sch0 sch t1 t2.
                                        
(**************************************************************************)

(* analogous to the definitions for exec_start *)
Definition complete_exec_between (sch: schedule PState) (t1 t2: time)
           (j: job) :=
  complete_exec sch j <= t1 /\ complete_exec sch j < t2.

Definition related_complete_exec (sch1 sch2: schedule PState)
           (t1 t2: time) : Prop :=
  forall j, complete_exec_between sch1 t1 t2 j <->
            complete_exec_between sch2 (t1 * Scale) (t2 * Scale) j.

Definition eq_order_complete_exec (sch1 sch2: schedule PState)
           (t1 t2: time) : Prop :=
  forall t, t1 <= t -> t <= t2 ->
            related_complete_exec sch1 sch2 t1 t.

(* Local constraints based on predicates. *)
Definition local_constraint1 (P: job -> Prop) (asq: arrival_seq)
           (t1 t2: time) : Prop :=
  forall j, List.In j (arrivals_between' asq t1 t2) -> P j. 

(* Local constraints based on binary relations. *)
Definition local_constraint2 (P: job -> job -> Prop) (asq: arrival_seq)
           (t1 t2: time) : Prop :=
  forall j1 j2, List.In j1 (arrivals_between' asq t1 t2) ->
                List.In j2 (arrivals_between' asq t1 t2) ->
                P j1 j2. 

End EMBED.

(**********************************************************************)
(**********************************************************************)

Section SEGMENTS.

(* RELATIONS ON INTERVALS *)

(* The general idea in this section, is to support qualitative
   reasoning, abstracting from precise arrival and execution times,
   considering only the temporal order relations between jobs (or
   between non-preeemptible job segments). *)

(* Non-preemtible intervals (meant as abstraction on concrete jobs)) *)

(* Intervals *)
Record interval := {
  intv_start : instant;
  intv_duration : duration;
  intv_end : instant := intv_start + intv_duration;
  }.

(* Interval rescaling *)
Definition transl_interval (i: interval) (c: clock) :=
  {| intv_start := time_drift (intv_start i) c ;
     intv_duration := time_drift (intv_start i) c
  |}.                               

(* Non-preemtible interval (segment) carrying a priority and related
   to a clock by the task *)
Record segment := {
  np_task_id : TaskId ;  
  np_priority : nat ;
  np_intv : interval ;
}.   

(* Segment rescaling *)
Definition transl_segment (i: segment) :=
  {| np_task_id := np_task_id i ;
     np_priority := np_priority i ;
     np_intv := 
       transl_interval (np_intv i) (TaskClock (np_task_id i)) 
  |}.                               

(* Rescaling preserves end less-than-or-equal-to *)
Definition end_leq_preserve (i1 i2: segment) : Prop :=
  intv_end (np_intv i1) <= intv_end (np_intv i2) ->
  intv_end (np_intv (transl_segment i1)) <=
     intv_end (np_intv (transl_segment i2)).

(* Rescaling preserves start less-than *)
Definition lt_preserve (i1 i2: segment) : Prop :=
  intv_start (np_intv i1) < intv_start (np_intv i2) ->
  intv_start (np_intv (transl_segment i1)) <
     intv_start (np_intv (transl_segment i2)).

(* Rescaling preserves start less-than-or-equal-to *)
Definition leq_preserve (i1 i2: segment) : Prop :=
  intv_start (np_intv i1) <= intv_start (np_intv i2) ->
  intv_start (np_intv (transl_segment i1)) <=
     intv_start (np_intv (transl_segment i2)).

(* Rescaling preserves start equal-to *)
Definition eq_preserve (i1 i2: segment) : Prop :=
  intv_start (np_intv i1) = intv_start (np_intv i2) ->
  intv_start (np_intv (transl_segment i1)) =
     intv_start (np_intv (transl_segment i2)).

(* Priority comparison on segments *) 
Definition prior_rel (i1 i2: segment) : comparison :=
  np_priority i1 ?= np_priority i2.

(* Rescaling preserves priority. 
  This relation could be used to constrain drifts wrt arrivals. *)
Definition prior_preserve (i1 i2: segment) : Prop :=
  match (prior_rel i1 i2) with
  | Eq => lt_preserve i1 i2 /\ eq_preserve i1 i2 /\ lt_preserve i2 i1
  | Lt => lt_preserve i1 i2 /\ leq_preserve i2 i1  
  | Gt => leq_preserve i1 i2 /\ lt_preserve i2 i1
  end.                                          

(* Sequentiality: one segment after the other. *)
Definition seq_rel (i1 i2: segment) : Prop :=
  intv_end (np_intv i1) <= intv_start (np_intv i2).

(* Discreteness relation: should be generally satisfied by any
   single-core schedule. *)
Definition dc_rel  (i1 i2: segment) : Prop :=
  seq_rel i1 i2 \/ seq_rel i2 i1.

(* TO BE DEFINED: abstract machine that carries out the scheduling of
   a set of segments.
   
   PROVABLE (?): when the drifts satisfy prior_preserve wrt to the
   arrival sequence, the drift model schedule preserves relations such
   as seq_rel, leq_preserve and end_leq_preserve wrt to the
   corresponding base model schedule.  *)
Definition Scheduler : set segment -> list (list segment).
Admitted.

(*****************************************************************)

(* Allen's relations *)

(* equal, prefix, suffix, internal part, adjacent, disconnected, 
   overlapping *)
Variant ARel := EQ | PX1 | PX2 | SX1 | SX2 | IP1 | IP2
                  | AD1 | AD2 | DC1 | DC2 | OV1 | OV2.

(* Allen's relations on intervals *)
Definition AllenRel (i1 i2: interval) : ARel :=
  match (compare (intv_start i1) (intv_start i2)) with
  | Eq => match (compare (intv_end i1) (intv_end i2)) with
          | Eq => EQ
          | Lt => PX1
          | Gt => PX2
          end          
  | Lt => match (compare (intv_end i1) (intv_end i2)) with
          | Eq => SX2
          | Lt => match (compare (intv_end i1) (intv_start i2)) with
                  | Eq => AD1
                  | Lt => DC1
                  | Gt => OV1
                  end          
          | Gt => IP2
          end
  | Gt => match (compare (intv_end i1) (intv_end i2)) with
          | Eq => SX1
          | Lt => IP1                  
          | Gt => match (compare (intv_start i1) (intv_end i2)) with
                  | Eq => AD2
                  | Lt => OV2
                  | Gt => AD2
                  end          
          end
  end.

(* Rescaling preserves the whole Allen's topology (very strong,
   probably too much) *)
Definition StrongAllenPreserve (i1 i2: interval) (c: clock) : Prop :=
   AllenRel i1 i2 = AllenRel (transl_interval i1 c) (transl_interval i2 c). 

End SEGMENTS.

Section WINDOWS.

Require Import List.

Record absBusyWindow := { abw_jobs: list job;
                            abw_idle: duration;
                          }.

Variable ideal_cost : job -> time.

Definition abw_rescale (w: absBusyWindow) : duration :=
  fold_right (fun j t => JobDrift j + t) 0 (abw_jobs w).

Definition abw_preservation (w: absBusyWindow) : Prop :=
  abw_rescale w < abw_idle w.

End WINDOWS.


Require Import prosa.classic.util.all.
Require Import prosa.classic.model.arrival.basic.task prosa.classic.model.arrival.basic.job prosa.classic.model.priority
               prosa.classic.model.arrival.basic.task_arrival prosa.classic.model.arrival.basic.arrival_bounds.
Require Import prosa.classic.model.schedule.uni.schedule prosa.classic.model.schedule.uni.workload.
From mathcomp Require Import ssreflect ssrbool eqtype ssrnat seq fintype bigop div.

Section DRIFT_BOUNDS.

Definition DT : Type := task -> nat.
  
Definition FP_policy := task -> task -> bool.
Definition tsk_cost : task -> time := fun tsk => task_cost (task_info tsk).
Definition tsk_period :
  task -> time := fun tsk => task_period (task_info tsk).
Definition tsk_deadline :
  task -> time := fun tsk => task_deadline (task_info tsk).
Definition tsk_drift : task -> nat := taskDrift.

(* original definition from classic/analysis/uni/basic/workload_bound_fp.v *)
Definition task_workload_bound_FP (tsk: task) (intv: time) : time 
  := (div_ceil intv (tsk_period tsk)) * tsk_cost tsk. 

(****** single task workload ***************************************)

(* general definition *)
Definition task_WL (tsk: task) (dr: nat) (intv: time) : time 
  := (div_ceil intv (tsk_period tsk * dr)) * tsk_cost tsk * dr. 

(* rescaled ideal case *)
Definition task_WLI (tsk: task) (intv: time) : time 
  := task_WL tsk Ideal intv.

(* drifted case *)
Definition task_WLD {df: DT} (tsk: task) (intv: time) : time 
  := task_WL tsk (df tsk) intv.

(****** cumulative task workload ***************************************)

Variable heq_prior : FP_policy.

(* general definition *)
Definition cumul_WL (ts: seq task) (tsk: task)
                           (dr: nat) (intv: time)  : time :=
  \sum_(tsk' <- ts | heq_prior tsk' tsk) (task_WL tsk' dr intv).

(* rescaled ideal case *)
Definition cumul_WLI (ts: seq task) (tsk: task)
                             (intv: time) : time :=
  cumul_WL ts tsk Ideal intv.

(* drifted case *)
Definition cumul_WLD {df: DT} (ts: seq task) (tsk: task)
                            (intv: time) : time :=
  cumul_WL ts tsk (df tsk) intv.

(****** worst case response time ***************************************)

(* only used as fuel, no need for rescaling *)
Definition max_steps (tsk: task) :=
      tsk_deadline tsk - tsk_cost tsk + 1.

(* general definition *)
Definition wcrt (ts: seq task) (tsk: task) (dr: nat) : option time :=
      iter_fixpoint (cumul_WL ts tsk dr)
                    (max_steps tsk) (tsk_cost tsk * dr).

(* rescaled ideal case *)
Definition wcrtI (ts: seq task) (tsk: task) : option time :=
  wcrt ts tsk Ideal.  

(* drifted case *)
Definition wcrtD {df: DT} (ts: seq task) (tsk: task) : option time :=
  wcrt ts tsk (df tsk).  
  
(******* drift diffs ***************************************************)

(* single task workload drift diff *)
Definition task_driftDiff {df: DT} (tsk: task) (intvI intvD: time) : nat :=
 task_WLI tsk intvI - @task_WLD df tsk intvD.

(* cumulative workload drift diff *)
Definition cumul_driftDiff {df: DT} (ts: seq task) (tsk: task)
           (intvI intvD: time) :
  nat := cumul_WLI ts tsk intvI - @cumul_WLD df ts tsk intvD.

(* response time drift diff *)
Definition wcrt_driftDiff {df: DT} (ts: seq task) (tsk: task) : option nat :=
  let mintvI := wcrtI ts tsk in
  let mintvD := @wcrtD df ts tsk in
  match mintvI with
  | Some intvI => match mintvD with
                  | Some intvD =>   
                      Some (intvI - intvD)
                  | None => None
                  end
  | None => None
  end.             

(******* drift bounds ***************************************************)

(* cumulative workload drift bound *)
Definition cumul_driftBound {df: DT} (ts: seq task) (tsk: task)
           (intvI intvD: time) : nat :=
  \sum_(tsk' <- ts | heq_prior tsk' tsk) (@task_driftDiff df tsk' intvI intvD).

(* response time drift bound *)
Definition wcrt_driftBound {df: DT} (ts: seq task) (tsk: task) : option nat :=
  let mintvI := wcrtI ts tsk in
  let mintvD := @wcrtD df ts tsk in
  match mintvI with
  | Some intvI => match mintvD with
                  | Some intvD =>   
                      Some (@cumul_driftBound df ts tsk intvI intvD)
                  | None => None
                  end
  | None => None
  end.            

(************************************************************************)

Lemma cumul_bound {df: DT} (ts: seq task) (tsk: task) (intvI intvD: time) :
  @cumul_driftDiff df ts tsk intvI intvD =
  @cumul_driftBound df ts tsk intvI intvD.
  unfold cumul_driftDiff.
  unfold cumul_WLI.
  unfold cumul_WLD.
  unfold cumul_WL.
  unfold cumul_driftBound.
  unfold task_driftDiff.
Admitted.  

(**************************************************************************)

(* general definition *)
Definition task_NWL (tsk: task) (dr: nat) (intv: time) : time * nat 
  := let n := (div_ceil intv (tsk_period tsk * dr)) in
     (tsk_cost tsk * dr, n). 

(* rescaled ideal case *)
Definition task_NWLI (tsk: task) (intv: time) : time * nat 
  := task_NWL tsk Scale intv.

(* drifted case *)
Definition task_NWLD (df: DT) (tsk: task) (intv: time) : time * nat 
  := task_NWL tsk (df tsk) intv.


(******* extended drift diffs ********************************************)

(*
Variable R: task -> time -> nat -> nat -> bool.

Variable tsk_bound : nat -> nat -> nat.

Variable tsk_drift : nat -> nat.
*)

Variable dummy_eq : forall T: Type, T -> T -> bool.

Record TInf : Type := tinf {
                            tinf_tsk : task;
                            tinf_cnt1 : nat;
                            tinf_cnt2 : nat;
                            tinf_wl1 : nat;
                            tinf_wl2 : nat;
                            }.

Definition TInf_ret (df: DT) (tsk: task) (intvI intvD: time) : TInf :=
  let ppI := task_NWLI tsk intvI in
  let ppD := task_NWLD df tsk intvD in
  tinf tsk (snd ppI) (snd ppD) (fst ppI) (fst ppD).

(* general definition *)
Definition cml_WL (df: DT) (ts: seq task) (tsk: task)
                   (intvI intvD: time) : list TInf :=
  map (fun tsk' => TInf_ret df tsk' intvI intvD)
      [seq tsk' <- ts | heq_prior tsk' tsk].

Definition ext_WLI (ww: list TInf) : nat := \sum_(x <- ww) (tinf_wl1 x).

Definition ext_WLD (ww: list TInf) : nat := \sum_(x <- ww) (tinf_wl2 x).

Definition ext_diff_list (ww: list TInf) : list (nat * task) :=
  map (fun x => (tinf_wl1 x - tinf_wl2 x, tinf_tsk x)) ww.

Definition ext_diff (ww: list TInf) : nat := 
   \sum_(x <- ext_diff_list ww) (fst x). 

Definition ext_cnt_list (ww: list TInf) : list bool :=
  map (fun x => dummy_eq nat (tinf_wl1 x) (tinf_wl2 x)) ww.

Definition ext_cnt (ww: list TInf) : nat := 
   \prod_(x <- ext_cnt_list ww) x. 

Definition cml_WL2 (df: DT) (ts: seq task) (tsk: task)
           (ww: list TInf) : list TInf :=
  let intvI := ext_WLI ww in
  let intvD := ext_WLD ww in
  cml_WL df ts tsk intvI intvD.

Fixpoint iter_fixpointC {T: Type} 
         (cmp: T -> T -> bool)
         (f: T -> T) 
         (n: nat) (x: T) : option T :=
  match n with
  | S n' => let x' := f x in
        if cmp x x' then Some x
        else iter_fixpointC cmp f n' x'  
  | 0 => None
  end.    

Import ListNotations.

Definition TInf_ret1 (tsk: task) : list TInf :=
  let c := tsk_cost tsk in
  let d := tsk_drift tsk in
  [tinf tsk 1 1 (c * Scale) (c * d)].  

Definition TInf_cmp (w1 w2: list TInf) : bool :=
  dummy_eq nat (ext_WLI w1) (ext_WLI w2) &&
  dummy_eq nat (ext_WLD w1) (ext_WLD w2). 
                         
Definition wcrt_EC (df: DT) (ts: seq task) (tsk: task) (mm: nat) :
  option (list TInf) :=
    iter_fixpointC TInf_cmp (cml_WL2 df ts tsk) mm (TInf_ret1 tsk).

Fixpoint iter_fixpointL {T: Type}
         (cmp: list T -> list T -> bool)
         (f: list T -> list T) 
         (n: nat) (x: list T) : list T :=
  match n with
  | S n' => let x' := f x in
        if cmp x x' then x
        else iter_fixpointL cmp f n' x'  
  | 0 => nil
  end.    

Definition wcrt_EL (df: DT) (ts: seq task) (tsk: task) :
  list TInf :=
    iter_fixpointL TInf_cmp (cml_WL2 df ts tsk) (max_steps tsk) (TInf_ret1 tsk).

Definition wcrt_ELI (df: DT) (ts: seq task) (tsk: task) :=
  ext_WLI (wcrt_EL df ts tsk).
  
Definition wcrt_ELD (df: DT) (ts: seq task) (tsk: task) :=
  ext_WLD (wcrt_EL df ts tsk).

Definition wcrt_diff_list (df: DT) (ts: seq task) (tsk: task) :=
  ext_diff_list (wcrt_EL df ts tsk).

Definition wcrt_diff (df: DT) (ts: seq task) (tsk: task) :=
  ext_diff (wcrt_EL df ts tsk).

Definition wcrt_cnt (df: DT) (ts: seq task) (tsk: task) :=
  ext_cnt (wcrt_EL df ts tsk).

Require Import ZArith.

Variable subtr' : nat -> nat -> Z.
Variable abs' : Z -> nat.
Definition abs_subtr (n1 n2: nat) := abs' (subtr' n1 n2). 

Definition abs_LT (n1 n2: nat) : comparison  :=
  let x1 := abs_subtr Ideal n1 in
  let x2 := abs_subtr Ideal n2 in
  Nat.compare x1 x2.

Variable in_task_list : task -> seq task -> Prop.

Definition drift_less_eq (ts: seq task) (dr1 dr2: DT) : Prop :=
  forall tsk: task, in_task_list tsk ts ->
          abs_LT (dr1 tsk) (dr2 tsk) = Lt \/ abs_LT (dr1 tsk) (dr2 tsk) = Eq.

Definition drift_eq (ts: seq task) (dr1 dr2: DT) : Prop :=
  forall tsk: task, in_task_list tsk ts ->
          abs_LT (dr1 tsk) (dr2 tsk) = Eq.

Definition wcrt_diff_cond (df: DT) (ts: seq task) (tsk: task) (dlt: nat) :=
    forall t: task, wcrt_cnt df ts tsk = 1 /\ 
                    wcrt_diff df ts tsk <= dlt /\
                    forall df' : DT,
                      drift_less_eq ts df df' /\
                      wcrt_cnt df' ts tsk = 1 ->
                      drift_eq ts df df' \/ wcrt_diff df' ts tsk > dlt.


(******************************************************************)
(******************************************************************)
(******************************************************************)
(******************************************************************)

Definition wcrt_diff_cond (ts: seq task) (tsk: task) (dlt: nat) :=
  { drft_bnd : task -> nat |
    forall t: task, wcrt_cnt ts tsk = 1 /\ 
                    taskDrift t <= drft_bnd tsk /\
                    wcrt_diff ts tsk = dlt }.

(* cumulative workload drift bound *)
Definition cumul_EdriftBound1 (ts: seq task) (tsk: task) (ww: TInf) :
  list TInf :=
  let intvI := tinf_wl1 ww in
  let intvD := tinf_wl2 ww in
  let intvI' := cumul_WLI ts tsk intvI in
  let intvD' := cumul_WLD ts tsk intvD in
  let w1 := fun tsk' => task_EdriftDiff tsk' intvI intvD in
  let rs := \sum_(tsk' <- ts | heq_prior tsk' tsk) (tinf_res (w1 tsk')) in
  let ch := \prod_(tsk' <- ts | heq_prior tsk' tsk) (tinf_R (w1 tsk')) in  
  cinf1 intvI' intvD' rs ch.



(* single task workload drift diff *)
Definition task_EdriftDiff (tsk: task) (intvI intvD: time) : TskInf :=
  let w1 :=  task_WLI tsk intvI in
  let w2 := task_WLD tsk intvD in
  tinf tsk intvI w1 w2.




Record TskInf : Type := tinf {
                            tinf_tsk : task;
                            tinf_time : time;
                            tinf_wl1 : nat;
                            tinf_wl2 : nat;
                            tinf_R := R tinf_tsk tinf_time tinf_wl1 tinf_wl2;
                            tinf_res := tsk_bound tinf_wl1 tinf_wl2;
                                }.

(* single task workload drift diff *)
Definition task_EdriftDiff (tsk: task) (intvI intvD: time) : TskInf :=
  let w1 :=  task_WLI tsk intvI in
  let w2 := task_WLD tsk intvD in
  tinf tsk intvI w1 w2.

Variable RC: time -> nat -> nat -> bool.

Record CmlInf : Type := cinf {
                            cinf_time : time;
                            cinf_res : nat;
                            cinf_chk : nat; (* meant as bool *)
                            cinf_RC := RC cinf_time cinf_res cinf_chk;
                                }.

(* cumulative workload drift bound *)
Definition cumul_EdriftBound (ts: seq task) (tsk: task) (intvI intvD: time) :
  CmlInf :=
  let w1 := fun tsk' => task_EdriftDiff tsk' intvI intvD in
  let rs := \sum_(tsk' <- ts | heq_prior tsk' tsk) (tinf_res (w1 tsk')) in
  let ch := \prod_(tsk' <- ts | heq_prior tsk' tsk) (tinf_R (w1 tsk')) in  
  cinf intvI rs ch.

(* response time drift diff *)
Definition wcrt_EdriftBound (ts: seq task) (tsk: task) : option CmlInf :=
  let mintvI := wcrtI ts tsk in
  let mintvD := wcrtD ts tsk in
  match mintvI with
  | Some intvI => match mintvD with
                  | Some intvD =>   
                      Some (cumul_EdriftBound ts tsk intvI intvD)
                  | None => None
                  end
  | None => None
  end.            

Record CmlInf1 : Type := cinf1 {
                            cinf1_time1 : time;
                            cinf1_time2 : time;
                            cinf1_res : nat;
                            cinf1_chk : nat; (* meant as bool *)
                            cinf1_RC := RC cinf1_time1 cinf1_res cinf1_chk;
                                }.

(* cumulative workload drift bound *)
Definition cumul_EdriftBound1 (ts: seq task) (tsk: task) (ww: TskInf) :
  CmlInf1 :=
  let intvI := tinf_wl1 ww in
  let intvD := tinf_wl2 ww in
  let intvI' := cumul_WLI ts tsk intvI in
  let intvD' := cumul_WLD ts tsk intvD in
  let w1 := fun tsk' => task_EdriftDiff tsk' intvI intvD in
  let rs := \sum_(tsk' <- ts | heq_prior tsk' tsk) (tinf_res (w1 tsk')) in
  let ch := \prod_(tsk' <- ts | heq_prior tsk' tsk) (tinf_R (w1 tsk')) in  
  cinf1 intvI' intvD' rs ch.

Definition wcrt_EdriftBound1 (ts: seq task) (tsk: task) : option CmlInf1 :=
  let mintvI := wcrtI ts tsk in
  let mintvD := wcrtD ts tsk in
  match mintvI with
  | Some intvI => match mintvD with
                  | Some intvD =>   
                      Some (cumul_EdriftBound ts tsk intvI intvD)
                  | None => None
                  end
  | None => None
  end.            



(* cumulative workload drift bound *)
Definition cumul_EdriftBound1 (ts: seq task) (tsk: task) (ww: CmlInf1) :
  CmlInf1 :=
  let intvI := cinf1_time1 ww in
  let intvD := cinf1_time2 ww in
  let intvI' := cumul_WLI ts tsk intvI in
  let intvD' := cumul_WLD ts tsk intvD in
  let w1 := fun tsk' => task_EdriftDiff tsk' intvI intvD in
  let rs := \sum_(tsk' <- ts | heq_prior tsk' tsk) (tinf_res (w1 tsk')) in
  let ch := \prod_(tsk' <- ts | heq_prior tsk' tsk) (tinf_R (w1 tsk')) in  
  cinf1 intvI' intvD' rs ch.

Variable dummy_eq : forall T: Type, T -> T -> bool.

Fixpoint iter_fixpoint' {T: Type} (f: T -> T) 
         (n: nat) (x: T) : option T :=
  match n with
  | S n' => let x' := f x in
        if dummy_eq T x x' then Some x
        else iter_fixpoint' f n' x'  
  | 0 => None
  end.    

Definition tsk_return : task -> CmlInf1. 
Admitted.

Fixpoint wcrt_EdriftBound1 (ts: seq task) (tsk: task) (mm: nat) :
  option CmlInf1 :=
    iter_fixpoint' (cumul_EdriftBound1 ts tsk) mm (tsk_return tsk).
  

(******************************************************************)
(******************************************************************)


(* cumulative workload drift bound *)
Definition cumul_EdriftBound (ts: seq task) (tsk: task) (intvI intvD: time) :
  nat :=
  \sum_(tsk' <- ts | heq_prior tsk' tsk)
                     (tinf_res (task_EdriftDiff tsk' intvI intvD)).


(* single task workload drift diff *)
Definition task_EdriftDiff (tsk: task) (intvI intvD: time) : Prop :=
  let w :=  task_WLI tsk intvI - task_WLD tsk intvD in
  R w (tsk_bound tsk intvI intvD).

(* cumulative workload drift bound *)
Definition cumul_EdriftBound (ts: seq task) (tsk: task) (intvI intvD: time) :
  nat :=
  \sum_(tsk' <- ts | heq_prior tsk' tsk) (task_driftDiff tsk' intvI intvD).


Fixpoint total_workload_bound_fp_DR2
        (intv1 intv2: time) (ts: seq task) : ATyp1 := fun max =>
     match ts with
     | nil => ari1 max 0 0
     | x :: xs => 
       let w1 := task_EdriftDiff x intv1 intv2 in
       let w2 := total_workload_bound_fp_DR2 tsk_drift1 tsk_drift2
                                             tsk_cost tsk_period heq_prior
                                             intv1 intv2 xs in
       APlus1 w1 w2 max
     end.       



(* cumulative workload drift diff *)
Definition cumul_EdriftDiff (ts: seq task) (tsk: task) (intvI intvD: time) :
  nat := cumul_WLI ts tsk intvI - cumul_WLD ts tsk intvD.

(* response time drift diff *)
Definition wcrt_driftDiff (ts: seq task) (tsk: task) : option nat :=
  let mintvI := wcrtI ts tsk in
  let mintvD := wcrtD ts tsk in
  match mintvI with
  | Some intvI => match mintvD with
                  | Some intvD =>   
                      Some (intvI - intvD)
                  | None => None
                  end
  | None => None
  end.             



(* Variable dummy_eq : forall  -> arinfo1 -> bool. *)



Record dinfo := mkdinfo { d_fst : time;
                           d_snd : time;
                           d_dist : time := d_fst - d_snd }.                  

Definition cumul_dinfo (ts: seq task) (tsk: task) 
                         (dw: dinfo) : dinfo :=
  mkdinfo (cumul_WLI ts tsk (d_fst dw))
          (cumul_WLD ts tsk (d_snd dw)). 

Variable dummy_eq : forall T: Type, T -> T -> bool.

Fixpoint iter_fixpoint' {T: Type} (f: T -> T) 
         (n: nat) (x: T) : option T :=
  match n with
  | S n' => let x' := f x in
        if dummy_eq T x x' then Some x
        else iter_fixpoint' f n' x'  
  | 0 => None
  end.    

Definition wcrt2D (ts: seq task) (tsk: task) :
  option dinfo :=
  iter_fixpoint' (cumul_dinfo ts tsk)
                (max_steps tsk)
                (mkdinfo (tsk_cost tsk * Scale)
                         (tsk_cost tsk * (tsk_drift tsk))). 


Fixpoint iter_fixpoint2D (T: eqType) (R: (T * T) -> bool)
         (f: {xx | R xx} -> {xx | R xx}) (n: nat) (w: {xx | R xx}) :
  option {xx | R xx}
      := match n with
         | 0 => None
         | S n' => let w' := f w in
                   if w == w' then Some w else iter_fixpoint2D T R f n' w'
         end.            

Definition cumul_fun (ts: seq task) (tsk: task) (dlt: nat)
           (w: {xx | (fst xx) - (snd xx) <= dlt}) :
  {xx | cumul_driftDiff ts tsk (fst xx) (snd xx) <= dlt} :=
  let xx := proj1_sig w in .

Definition wcrt2D (ts: seq task) (tsk: task) (dr: nat) :
  option { (xx: time * time) | cumul_driftBound ts tsk (fst xx) (snd xx)} :=
  iter_fixpoint time (cumul_driftBound ts tsk)
                (cumul_WL ts tsk dr)
                (max_steps tsk)
                (tsk_cost tsk * Scale, tsk_cost tsk * dr, ). 

 



(*
Require Import mathcomp.ssreflect.eqtype.
Check Equality.class.
Print eq_op.
Print Equality.type.
Print eqE.
Print Equality.clone.
Print phant_id.
Print phantom.
 *)

(*
Fixpoint iter_fixpoint2D (T: eqType) (R: (T * T) -> T)
         (f: sigT (fun xx => R xx) -> {xx | R xx}) (n: nat) (w: {xx | R xx}).
  option {xx | R xx}
      := match n with
         | 0 => None
         | S n' => let w' := f w in
                   if w == w' then Some w else iter_fixpoint2D T R f n' w'
         end.            

Fixpoint iter_fixpoint2D (T: eqType) (R: (T * T) -> bool)
         (f: {xx | R xx} -> {xx | R xx}) (n: nat) (w: {xx | R xx}) :
  option {xx | R xx}
      := match n with
         | 0 => None
         | S n' => let w' := f w in
                   if w == w' then Some w else iter_fixpoint2D T R f n' w'
         end.            



Fixpoint iter_fixpoint2D (T: eqType) (R: (T * T) -> bool)
         (f: {xx | R xx} -> {xx | R xx}) (n: nat) (w: {xx | R xx}) :
  option {xx | R xx}
      := match n with
         | 0 => None
         | S n' => let w' := f w in
                   if w == w' then Some w else iter_fixpoint2D T R f n' w'
         end.            

Definition task_rta2D (ts: seq task) (tsk: task) (dr: nat) :
  option { (xx: time * time) | cumul_driftBound ts tsk (fst xx) (snd xx)} :=
  iter_fixpoint time (cumul_driftBound ts tsk)
                (cumul_workload ts tsk dr)
                (max_steps tsk)
                (tsk_cost tsk * Scale, tsk_cost tsk * dr, ). 

      
    if max_steps is step.+1 then
      let x' := f x in
        if x == x' then
          Some x
        else iter_fixpoint step x'
    else None.
*)




Lemma wcrt_bound (ts: seq task) (tsk: task) :
  RT_driftDiff ts tsk = RT_driftBound ts tsk.
  unfold RT_driftBound.
  unfold RT_driftDiff.

  unfold task_rtaI.
  unfold task_rtaD.
  unfold task_rta.
  generalize (max_steps tsk).
  intro n.
  generalize (tsk_drift tsk).
  intro dr.
  generalize (tsk_cost tsk).
  intro cs.
  
  
  induction n; auto.

  simpl.

  remember (iter_fixpoint (cumul_WL ts tsk Scale) n
                          (tsk_cost tsk * Scale)) as k1.
  remember (iter_fixpoint (cumul_WL ts tsk dr) n
                          (tsk_cost tsk * dr)) as k2.

  destruct k1.
  destruct k2.
  simpl.
  
  
  
  
  
  remember (task_rtaI ts tsk) as k1.
  destruct k1; auto.

  remember (task_rtaD ts tsk) as k2.
  destruct k2; auto.

  rewrite <- cumul_bound.
  unfold cumul_WLI.
  unfold cumul_WLD.
  
  unfold task_rtaI in *.
  unfold task_rtaD in *.
  unfold task_rta in *.
  destruct (max_steps tsk).
  simpl in *.
  inversion Heqk1.

  simpl in *.
  
  rewrite <- cumul_bound.
  unfold cumul_WLI.
  unfold cumul_WLD.

  f_equal.
  
  (**)
  
  unfold task_rtaI.
  unfold task_rtaD.
  unfold task_rta.
  generalize (max_steps tsk).
  intro n.
  induction n.
  simpl; auto.

  (**)
  
  simpl.
  simpl in IHn.
  
  remember (tsk_cost tsk * Scale ==
            cumul_WL ts tsk Scale (tsk_cost tsk * Scale)) as k1.
  destruct k1.
  remember (tsk_cost tsk * tsk_drift tsk ==
            cumul_WL ts tsk (tsk_drift tsk)
                           (tsk_cost tsk * tsk_drift tsk)) as k2.
  destruct k2.

  f_equal.

  Focus 2.
  
  remember (iter_fixpoint (cumul_WL ts tsk (tsk_drift tsk)) n
                          (cumul_WL ts tsk (tsk_drift tsk) (tsk_cost tsk * tsk_drift tsk))) as k3.
  destruct k3.
  f_equal.
  
  rewrite <- cumul_bound.
  unfold cumul_WLI.
  unfold cumul_WLD.
  unfold cumul_WL.

 
  (**)
           
  remember (iter_fixpoint (cumul_WL ts tsk Scale)
                          (succn n) (tsk_cost tsk * Scale)) as k1.
  destruct k1; auto.
  
  remember (iter_fixpoint (cumul_WL ts tsk (tsk_drift tsk)) 
                          (succn n) (tsk_cost tsk * tsk_drift tsk)) as k2.
  destruct k2; auto.
  f_equal.  
  rewrite <- cumul_bound.
  unfold cumul_WLI.
  unfold cumul_WLD.
  unfold cumul_WL.

  

  assert ( iter_fixpoint (cumul_WL ts tsk Scale) 0 (tsk_cost tsk * Scale) = None ).
  simpl.

  Check iter_fixpoint.
  
  compute.
  simpl.
  
  
  unfold cumul_WLI.
  unfold cumul_WLD.
  unfold cumul_WL.
  
  admit.
  simpl.
Admitted.
  
End DRIFT_BOUNDS.        


(*
Definition RT_driftBound (ts: seq task) (tsk: task) : option nat :=
  let mintvI := task_rtaI ts tsk in
  let mintvD := task_rtaD ts tsk in
  match mintvI with
  | Some intvI => match mintvD with
                  | Some intvD =>   
                      Some (cumul_driftBound ts tsk intvI intvD
                             + (tsk_cost tsk * (Scale - tsk_drift tsk)))
                  | None => None
                  end
  | None => None
  end.            
*)
