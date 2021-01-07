Require Import Nat.
Require Import ListSet. 
Require Import PeanoNat.
Require Import List.

From mathcomp Require Import ssrnat ssrbool fintype.
Require Export prosa.behavior.all.
Require Import prosa.model.task.concept. 

(* time as in Prosa.classic, either instant or duration *)
Definition time := nat.
Definition duration := nat.

Definition Dtime := nat.
Definition Dduration := nat.

(* actually requires to be Z *)
Definition Diff := nat.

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
bus). We can call base model the plain one we start from. Any drift
model where either there is a single clock or all the clocks have the
same drift is trivially equivalent to the base model (we can call
ideal model any of these).

In order to apply Prosa definitions and analysis to a drift model, we
need to translate it to a plain one somehow, i.e. we need to eliminate
clocks. Conceptually, we can do this by shifting from clock drifts to
a drift-sensitive rescaling of all the time values in the model
(periods, arrivals, costs, deadlines, etc.).

With pen and paper, we can define drifts as real numbers, translate
the drift model to one based on real time (multiplying each time value
by the associated drift), and then re-discretize the real model, to
obtain a plain model that we can call the embedded one.

  BaseModel <~~ DriftModel ===> RealModel ===> EmbeddedModel

In Coq, to save us from going through real numbers, we can use a
discrete definition of drift based on an implicit notion of rescaling.

  BaseModel <~~ DriftModel ===> EmbeddedModel
  
An embedded model can then be defined as a plain model on the rescaled
arrival sequences, using the base model relation. Rescaling arrival
sequences may alter the order of job arrival locally, and it will
alter it order globally, in the long run (by comulation of
drifts). Still, arrival rescaling can be determined in a compositional
way. There is no comparably easy way to rescale the schedules, without
actually recomputing the scheduling. In general, the schedules of the
embedded model may differ in non-compositional ways from those in the
base model, both because the drifts might lead to schedule jobs in a
different sequential order and because of idle times.

Nonetheless, we can constrain the definition of embedded models so
that high-level properties hold, such as preservation of the
worst-case response time. This definition can also work as an abstract
constraint on the drifts.  *)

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

(* temporary fix *)
Definition m_tsk : set TaskId -> seq task.
Admitted.
Definition model_tasks := m_tsk ModelTasks.

(* sanity condition on jobs wrt tasks *)
Hypothesis JobTaskHyp : forall j: job,
        in_set (JobTask j) ModelTasks.

(* simplified type for arrival sequences 
   (ignoring compatibility with ssrflect for now) *)
Definition arrival_seq := instant -> seq job.

(* the type of bus states. *)
Variable PState : Type.

(* the base model relation *)
Variable base_model : arrival_seq -> schedule PState -> Prop.


(**********************************************************************)

(* Drift model *)

(* The type of clock identifiers. Each clock is implicitly associated
   to a transaction (a set of tasks executed on a processor). *)
Definition clock := nat.

(* MAIN CHANGE: A drift FUNCTION is associated to each clock. *)
Variable Drift : clock -> time -> nat.

(* The scaling factor (to define a constant function) by which
   discrete time granularity is encreased, large enough to allow for
   all the drifts in the model to be represented.  *)
Variable Scale : nat.

(* The factor (to define a constant function) by which we rescale the
   ideal (or basic) model.  Drifting can lead to either faster or
   slower clocks. Values between 1 and Ideal are for faster one,
   values between Ideal and Scale are for slower ones.  *)
Variable Ideal : nat.

Hypothesis IdealMainCondition: Ideal <= Scale.

(* Main general condition on drifts: drifts are bounded by Scale. *)
Hypothesis DriftMainCondition: forall c t, Drift c t <= Scale.

(* In the model, we assume we have a given set of clocks *)
Variable ModelClocks : set clock.

(* The main function to rescale time values: it defines recursively
   the rescaled drifted time, with respect to a clock *)
Fixpoint drifted_time (c: clock) (t: time) : Dtime :=
  match t with
  | 0 => 0
  | S n => Drift c (S n) + drifted_time c n end.

Definition drifted_delay (c: clock) (d: duration) (t: time) : Dtime :=
  drifted_time c (t + d).

Definition drifted_durtn (c: clock) (d: duration) (t: time) : Dduration :=
  drifted_time c (d + t) - drifted_time c t. 

Definition Drifted_time (c: clock) (t: time) : (Dtime * time) :=
  (drifted_time c t, t).

Definition Drifted_delay (c: clock) (d: duration) (t: time) :
  (Dtime * time) := (drifted_delay c d t, t + d).

Definition Drifted_durtn (c: clock) (d: duration) (t: time) :
  (Dduration * time) := (drifted_durtn c t d, t + d).

(* gives the rescaled ideal time  *)
Definition ideal_time (t: time) : Dtime := t * Ideal.

(* gives the finest rescaled time  *)
Definition finest_time (t: time) : Dtime := t * Scale.


(********************************************************************)

Require Import prosa.classic.util.all.
Require Import prosa.classic.model.arrival.basic.task prosa.classic.model.arrival.basic.job prosa.classic.model.priority
               prosa.classic.model.arrival.basic.task_arrival prosa.classic.model.arrival.basic.arrival_bounds.
Require Import prosa.classic.model.schedule.uni.schedule prosa.classic.model.schedule.uni.workload.
From mathcomp Require Import ssreflect ssrbool eqtype ssrnat seq fintype bigop div.

Require Import PeanoNat.

Section DRIFT_BOUNDS.

Definition DT : Type := task -> nat.
Definition FP_policy := task -> task -> bool.

Definition tsk_cost : task -> time := fun tsk => task_cost (task_info tsk).
Definition tsk_period :
  task -> time := fun tsk => task_period (task_info tsk).
Definition tsk_deadline :
  task -> time := fun tsk => task_deadline (task_info tsk).

(****** task activations ***************************************)

Definition task_period_TR (c: clock) (tsk: task) (t: time) : Dduration :=
  drifted_durtn c (tsk_period tsk) t. 

Fixpoint ddiv_ceil_rec (c: clock) (dvend dvsor: duration)
         (t: time) (acc fuel: nat) : nat :=
  match (dvsor, fuel) with
  | (0, _) => 1 (* as with div_ceil *)
  | (_, 0) => 0 (* never happens with ddiv_ceil *)              
  | (_, S fuel') => let fintv1 := drifted_durtn c dvend
         in let fintv2 := drifted_durtn c dvsor
            in match (fintv1 t - fintv2 t) with
               | 0 => acc 
               | rem => ddiv_ceil_rec c rem dvsor (t + dvsor) (acc + 1) fuel'
               end end.                     
                        
Definition ddiv_ceil (c: clock) (intv1 intv2: duration) (t: time) :
  nat := ddiv_ceil_rec c intv1 intv2 t 0 intv1.

(* number of activations - general definition *)
Definition activs (c: clock) (tsk: task) (intv: duration) (t: time) : nat :=
  ddiv_ceil c intv (tsk_period tsk) t.

Fixpoint task_workload_rec (c: clock) (intv prd cst: duration)
         (t: time) (acc : duration) (fuel: nat) : duration :=
  let fintv := drifted_durtn c cst  
  in match (prd, fuel) with
     | (0, _) => fintv t  (* matching the def of div_ceil *)
     | (_, 0) => 0 (* never happens with task_workload *)              
     | (_, S fuel') => let intv1 := drifted_durtn c intv t
            in let intv2 := drifted_durtn c prd t
            in match (intv1 - intv2) with
               | 0 => acc 
               | rem => let t' := t + prd  
                 in task_workload_rec c rem prd cst t' (acc + fintv t') fuel'
               end end.                     

Definition task_workload (c: clock) (intv prd cst: duration) (t: time) :
  nat := task_workload_rec c intv prd cst t 0 intv.




Fixpoint prediodic_slicing_rec (c: clock) (dvend dvsor: duration)
         (t: time) (acc : list time) (fuel: nat) : list time :=
  match (dvsor, fuel) with
  | (0, _) => nil (* as with div_ceil *)
  | (_, 0) => nil (* never happens with ddiv_ceil *)              
  | (_, S fuel') => let fintv1 := drifted_durtn c dvend
         in let fintv2 := drifted_durtn c dvsor
            in match (fintv1 t - fintv2 t) with
               | 0 => acc 
               | rem => ddiv_ceil_rec c rem dvsor (t + dvsor) (acc + 1) fuel'
               end end.                     


(*
Eval compute in (div_ceil 5 0).

              | 0 => if (Nat.eq_dec (fintv1 t) (fintv2 t))
                      then (acc + 1) else acc 
*)

(* number of activations - general definition *)
Definition activs (c: clock) (tsk: task) (intv: duration) (t: time) : nat :=
  ddiv_ceil c intv (tsk_period tsk) t.

Print div_ceil.
Print modn.
Print modn_rec.

Eval compute in (modn 4 5).

(********************)
(********************)


(* differential drift: the difference between the drift factor and the
   finest one *)
Definition abs_diff_drift (c: clock) (t: time) : Dduration :=
  Scale - Drift c t.



(* gives the rescaled drifted time, with respect to a clock, by
   multiplying base time by the corresponding drift factor *)
Definition drifted_time (c: clock) (t: time) : Dtime := t * (Drift c t).

(* gives the rescaled ideal time  *)
Definition ideal_time (t: time) : Dtime := t * Ideal.

(* gives the finest rescaled time  *)
Definition finest_time (t: time) : Dtime := t * Scale.

(* differential drift: the difference between the drift factor and the
   finest one *)
Definition abs_diff_drift (c: clock) (t: time) : Dduration :=
  Scale - Drift c t.


(* differential drift: the difference between the drift factor and the
   ideal one (with Z) *)
Definition diff_drift (c: clock) (t: time) : Diff := Drift c t - Ideal.

(* gives the difference between ideal and drifted time *)
Definition time_drift (c: clock) (t: time) : Diff :=
  t * diff_drift c t. 



Definition unit_drift_diff (c: clock) (t: time) : Dduration :=
  drifted_time 

(* computes the drifted d duration from t *)
Fixpoint intv_drift (c: clock) (d: duration) (t: time) :
  Dtime := let x := drifted_time c t
  in match d with
     | 0 => x
     | S n => x + intv_drift c n (t + 1) end.    

Definition time_drift (c: clock) (t: time) : (Dtime * time) :=
  (t, drift c t).



Fixpoint intv_drift (c: clock) (d: duration) (t: time) :
  (Dtime * time) := let x := drift c t
  in match d with
     | 0 => let x := drift c t in (x, t)
     | S n => let k := intv_drift c n (t + 1)
              in let y := fst k
              in let z := snd k                 
              in (y, z) end.    


Fixpoint intv_drift (c: clock) (d: duration) (t: time) :
  (Dtime * Dtime * time) := let x := drift c t
  in match d with
     | 0 => let x := drift c t in (x, x, t)
     | S n => let k := intv_drift c n (t + 1)
              in let y := snd (fst k)
              in let z := snd k                 
              in (x, y, z) end.    


(* the model maps tasks to clocks (this gives the transactions) *)
Variable TaskClock : TaskId -> clock.

(* sanity condition on tasks wrt clocks *)
Hypothesis TaskClockHyp : forall i: TaskId,
        in_set i ModelTasks -> in_set (TaskClock i) ModelClocks.

Definition TaskDrift (i: TaskId) : nat := Drift (TaskClock i).

Definition tsk_drift (tsk: task) : nat := TaskDrift (task_id tsk).

Definition JobClock (j: job) : clock := TaskClock (JobTask j).

Definition job_drift (j: job) : nat := Drift (JobClock j).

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

End EMBED.

(**********************************************************************)
(**********************************************************************)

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


(* original definition from classic/analysis/uni/basic/workload_bound_fp.v *)
Definition task_workload_bound_FP (tsk: task) (intv: time) : time 
  := (div_ceil intv (tsk_period tsk)) * tsk_cost tsk. 

(****** task activations ***************************************)

(* number of activations - general definition *)
Definition activs (tsk: task) (dr: nat) (intv: time) : time :=
  div_ceil intv (tsk_period tsk * dr).

Definition activsI (tsk: task) (intv: time) : time :=
  activs tsk Ideal intv.

Definition activsD (df: DT) (tsk: task) (intv: time) : time :=
  activs tsk (df tsk) intv.

(**** interesting conditions **************************************)

(*** strong preservation of the activations *)
Definition activs_pres (df: DT) (tsk: task) (intvI intvD: time) : Prop :=
  activsI tsk intvI = activsD df tsk intvD. 

(*** weak preservation of the activations *)
Definition wk_activs_pres (df: DT) (tsk: task) (intvI intvD: time) : Prop :=
  activsI tsk intvI >= activsD df tsk intvD. 

(****** single task workload ***************************************)

(* task workload - general definition, allowing mismatch between
activations and drift *)
Definition task_WL (tsk: task) (dr1 dr2: nat) (intv: time) : time 
  := (activs tsk dr1 intv) * (tsk_cost tsk) * dr2. 

(* rescaled ideal case. I *)
Definition task_WLI (tsk: task) (intv: time) : time 
  := task_WL tsk Ideal Ideal intv.

(* drifted case. D *)
Definition task_WLD (df: DT) (tsk: task) (intv: time) : time 
  := task_WL tsk (df tsk) (df tsk) intv.

(* intermediate case: ideal activations, drifted cost. M *)
Definition task_WLM (df: DT) (tsk: task) (intv: time) : time 
  := task_WL tsk Ideal (df tsk) (tsk_cost tsk).   

(***** single task WL difference **************************************)

Definition diff_T (c b a: time) : time :=
  c * (b - a).

(* general difference between task workloads. 
   D - I *)
Definition task_diff_DI (df: DT) (tsk: task) (intvI intvD: time) : time :=
  task_WLD df tsk intvD - task_WLI tsk intvI.

(* here the difference 'task_WLM - taskWLI' is already factored using diff_T.  
   M - I *)
Definition task_diff_MI (df: DT) (tsk: task) (intv: time) : time :=
  diff_T (activsI tsk intv * tsk_cost tsk) (df tsk) Ideal. 

(* factored form of 'task_WLM - taskWLD'. 
   M - D *)
Definition task_diff_MD (df: DT) (tsk: task) (intvI intvD: time) : time :=
  diff_T (df tsk * tsk_cost tsk) (activsI tsk intvI) (activsD df tsk intvD). 

(* Split the difference between D and I into the part that does not
   depend on the second interval (task_diff_MI) and the part that
   does. The latter is 0, if the number of activations in the two
   intervals are the same.  
   D - I = (M - I) - (M - D) *)
Lemma task_diff_lemma (df: DT) (tsk: task) (intvI intvD: time) :
  task_diff_DI df tsk intvI intvD =
      task_diff_MI df tsk intvI - task_diff_MD df tsk intvI intvD.
Admitted.  

(****** cumulative task workload ***************************************)

Variable heq_prior : FP_policy.

(* general definition - allowing mismatch *)
Definition cumul_WL' (ts: seq task) (tsk: task)
                           (dr1 dr2: nat) (intv: time)  : time :=
  \sum_(tsk' <- ts | heq_prior tsk' tsk) (task_WL tsk' dr1 dr2 intv).

Definition cumul_WL (ts: seq task) (tsk: task)
                           (dr: nat) (intv: time)  : time :=
  cumul_WL' ts tsk dr dr intv.
  
(* rescaled ideal case. Sum I *)
Definition cumul_WLI (ts: seq task) (tsk: task)
                             (intv: time) : time :=
  cumul_WL ts tsk Ideal intv.

(* drifted case. Sum D *)
Definition cumul_WLD (df: DT) (ts: seq task) (tsk: task)
                            (intv: time) : time :=
  cumul_WL ts tsk (df tsk) intv.

(* intermediate case. Sum M *)
Definition cumul_WLM (df: DT) (ts: seq task) (tsk: task)
                            (intv: time) : time :=
  cumul_WL' ts tsk (df tsk) Ideal intv.


(****** worst case response time ***************************************)

(* only used as fuel, no need for rescaling *)
Definition max_steps (tsk: task) :=
      tsk_deadline tsk - tsk_cost tsk + 1.

(* general definition *)
Definition wcrt (ts: seq task) (tsk: task) (dr: nat) : option time :=
      iter_fixpoint (cumul_WL ts tsk dr)
                    (max_steps tsk) (tsk_cost tsk * dr).

(* rescaled ideal case. wcrt I *)
Definition wcrt_I (ts: seq task) (tsk: task) : option time :=
  wcrt ts tsk Ideal.  

(* drifted case. wcrt D *)
Definition wcrt_D (df: DT) (ts: seq task) (tsk: task) : option time :=
  wcrt ts tsk (df tsk).  
  
(******* cumulative WL difference ************************************)

(* cumulative workload difference.
   Sum D - Sum I *)
Definition cumul_WLDI_diff (df: DT) (ts: seq task) (tsk: task)
           (intvI intvD: time) :
  nat := cumul_WLD df ts tsk intvD - cumul_WLI ts tsk intvI.

(* Sum M - Sum I *)
Definition cumul_WLMI_diff (df: DT) (ts: seq task) (tsk: task)
           (intvI: time) :
  nat := cumul_WLM df ts tsk intvI - cumul_WLI ts tsk intvI.

(* Sum M - Sum D *)
Definition cumul_WLMD_diff (df: DT) (ts: seq task) (tsk: task)
           (intvI intvD: time) :
  nat := cumul_WLM df ts tsk intvI - cumul_WLD df ts tsk intvD.

(* quite trivially,  
   Sum D - Sum I = (Sum M - Sum I) - (Sum M - Sum D).   *)
Lemma cumul_diff_lemma_1 (df: DT) (ts: seq task) (tsk: task)
      (intvI intvD: time) :
  cumul_WLDI_diff df ts tsk intvI intvD =
      cumul_WLMI_diff df ts tsk intvI - cumul_WLMD_diff df ts tsk intvI intvD.
Admitted.

(******* cumulative difference *****************************************)

(* cumulative workload drift.
   Sum (D - I)  *)
Definition cumul_diff_DI (df: DT) (ts: seq task) (tsk: task)
           (intvI intvD: time) : nat :=
  \sum_(tsk' <- ts | heq_prior tsk' tsk) (task_diff_DI df tsk' intvI intvD).

(* Sum (M - I) *)
Definition cumul_diff_MI (df: DT) (ts: seq task) (tsk: task)
           (intv: time) : nat :=
  \sum_(tsk' <- ts | heq_prior tsk' tsk) (task_diff_MI df tsk' intv).

(* Sum (M - D) *)
Definition cumul_diff_MD (df: DT) (ts: seq task) (tsk: task)
           (intvI intvD: time) : nat :=
  \sum_(tsk' <- ts | heq_prior tsk' tsk) (task_diff_MD df tsk' intvI intvD).

(* Notice that 'Sum (M - D)' is 0 when all the activations are preserved.
   Sum (D - I) = Sum (M - I) - Sum (M - D).   *)
Lemma cumul_diff_lemma_2 (df: DT) (ts: seq task) (tsk: task)
      (intvI intvD: time) :
  cumul_diff_DI df ts tsk intvI intvD =
  cumul_diff_MI df ts tsk intvI - cumul_diff_MD df ts tsk intvI intvD.
Admitted.  

(* Sum D - Sum I = Sum (D - I) *)
Lemma cumul_diff_lemma_3 (df: DT) (ts: seq task) (tsk: task)
      (intvI intvD: time) :
  cumul_WLDI_diff df ts tsk intvI intvD =
  cumul_diff_DI df ts tsk intvI intvD.
Admitted.  

(***** WCRT drifting divergence *****************************************)

(* difference in response time.
   wcrt D - wrct I *)
Definition wcrt_DI_diff (df: DT) (ts: seq task) (tsk: task) : option nat :=
  let mintvI := wcrt_I ts tsk in
  let mintvD := wcrt_D df ts tsk in
  match mintvI with
  | Some intvI => match mintvD with
                  | Some intvD =>   
                      Some (intvD - intvI)
                  | None => None
                  end
  | None => None
  end.             

(* response time difference.
   wrct (D - I) *)
Definition wcrt_diff_DI (df: DT) (ts: seq task) (tsk: task) :
          option nat :=
  let mintvI := wcrt_I ts tsk in
  let mintvD := wcrt_D df ts tsk in
  match mintvI with
  | Some intvI => match mintvD with
                  | Some intvD =>   
                      Some (cumul_diff_DI df ts tsk intvI intvD)
                  | None => None
                  end
  | None => None
  end.            

(**************************************************************************)
(************** Lazy-style analysis ****************************************)

(* general definition: returns WL factor and number of activations as
   a pair *)
Definition task_lWL (tsk: task) (dr1 dr2: nat) (intv: time) : time * nat 
  := let n := (div_ceil intv (tsk_period tsk * dr1)) in
     (dr2, n). 

(* rescaled ideal case *)
Definition task_lWLI (tsk: task) (intv: time) : time * nat 
  := task_lWL tsk Ideal Ideal intv.

(* drifted case *)
Definition task_lWLD (df: DT) (tsk: task) (intv: time) : time * nat 
  := task_lWL tsk (df tsk) (df tsk) intv.

(* intermediate case *)
Definition task_lLM (df: DT) (tsk: task) (intv: time) : time * nat 
  := task_lWL tsk Ideal (df tsk) intv.

(******* datastructure for drift analysis ****************************)

Import ListNotations.

(* Datastructure to store workload information for each task in
   presence of drifts. drI and drD are the drifts, cnt1 and
   cnt2 the number of activations *)
Record TInf : Type := tinf {
                            tinf_tsk : task;
                            tinf_actI : nat;
                            tinf_actD : nat;
                            tinf_drI := Ideal;
                            tinf_drD : nat;
                            }.

(* Lifts two time intervals to a TInf *)
Definition TInf_ret (df: DT) (tsk: task) (intvI intvD: time) : TInf :=
  let ppI := task_lWLI tsk intvI in
  let ppD := task_lWLD df tsk intvD in
  tinf tsk (snd ppI) (snd ppD) (fst ppD).

(* lifts a single TInf to a list *)
Definition TInf_ret_1 (tsk: task) : list TInf :=
  let d := tsk_drift tsk in [tinf tsk 1 1 d].  

(******* single task WL ********************************************)

(* computed single task WL *)

Definition task_cWLI (w: TInf) : nat := (tsk_cost (tinf_tsk w)) *
                                         (tinf_drI w) * (tinf_actI w).

Definition task_cWLD (w: TInf) : nat := (tsk_cost (tinf_tsk w)) *
                                         (tinf_drD w) * (tinf_actD w).

Definition task_cWLM (w: TInf) : nat := (tsk_cost (tinf_tsk w)) *
                                         (tinf_drD w) * (tinf_actI w).

(********** cumulative WL *********************************************)

(* TInf-based general definition of cumulative workload: 
   returns a list of TInf *)
Definition cml_lWL (df: DT) (ts: seq task) (tsk: task)
                   (intvI intvD: time) : list TInf :=
  map (fun tsk' => TInf_ret df tsk' intvI intvD)
      [seq tsk' <- ts | heq_prior tsk' tsk].

(* computed cumulative WL *)

Definition cml_cWLI (ww: list TInf) : nat := \sum_(x <- ww) (task_cWLI x).

Definition cml_cWLD (ww: list TInf) : nat := \sum_(x <- ww) (task_cWLD x).

Definition cml_cWLM (ww: list TInf) : nat := \sum_(x <- ww) (task_cWLM x).

(* lifting of cml_WL *)
Definition cml_fWL (df: DT) (ts: seq task) (tsk: task)
           (ww: list TInf) : list TInf :=
  let intvI := cml_cWLI ww in
  let intvD := cml_cWLD ww in
  cml_lWL df ts tsk intvI intvD.

(*********** WCRT ************************************************)

(* temporary fix: 
   comparison between TInf structures, based on cml WL *)
Variable dummy_eq : forall T: Type, T -> T -> bool.
Definition TInf_cmp (w1 w2: list TInf) : bool :=
  dummy_eq nat (cml_cWLI w1) (cml_cWLI w2) &&
  dummy_eq nat (cml_cWLD w1) (cml_cWLD w2). 

(* simpler iterative fixpoint *)
Fixpoint iter_fixpointS {T: Type}
         (cmp: list T -> list T -> bool)
         (f: list T -> list T) 
         (n: nat) (x: list T) : list T :=
  match n with
  | S n' => let x' := f x in
        if cmp x x' then x
        else iter_fixpointS cmp f n' x'  
  | 0 => nil
  end.    

(* WCRT based on iter_fixpointL *)
Definition wcrt_lS (df: DT) (ts: seq task) (tsk: task) :
  list TInf := iter_fixpointS TInf_cmp (cml_fWL df ts tsk) (max_steps tsk)
                              (TInf_ret_1 tsk).

(* The ideal WCRT *)
Definition wcrt_cLI (df: DT) (ts: seq task) (tsk: task) : nat :=
  cml_cWLI (wcrt_lS df ts tsk).

(* The drifted WCRT *)
Definition wcrt_cLD (df: DT) (ts: seq task) (tsk: task) : nat :=
  cml_cWLD (wcrt_lS df ts tsk).

(**** single task differences ****************************************)

Definition drift_diff (x: TInf) : nat :=
  tinf_drD x - tinf_drI x.

Definition activ_diff (x: TInf) : nat :=
  tinf_actD x - tinf_actI x.

(**** cumulative WL differences ***************************************)

(* list of the differences in cumulative WL *)

Definition cumul_diff_lDI (ww: list TInf) : list nat :=
  map (fun x => tsk_cost (tinf_tsk x) *
             (tinf_drD x * tinf_actD x - tinf_drI x * tinf_actI x)) ww.

Definition cumul_diff_lMI (ww: list TInf) : list nat :=
  map (fun x => tsk_cost (tinf_tsk x) * tinf_actI x * drift_diff x) ww.

Definition cumul_diff_lMD (ww: list TInf) : list nat :=
  map (fun x => tsk_cost (tinf_tsk x) * tinf_drD x * activ_diff x) ww.

(* total difference in cumulative WL *)

Definition cumul_diff_cDI (ww: list TInf) : nat :=
   \sum_(x <- cumul_diff_lDI ww) x. 
  
Definition cumul_diff_cMI (ww: list TInf) : nat :=
   \sum_(x <- cumul_diff_lMI ww) x. 
  
Definition cumul_diff_cMD (ww: list TInf) : nat :=
   \sum_(x <- cumul_diff_lMD ww) x. 

(* Similar to cumul_diff_lemma_2.
   Sum (D - I) = Sum (M - I) - Sum (M - D).   *)
Lemma cumul_diff_lemma (ww: list TInf) :
  cumul_diff_cDI ww = cumul_diff_cMI ww - cumul_diff_cMD ww.
Admitted.

(*** preservation of activation numbers ****************************)

(* preservation of the number of activations for each task *)
Definition strong_act_pres_list (ww: list TInf) : list bool :=
  map (fun x => dummy_eq nat (tinf_actI x) (tinf_actD x)) ww.

Definition weak_act_pres_list (ww: list TInf) : list bool :=
  map (fun x => tinf_actI x <= tinf_actD x) ww.

(* cumulative activation preservation *)
Definition act_pres (ww: list TInf) : nat := 
   \prod_(x <- weak_act_pres_list ww) x. 

(*****************************************************************)

(* WL difference list *)
Definition wcrt_diff_list (df: DT) (ts: seq task) (tsk: task) : list nat :=
  cumul_diff_lDI (wcrt_lS df ts tsk).

(* total WL difference *)
Definition wcrt_diff (df: DT) (ts: seq task) (tsk: task) : nat :=
  cumul_diff_cDI (wcrt_lS df ts tsk).

(* ideal activation list *)
Definition wcrt_actI (df: DT) (ts: seq task) (tsk: task) : list nat :=   
  map tinf_actI (wcrt_lS df ts tsk).

(* drifting activation list *)
Definition wcrt_actD (df: DT) (ts: seq task) (tsk: task) : list nat :=   
  map tinf_actD (wcrt_lS df ts tsk).

(* weak activation preservation condition *)

Definition wcrt_act_pres (df: DT) (ts: seq task) (tsk: task) : nat :=  
  act_pres (wcrt_lS df ts tsk).

Definition wcrt_act_preserve (df: DT) (ts: seq task) (tsk: task) : Prop :=   
  wcrt_act_pres df ts tsk = 1.

(********** TInf-based models ********************************************)

Require Import ZArith.

(* temporary fix *)
Variable subtr' : nat -> nat -> Z.
Variable abs' : Z -> nat.
(* absolute value of Z subtraction *)
Definition abs_subtr (n1 n2: nat) := abs' (subtr' n1 n2). 
Definition abs_LT (n1 n2: nat) : comparison  :=
  let x1 := abs_subtr Ideal n1 in
  let x2 := abs_subtr Ideal n2 in
  Nat.compare x1 x2.

(* comparison between drifts *) 

Definition drift_less_eq (ts: seq task) (df1 df2: DT) : Prop :=
  forall tsk: task, List.In tsk ts -> df1 tsk <= df2 tsk.

Definition drift_less (ts: seq task) (df1 df2: DT) : Prop :=
  drift_less_eq ts df1 df2 /\
  exists tsk: task, List.In tsk ts /\ df1 tsk < df2 tsk.

(* fixed the number of activations, df is a maximal drift that keeps
   the cumulative difference below dlt. we consider only drifts that
   preserve activations wrt the ideal case *)
Definition wcrt_diff_cond (df: DT) (ts: seq task) (tsk: task) (dlt: nat) :=
    forall t: task, wcrt_act_preserve df ts tsk /\ 
                    wcrt_diff df ts tsk <= dlt /\
                    forall df' : DT,
                      drift_less ts df df' /\
                      wcrt_actD df' ts tsk = wcrt_actD df ts tsk ->
                      wcrt_diff df' ts tsk > dlt.

Definition wcrt_full_cond (df: DT) (ts: seq task) (dlt: nat) := 
  forall tsk, List.In tsk ts -> wcrt_diff_cond df ts tsk dlt.

(* Constrained notion of drift model relation (using the relation
   above). This definition is meant to reflect on the drift bounds. *)
Definition wcrt_diff_cond_embedded_drift_model (dlt: time) :
      arrival_seq -> schedule PState -> Prop :=
  fun asq sch => exists asq0 sch0, transl_arr_seq asq0 asq
             /\ base_model asq0 sch0                
             /\ base_model asq sch
             /\ wcrt_full_cond tsk_drift model_tasks dlt.

(******************************************************************)
(* SINGLE-CLOCK DRIFT WCRT INCREMENTAL RECOMPUTATION *)

Definition single_drift_diff_cond_G (df: DT) (tsk: task)
                                       (w0 w1: time) : Prop :=
  w1 = w0 - (activsI tsk w0) + (activsD df tsk w1).

Definition single_drift_wl_update (df: DT) (tsk: task)
                             (w0: time) (x: nat) : nat :=
   w0 - (activsI tsk w0) + x * tsk_cost tsk * df tsk.  

Definition single_drift_wcrt_update (df: DT) (ts: list task) (tsk: task)
                             (x: nat) : nat :=
   single_drift_wl_update df tsk (wcrt_I ts tsk) x. 

Definition single_drift_diff_cond (df: DT) (tsk: task)
                                    (w0: time) (x: nat) : Prop := 
  let w1 := single_drift_wl_update df tsk w0 x in
  x = div_ceil w1 (tsk_period tsk * df tsk).

Definition single_drift_wcrt_cond (df: DT) (ts: list task) (tsk: task)
                                     (x: nat) : Prop :=  
  single_drift_diff_cond df tsk (wcrt_I ts tsk) x.

Definition single_drift_diff_bool_cond (df: DT) (tsk: task)
                                    (w0: time) (x: nat) : bool := 
  let w1 := single_drift_wl_update df tsk w0 x in
  dummy_eq nat x (div_ceil w1 (tsk_period tsk * df tsk)).

Definition single_drift_wcrt_bool_cond (df: DT) (ts: list task) (tsk: task)
                                     (x: nat) : bool :=  
  single_drift_diff_bool_cond df tsk (wcrt_I ts tsk) x.

Definition max_act (df: DT) (ts: list task) (tsk: task) (dlt: time) : nat :=
  div ((activsI tsk (wcrt_I ts tsk) * tsk_cost tsk) + dlt)
      (tsk_cost tsk * (df tsk)).

(*
Definition single_drift_wcrt_bool_cond_X
           (df: DT) (ts: list task) (tsk: task) (dlt: time) (x: nat) : bool :=  
  let y := max_act df ts tsk dlt - x in
  single_drift_wcrt_bool_cond df ts tsk y.

Definition single_drift_diff_bool_bi_cond (df: DT) (tsk: task)
                                    (w0 w1: time) (x: nat) : bool := 
  andb (dummy_eq nat w1 (w0 - (activsI tsk w0) + x * tsk_cost tsk * df tsk)) 
       (dummy_eq nat x (div_ceil w1 (tsk_period tsk * df tsk))).

Definition single_drift_wcrt_bool_bi_cond (df: DT) (ts: list task)
                                     (tsk: task) (w1: time) (x: nat) : bool :=  
  single_drift_diff_bool_bi_cond df tsk (wcrt_I ts tsk) w1 x.

Definition single_drift_wcrt_bool_bi_cond_X
           (df: DT) (ts: list task) (tsk: task) (dlt: time)
           (w1: time) (x: nat) : bool :=  
  let y := max_act df ts tsk dlt - x in
  single_drift_wcrt_bool_bi_cond df ts tsk w1 y.
*)

Fixpoint wcrt_SD (df: DT) (ts: list task) (tsk: task) (dlt: time) (x: nat) :
  option nat :=
(*  let y := max_act df ts tsk dlt - x in *)
  match x with
  | 0 => None
  | S n => if single_drift_wcrt_bool_cond df ts tsk (S n) then
              Some (single_drift_wcrt_update df ts tsk (S n)) else
              wcrt_SD df ts tsk dlt n end.          

(*****************************************************************)
(***** alternative WRCT ******************************************)

(* iterative fixpoint with option types (redundant since we have
   lists, but more similar to the origianl definition) *)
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

(* WCRT based on iter_fixpointC *)
Definition wcrt_lC (df: DT) (ts: seq task) (tsk: task) (mm: nat) :
  option (list TInf) :=
    iter_fixpointC TInf_cmp (cml_fWL df ts tsk) mm (TInf_ret_1 tsk).

End DRIFT_BOUNDS.
