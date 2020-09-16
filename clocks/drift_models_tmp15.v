Require Import Nat.
Require Import ListSet. 
Require Import PeanoNat.
Require Import List.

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

(* The scaling factor by which discrete time granularity is encreased,
   large enough to allow for all the drifts in the model to be
   represented.  *)
Variable Scale : nat.

(* A drift factor is associated to each clock. *)
Variable Drift : clock -> nat.

(* The factor by which we rescale the ideal (or basic) model.
   Drifting can lead to either faster or slower clocks. Values between
   1 and Ideal are for faster one, values between Ideal and Scale are
   for slower ones.  *)
Variable Ideal : nat.

Hypothesis IdealMainCondition: Ideal <= Scale.

(* Main general condition on drifts: drifts are bounded by Scale. *)
Hypothesis DriftMainCondition: forall c, Drift c <= Scale.

(* In the model, we assume we have a given set of clocks *)
Variable ModelClocks : set clock.

(* The main function to rescale time values (instants and durations)
   with respect to a clock.  *)
Definition time_drift (c: clock) (t: time) := t * (Drift c).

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

(****** tak activations ***************************************)

(* number of activations - general definition *)
Definition activs (tsk: task) (dr: nat) (intv: time) : time :=
  div_ceil intv (tsk_period tsk * dr).

Definition activsI (tsk: task) (intv: time) : time :=
  activs tsk Ideal intv.

Definition activsD (df: DT) (tsk: task) (intv: time) : time :=
  activs tsk (df tsk) intv.

(**** intereseting conditions **************************************)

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
Definition wcrtI (ts: seq task) (tsk: task) : option time :=
  wcrt ts tsk Ideal.  

(* drifted case. wcrt D *)
Definition wcrtD (df: DT) (ts: seq task) (tsk: task) : option time :=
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
Definition wcrtDI_diff (df: DT) (ts: seq task) (tsk: task) : option nat :=
  let mintvI := wcrtI ts tsk in
  let mintvD := wcrtD df ts tsk in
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
  let mintvI := wcrtI ts tsk in
  let mintvD := wcrtD df ts tsk in
  match mintvI with
  | Some intvI => match mintvD with
                  | Some intvD =>   
                      Some (cumul_diff_DI df ts tsk intvI intvD)
                  | None => None
                  end
  | None => None
  end.            

(**************************************************************************)
(************** Lazy analysis ********************************************)

(* general definition: returns WL factor and number of activations as
   a pair *)
Definition Task_WL (tsk: task) (dr1 dr2: nat) (intv: time) : time * nat 
  := let n := (div_ceil intv (tsk_period tsk * dr1)) in
     (dr2, n). 

(* rescaled ideal case *)
Definition Task_WLI (tsk: task) (intv: time) : time * nat 
  := Task_WL tsk Ideal Ideal intv.

(* drifted case *)
Definition Task_WLD (df: DT) (tsk: task) (intv: time) : time * nat 
  := Task_WL tsk (df tsk) (df tsk) intv.

(* intermediate case *)
Definition Task_LM (df: DT) (tsk: task) (intv: time) : time * nat 
  := Task_WL tsk Ideal (df tsk) intv.

(******* analysis extended with drift **************************************)

Variable dummy_eq : forall T: Type, T -> T -> bool.

(* Datastructure to store workload information for each task in
   presence of drifts. wl1 and wl2 are the workload factors, cnt1 and
   cnt2 the number of activations *)
Record TInf : Type := tinf {
                            tinf_tsk : task;
                            tinf_cnt1 : nat;
                            tinf_cnt2 : nat;
                            tinf_wl1 : nat;
                            tinf_wl2 : nat;
                            }.

(* Lifts two time intervals to a TInf *)
Definition TInf_ret (df: DT) (tsk: task) (intvI intvD: time) : TInf :=
  let ppI := Task_WLI tsk intvI in
  let ppD := Task_WLD df tsk intvD in
  tinf tsk (snd ppI) (snd ppD) (fst ppI) (fst ppD).

Definition ltask_WLI (w: TInf) : nat := (tsk_cost (tinf_tsk w)) *
                                         (tinf_wl1 w) * (tinf_cnt1 w).

Definition ltask_WLD (w: TInf) : nat := (tsk_cost (tinf_tsk w)) *
                                         (tinf_wl2 w) * (tinf_cnt2 w).

Definition ltask_WLM (w: TInf) : nat := (tsk_cost (tinf_tsk w)) *
                                         (tinf_wl2 w) * (tinf_cnt1 w).

(* TInf-based general definition of cumulative workload: 
   returns a list of TInf *)
Definition lcml_WL (df: DT) (ts: seq task) (tsk: task)
                   (intvI intvD: time) : list TInf :=
  map (fun tsk' => TInf_ret df tsk' intvI intvD)
      [seq tsk' <- ts | heq_prior tsk' tsk].

Definition lcml_WLI (ww: list TInf) : nat := \sum_(x <- ww) (ltask_WLI x).

Definition lcml_WLD (ww: list TInf) : nat := \sum_(x <- ww) (ltask_WLD x).

Definition lcml_WLM (ww: list TInf) : nat := \sum_(x <- ww) (ltask_WLM x).

(* lifting of cml_WL *)
Definition cml_WL2 (df: DT) (ts: seq task) (tsk: task)
           (ww: list TInf) : list TInf :=
  let intvI := lcml_WLI ww in
  let intvD := lcml_WLD ww in
  lcml_WL df ts tsk intvI intvD.

(* iterative fixpoint with option types *)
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

(* lifts a single TInf to a list *)
Definition TInf_ret1 (tsk: task) : list TInf :=
  let c := tsk_cost tsk in
  let d := tsk_drift tsk in
  [tinf tsk 1 1 (c * Ideal) (c * d)].  

(* comparison between TInf structures *)
Definition TInf_cmp (w1 w2: list TInf) : bool :=
  dummy_eq nat (lcml_WLI w1) (lcml_WLI w2) &&
  dummy_eq nat (lcml_WLD w1) (lcml_WLD w2). 

(* WCRT based on iter_fixpointC *)
Definition wcrt_EC (df: DT) (ts: seq task) (tsk: task) (mm: nat) :
  option (list TInf) :=
    iter_fixpointC TInf_cmp (cml_WL2 df ts tsk) mm (TInf_ret1 tsk).

(********************************************************************)

(* simpler iterative fixpoint *)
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

(* WCRT based on iter_fixpointL *)
Definition wcrt_EL (df: DT) (ts: seq task) (tsk: task) :
  list TInf :=
    iter_fixpointL TInf_cmp (cml_WL2 df ts tsk) (max_steps tsk) (TInf_ret1 tsk).

(* The ideal WCRT *)
Definition wcrt_ELI (df: DT) (ts: seq task) (tsk: task) :=
  lcml_WLI (wcrt_EL df ts tsk).

(* The drifted WCRT *)
Definition wcrt_ELD (df: DT) (ts: seq task) (tsk: task) :=
  lcml_WLD (wcrt_EL df ts tsk).

(* the differences wrt each task *)
Definition wcrt_diff_list (df: DT) (ts: seq task) (tsk: task) :=
  ldiff_list (wcrt_EL df ts tsk).

(* the cumulative difference *)
Definition wcrt_diff (df: DT) (ts: seq task) (tsk: task) :=
  ext_diff (wcrt_EL df ts tsk).

(* the number of activations  *)
Definition wcrt_cnt (df: DT) (ts: seq task) (tsk: task) :=
  ext_cnt (wcrt_EL df ts tsk).

Require Import ZArith.

Variable subtr' : nat -> nat -> Z.
Variable abs' : Z -> nat.
(* absolute value of Z subtraction *)
Definition abs_subtr (n1 n2: nat) := abs' (subtr' n1 n2). 

Definition abs_LT (n1 n2: nat) : comparison  :=
  let x1 := abs_subtr Ideal n1 in
  let x2 := abs_subtr Ideal n2 in
  Nat.compare x1 x2.

Variable in_task_list : task -> seq task -> Prop.

(***********************************************************************)



(*
(* Lifts two time intervals to a TInf *)
Definition TInf_ret (tsk: task) (dr1 dr2 dr3 dr4: nat)
           (intvA intvB: time) : TInf :=
  let ppI := Task_WL tsk dr1 dr2 intvA in
  let ppD := Task_WL tsk dr3 dr4 intvB in
  tinf tsk (snd ppI) (snd ppD) (fst ppI) (fst ppD).

Definition TInf_ret_DI (df: DT) (tsk: task) 
           (intvD intvI: time) : TInf :=
  TInf_ret tsk (df tsk) (df tsk) Ideal Ideal intvD intvI.

Definition TInf_ret_MI (df: DT) (tsk: task) 
           (intvI: time) : TInf :=
  TInf_ret tsk Ideal (df tsk) Ideal Ideal intvI intvI.

Definition TInf_ret_MD (df: DT) (tsk: task) 
           (intvD intvI: time) : TInf :=
  TInf_ret tsk Ideal (df tsk) (df tsk) (df tsk) intvI intvD.


(* TInf-based general definition of cumulative workload: 
   returns a list of TInf *)
Definition cml_WL (ts: seq task) (tsk: task)
                   (dr1 dr2 dr3 dr4: nat)
                   (intvA intvB: time) : list TInf :=
  map (fun tsk' => TInf_ret tsk' dr1 dr2 dr3 dr4 intvA intvB)
      [seq tsk' <- ts | heq_prior tsk' tsk].

Definition cml_WL_DI (df: DT) (ts: seq task) (tsk: task)
                   (intvI intvD: time) : list TInf :=
  cml_WL ts tsk (df tsk) (df tsk) Ideal Ideal intvI intvD.

Definition cml_WL_MI (df: DT) (ts: seq task) (tsk: task)
                   (intvI: time) : list TInf :=
  cml_WL ts tsk Ideal (df tsk) Ideal Ideal intvI intvI.

Definition cml_WL_MD (df: DT) (ts: seq task) (tsk: task)
                   (intvI intvD: time) : list TInf :=
  cml_WL ts tsk Ideal (df tsk) (df tsk) (df tsk) intvI intvD.
*)




(* list of drif-induced difference in task workloads *)
Definition ldiff_list (ww: list TInf) : list (nat * task) :=
  map (fun x => (tinf_wl1 x - tinf_wl2 x, tinf_tsk x)) ww.

(* cumulative workload difference *)
Definition ldiff (ww: list TInf) : nat := 
   \sum_(x <- ldiff_list ww) (fst x). 

(* preservation of the number of activations for each task *)
Definition ext_cnt_list (ww: list TInf) : list bool :=
  map (fun x => dummy_eq nat (tinf_cnt1 x) (tinf_cnt2 x)) ww.

(* cumulative activation preservation *)
Definition ext_cnt (ww: list TInf) : nat := 
   \prod_(x <- ext_cnt_list ww) x. 


(* iterative fixpoint with option types *)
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

(* lifts a single TInf to a list *)
Definition TInf_ret1 (tsk: task) : list TInf :=
  let c := tsk_cost tsk in
  let d := tsk_drift tsk in
  [tinf tsk 1 1 (c * Ideal) (c * d)].  

(* comparison between TInf structures *)
Definition TInf_cmp (w1 w2: list TInf) : bool :=
  dummy_eq nat (ext_cml_WLI w1) (ext_cml_WLI w2) &&
  dummy_eq nat (ext_cml_WLD w1) (ext_cml_WLD w2). 

(* WCRT based on iter_fixpointC *)
Definition wcrt_EC (df: DT) (ts: seq task) (tsk: task) (mm: nat) :
  option (list TInf) :=
    iter_fixpointC TInf_cmp (cml_WL2 df ts tsk) mm (TInf_ret1 tsk).

(********************************************************************)

(* simpler iterative fixpoint *)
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

(* WCRT based on iter_fixpointL *)
Definition wcrt_EL (df: DT) (ts: seq task) (tsk: task) :
  list TInf :=
    iter_fixpointL TInf_cmp (cml_WL2 df ts tsk) (max_steps tsk) (TInf_ret1 tsk).

(* The ideal WCRT *)
Definition wcrt_ELI (df: DT) (ts: seq task) (tsk: task) :=
  ext_cml_WLI (wcrt_EL df ts tsk).

(* The drifted WCRT *)
Definition wcrt_ELD (df: DT) (ts: seq task) (tsk: task) :=
  ext_cml_WLD (wcrt_EL df ts tsk).

(* the differences wrt each task *)
Definition wcrt_diff_list (df: DT) (ts: seq task) (tsk: task) :=
  ext_diff_list (wcrt_EL df ts tsk).

(* the cumulative difference *)
Definition wcrt_diff (df: DT) (ts: seq task) (tsk: task) :=
  ext_diff (wcrt_EL df ts tsk).

(* the number of activations  *)
Definition wcrt_cnt (df: DT) (ts: seq task) (tsk: task) :=
  ext_cnt (wcrt_EL df ts tsk).

Require Import ZArith.

Variable subtr' : nat -> nat -> Z.
Variable abs' : Z -> nat.
(* absolute value of Z subtraction *)
Definition abs_subtr (n1 n2: nat) := abs' (subtr' n1 n2). 

Definition abs_LT (n1 n2: nat) : comparison  :=
  let x1 := abs_subtr Ideal n1 in
  let x2 := abs_subtr Ideal n2 in
  Nat.compare x1 x2.

Variable in_task_list : task -> seq task -> Prop.

(* Comparison of drift functions.  
   dr1 is less or equally pronounced as dr2. Notice that
   Eq covers also the case of drifts going in opposite directions *)
Definition drift_less_eq (ts: seq task) (df1 df2: DT) : Prop :=
  forall tsk: task, in_task_list tsk ts ->
          abs_LT (df1 tsk) (df2 tsk) = Lt \/ abs_LT (df1 tsk) (df2 tsk) = Eq.

Definition drift_eq (ts: seq task) (df1 df2: DT) : Prop :=
  forall tsk: task, in_task_list tsk ts ->
          abs_LT (df1 tsk) (df2 tsk) = Eq.

(* df is a maximal drift that keeps the cumulative difference below dlt,
   while considering only drifts that preserve activations wrt the ideal case *)
Definition wcrt_diff_cond (df: DT) (ts: seq task) (tsk: task) (dlt: nat) :=
    forall t: task, wcrt_cnt df ts tsk = 1 /\ 
                    wcrt_diff df ts tsk <= dlt /\
                    forall df' : DT,
                      drift_less_eq ts df df' /\
                      wcrt_cnt df' ts tsk = 1 ->
                      drift_eq ts df df' \/ wcrt_diff df' ts tsk > dlt.

Definition wcrt_full_cond (df: DT) (ts: seq task) (dlt: nat) := 
  forall tsk, List.In tsk ts -> wcrt_diff_cond df ts tsk dlt.


(* Constrained notion of drift model relation (using the relation
   above). The definition should reflect on the drift bounds, thus
   abstractly constraining drifts. *)
Definition wcrt_diff_cond_embedded_drift_model (dlt: time) :
      arrival_seq -> schedule PState -> Prop :=
  fun asq sch => exists asq0 sch0, transl_arr_seq asq0 asq
             /\ base_model asq0 sch0                
             /\ base_model asq sch
             /\ wcrt_full_cond tsk_drift model_tasks dlt.


(******************************************************************)
(******************************************************************)

(* proof attempt, also the statement to be revised *)
Lemma wcrt_bound (df: DT) (ts: seq task) (tsk: task) :
  @wcrt_driftDiff df ts tsk = @wcrt_driftBound df ts tsk.
  unfold wcrt_driftBound.
  unfold wcrt_driftDiff.

  unfold wcrtI.
  unfold wcrtD.
  unfold wcrt.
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
  
(***)  
  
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
