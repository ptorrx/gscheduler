Require Import Nat.
Require Import ListSet. 
Require Import PeanoNat.
Require Import List.

Require Import AuxLib.
Require Import DataStruct.
Require Import FuncSpec.
Require Import Traces.

Import ListNotations.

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
            can_run_on M (cluster_env sst) (full_env sst) j c = true /\ 
            is_not_blocked sst j /\
            pending jj = true /\
            job_is_not_task_blocked_on_coreE (core_env sst)
                                             (cluster_env sst)
                                             (job_env sst) c j = true.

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
                can_run_on M (cluster_env sst) (full_env sst) j2 c1 = true) ->
                is_not_blocked sst j2 ->
                job_is_not_task_blocked_in_clusterE 
                                             (cluster_env sst)
                                             (job_env sst) l j2 = true ->  
                HrPrior M sst l j2 j1 ->
                is_executing (cluster_env sst) (core_env sst) j2 = true.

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
  forall j: job_id, can_run_on M (cluster_env sst) (full_env sst) j c = true ->
                    is_blocked sst j \/
                    job_is_task_blocked_on_coreE
                      (core_env sst) (cluster_env sst)  
                      (job_env sst) c j = true \/
                    is_executing (cluster_env sst) (core_env sst) j = true.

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


