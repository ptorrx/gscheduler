Require Import Nat.
Require Import ListSet. 
Require Import PeanoNat.
Require Import List.

Require Import utils_BaseAux4.
Require Import utils_EnvAux4.
Require Import utils_Compare4.
Require Import input_ArrivalData4.
Require Import model_DataStruct4.
Require Import model_Policies4.
Require Import lib_DataLib4.
Require Import lib_SchedAuxLib4.
Require Import lang_SchedLib4.
Require Import lang_FuncSpec4.

Require Import output_Traces4.
Require Import spec_Soundness4.


From mathcomp Require Import ssrnat ssrbool fintype.
Require Export prosa.behavior.all. 
Require Import prosa.model.task.concept. 


Import ListNotations.

Section ProsaIF.

(* The matching 'concrete' Prosa classic-style Job type *)
Definition Job : JobType.
Admitted.

Variable job_id2Job : job_id -> Job. 
Variable Job2Event : Job -> Event.

Definition Event2job_id : Event -> job_id.
Admitted.

Definition Event2Job : Event -> Job := fun e => job_id2Job (Event2job_id e).

Definition Job2job_id : Job -> job_id := fun j => Event2job_id (Job2Event j).

(* basic translation of a Prosa arrival sequence into a scheduler one *)
Definition arr_seq_from_Prosa (arr_seq: arrival_sequence Job) :
  Arrival_seq :=
  fun t => map Job2Event (arr_seq t).

Definition arr_seq_to_Prosa (arr_seq: Arrival_seq) :
  arrival_sequence Job :=
  fun t => map Event2Job (arr_seq t).

(* the Prosa core type corresponding to a given GCS model *) 
Variable CoreI : Model -> finType.

Variable CoreI2core_id : forall M: Model, CoreI M -> core_id.
Variable core_id2CoreI : forall M: Model, core_id -> option (CoreI M).

(* Instantiation of ProcessorState *)

Definition scheduled_on_CI (M: Model) (j: Job)
           (cenv: Core_env) (k: CoreI M) : bool :=
  let i := Job2job_id j 
  in let c := CoreI2core_id M k   
  in match (findE cenv c) with
     | Some x => T_eqb i (fst x)
     | _ => false end.                

Definition service_in_CI_aux (M: Model) (cenv: Core_env) 
           (j: Job) (c: core_id) (w: work) : work :=
  match (core_id2CoreI M c) with
  | Some x => match scheduled_on_CI M j cenv x with
                      | true => w + 1
                      | false => w end
  | _ => w end.              

Definition service_in_CI (M: Model) (j: Job) (cenv: Core_env) : work :=
  fold_right (service_in_CI_aux M cenv j) 0 (map fst cenv).

(* The concrete processor state is given by the GCS core environment
*)
Program Instance CState (M: Model) : ProcessorState Job Core_env :=
        {
           Core := CoreI M ;  
           scheduled_on := scheduled_on_CI M ; 
           service_in := service_in_CI M ;  
        }.
Next Obligation.
Admitted.

(* the concrete Prosa schedule type *) 
Definition schedule_CI := schedule Core_env. 

Definition SchedState2Prosa M : ModelFrame M -> Core_env :=
  fun mf => ST_cenv (snd mf).

(* flattens the schedule up to finite time t *)
Definition flatten_schedule M : time -> (time -> RS (ModelFrame M)) ->
                                RS (time -> ModelFrame M).
Admitted.

Definition Schedule2Prosa M : (time -> ModelFrame M) -> schedule_CI :=
  fun f t => SchedState2Prosa M (f t).

(* Associates a Prosa schedule to a scheduler arrival sequence up to time t *)
Definition BuildProsaSchedule (M: Model)
  (t: time) (arv: Arrival_seq) : RS schedule_CI :=
  let sched := flatten_schedule M t (Scheduler M arv)
  in RS_Bind sched (fun f => OK _ (Schedule2Prosa M f)).        

(* use the scheduler to associate a Prosa schedule to a Prosa arrival
sequence *)
Definition ProsaModelImplementation (M: Model) (t: time) 
  (arr_seq: arrival_sequence Job) : RS schedule_CI :=
  let arv := arr_seq_from_Prosa arr_seq
  in BuildProsaSchedule M t arv.

(* use a Prosa relation to analyse the input-output of the scheduler 
  using a relation up to time t *)
Definition GCSModelAnalysis (M: Model)
  (R: time -> arrival_sequence Job -> schedule_CI -> Prop)   
  (arv: Arrival_seq) (t: time) : Prop :=
  let arr_seq := arr_seq_to_Prosa arv
  in let sched := BuildProsaSchedule M t arv
  in match sched with
     | OK h => R t arr_seq h
     | _ => False
     end.         

End ProsaIF.
