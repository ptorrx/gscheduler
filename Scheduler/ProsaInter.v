Require Import Nat.
Require Import ListSet. 
Require Import PeanoNat.
Require Import List.

Require Import AuxLib.
Require Import ArrivalData.
Require Import DataStruct.
Require Import DataLib.
Require Import State.
Require Import SchedAuxLib.
Require Import SchedLib.
Require Import FuncSpec.
Require Import FuncSpecAlt.
Require Import FuncSpecTop.
Require Import Traces.
Require Import Soundness.

From mathcomp Require Import ssrnat ssrbool fintype.
(* Require Export prosa.behavior.all. 
Require Import prosa.model.task.concept. 
 *)

Import ListNotations.

Variable cost : job_id -> nat.

Variable deadline : job_id -> time.

Parameter cost_ok : forall j: job_id, cost j > 0.

Parameter deadline_ok : forall j: job_id, cost j <= deadline j.

Record State := ST { scheduled : option job_id ;
                      service : job_id -> nat ;
                      present : list job_id
                    }.                 
  
Definition pending (serv: job_id -> nat) (j: job_id) : bool :=
  if ltb (serv j) (cost j) then true else false.

Definition update_serv (serv: job_id -> nat)
                        (exj: option job_id) : job_id -> nat :=
  fun x => match exj with
           | Some j => if (Nat.eqb x j) then serv x + 1 else serv x
           | _ => serv x end.  

(* quick sort *)
Fixpoint qsort {A} (f: A -> A -> bool) (ls: list A) : list A :=
  match ls with
  | nil => nil
  | x :: xs => let ys := qsort f xs in 
               let xs1 := filter (fun y => Bool.eqb (f x y) true) ys in
               let xs2 := filter (fun y => Bool.eqb (f x y) false) ys in
               xs1 ++ (x :: xs2) end.

Definition edf_order (ls: list job_id) : list job_id := qsort ltb ls.

Definition edf_max (ls: list job_id) : option job_id := hd_error ls.

Definition init_state : State := ST None (fun _ => 0) nil.

Definition state_update (arvs: list job_id) (st: State) : State :=
  let serv := service st
  in let exj := scheduled st                          
  in let nserv := update_serv serv exj
  in let npres' := arvs ++ present st
  in let npres := filter (pending nserv) npres'
  in let nexj := edf_max npres
  in ST nexj nserv npres.

Fixpoint Sched (arr_seq: time -> list job_id) (t: time) : State :=
  match t with
  | 0 => init_state
  | S n => let arvs := arr_seq n
           in let st := Sched arr_seq n
           in state_update arvs st end.                           

Inductive SchedRel (arr_seq: time -> list job_id) :
                                        time -> State -> Prop :=
  | Sched_0 : SchedRel arr_seq 0 init_state 
  | Sched_S : forall n st, SchedRel arr_seq n st ->
    let arvs := arr_seq n
    in let st := Sched arr_seq n                           
    in SchedRel arr_seq (S n) (state_update arvs st).

Require Import Specif.

Definition SchedFun (arr_seq: time -> list job_id) (t: time) : Set
   := sig (fun st => SchedRel arr_seq t st).

Definition SchedFun_proj1 (arr_seq: time -> list job_id) (t: time)
           (x: SchedFun arr_seq t) : State := proj1_sig x.

Lemma option_eq_dec {A: Type}
     : (forall x y : A, {x = y} + {x <> y}) ->
       forall m m' : option A, {m = m'} + {m <> m'}.
  intros.
  destruct m.
  destruct m'.
  eapply lift_eq; eauto.
  right; discriminate.
  destruct m'.
  right; discriminate.
  left; auto.
Defined.  

Fixpoint arrived_before (arr_seq: time -> list job_id) (t: time) :
  list job_id :=
  match t with
  | 0 => nil
  | S n => (arr_seq n) ++ arrived_before arr_seq n end.         

Fixpoint inList (ls: list nat) (n: nat) : bool :=
  match ls with
  | nil => false
  | x :: xs => match (Nat.eq_dec x n) with
               | left _ => true
               | _ => inList xs n end end.

Definition arr_seq_OK (arr_seq: time -> list job_id) : Prop :=
  forall t, let ls0 := arrived_before arr_seq t
            in let ls1 := arr_seq t
            in let ls := ls0 ++ ls1                      
            in length ls = length (nodup Nat.eq_dec ls).                      

Lemma SchedSpec (arr_seq: time -> list job_id) (K: arr_seq_OK arr_seq) :
  forall t: time, sig (fun st : State => forall j: job_id,
                           let arvs := arrived_before arr_seq t in
                           inList arvs j ->
                           pending (service st) j ->
                           let exj := scheduled st in 
                           exists j': job_id, exj = Some j'
                                              /\ inList arvs j            
                                              /\ pending (service st) j'
                                              /\ deadline j' <= deadline j).
  induction t.
  econstructor 1 with (x:=init_state).
  simpl.
  intros; congruence.

  destruct IHt as [st0 IH].
  econstructor 1 with (x:=state_update (arr_seq t) st0).
  simpl.
  intros.

  assert (inList (arr_seq t) j \/ inList (arrived_before arr_seq t) j) as A0.
  admit.

(*  
  remember ([seq x <- arr_seq t ++ present st0
            | pending (update_serv (service st0) (scheduled st0)) x]) as ls0.
  destruct ls0.
  admit.
  

  assert (exists j1, edf_max (j0 :: ls0) = Some j1) as A1.
  admit.
  destruct A1 as [j1 A1].
  
  econstructor 1 with (x:=j1).
  constructor; eauto.
  constructor; eauto.
  constructor.
  admit.
  admit.
Admitted.
 *)
Admitted.  

(********************************************************************)

(** Relation with Prosa *)

Section ProsaTr.

(* The job definition that corresponds more closely to the Prosa one
 *)
Record CJob : Type := CJ {
  cid : job_id ;
  cjob : Job ;                            
  }.

(* REINTEGRATE: 

(* FIXME: fantasy cast function from Type to eqType (ssreflect). In
fact, we need to define a cast for TIjob, first defining decidable
equality, etc.. *)
Variable Type2eqType : Type -> eqType.

(* The matching 'concrete' Prosa classic-style Job type *)
Definition Job : JobType := Type2eqType CJob.

(* FIXME: to be replaced with a definition *)
Variable Job2CJob : Job -> CJob.

Definition map_Job2CJob (sq: seq Job) : list CJob :=
  map Job2CJob sq.

(* basic translation of a Prosa arrival sequence into a scheduler one,
   ignoring scheduler activations. *)
Definition arrival_seq_translation (arr_seq: arrival_sequence Job) :
  Arrival_seq :=
  fun t =>
    let tjs := map_Job2CJob (arr_seq t) in map (fun j => let x := cjob j 
        in JA (arrival_time x) (arrival_core x) (cid j) (base_job x)) tjs.

(* FIXME: to be replaced with a cast for (list core_id). *)
Variable Type2finType : forall A: Type, list A -> finType.

Definition CoreI (M: Model) := Type2finType core_id (model_cores M).

(* FIXME: to be replaced with definitions *)
Variable CoreI2core_id : forall M: Model, CoreI M -> core_id.
Variable core_id2CoreI : forall M: Model, core_id -> option (CoreI M).

(* Instantiation of ProcessorState *)

Definition scheduled_on_CI (M: Model) (j: Job)
           (cenv: CEnv) (k: CoreI M) : bool :=
  let i := cid (Job2CJob j) 
  in let c := CoreI2core_id M k   
  in match (findE cenv c) with
     | Some x => Nat.eqb i (ci_job x)
     | _ => false end.                

Definition service_in_CI_aux (M: Model) (cenv: CEnv) 
           (j: Job) (c: core_id) (w: work) : work :=
  match (core_id2CoreI M c) with
  | Some x => match scheduled_on_CI M j cenv x with
                      | true => w + 1
                      | false => w end
  | _ => w end.              

Definition service_in_CI (M: Model) (j: Job) (cenv: CEnv) : work :=
  fold_right (service_in_CI_aux M cenv j) 0 (map fst cenv).


(* The concrete processor state is given by the core environment, 
   associating core ids with core info: 
      CEnv := list (core_id * Core_info)
*)
Program Instance CState (M: Model) : ProcessorState Job CEnv :=
        {
           Core := CoreI M ;  
           scheduled_on := scheduled_on_CI M ; 
           service_in := service_in_CI M ;  
        }.
Next Obligation.
Admitted.

(* the concrete Prosa schedule type *) 
Definition schedule_CI := schedule CEnv. 

(* Associates scheduler trace to Prosa schedule, up to time tm.  It
   says that for each t up to tm, there is a slice that covers t, and
   the Prosa schedule for that time is the core_env of the slice. *)
Definition match_schedule (M: Model) (arv: Arrival_seq)
           (sls: list (Slice M arv)) (sched: schedule_CI) (tm: time) : Prop :=
  forall t, t < tm ->
            exists sl, In sl sls /\
                       slice_start_time _ M arv sl <= t /\
                       slice_end_time _ M arv sl > t /\
                       core_env M (slice_sched_state _ M arv sl) = sched t.

(* Prosa relation of interest, to be defined. This should be the
   translation of the correctness statement, parametried by the policy
   in M. *)  
Variable RelationOfInterest :
  Model -> arrival_sequence Job -> schedule_CI -> time -> Prop.

(* Once RelationOfInterest is appropriately instantiated, this gives
   the statement of the refinement relation: for each Prosa arrival
   sequence and for each scheduler trace relaed to its translation,
   there is a Prosa schedule which corresponds to the trace, and which
   satisfies the relation of interest. This means that the behaviour
   of the scheduler is included in the behaviour of the Prosa model,
   i.e. that Prosa can always simulate the scheduler, or equivalently,
   that the scheduler backward-simulates the Prosa model. Once the
   Correctness therem is proved, this one could be proved on its top,
   using the translation definitions. *)
Definition Refinement (M: Model) (arr_seq: arrival_sequence Job) : Prop :=
     let arr_seq_T := arrival_seq_translation arr_seq  
     in forall schedule_prefixes: list (Slice M arr_seq_T),  
       SliceTrace M arr_seq_T schedule_prefixes ->
       let tm := end_seq_time _ M arr_seq_T schedule_prefixes 
       in exists sched: schedule_CI,
          match_schedule M arr_seq_T schedule_prefixes sched tm /\          
          forall t: time,
            t < tm ->
            RelationOfInterest M arr_seq sched t.

(*
Definition ProsaInter (arr_seq: arrival_sequence Job) : Prop :=
     let arr_seq_T := arrival_seq_translation arr_seq  
     in exists sched: schedule_CI,
       forall t: time,
         match_schedule M arr_seq_T sched (Sched arr_seq) t /\
         EDF_at arr_seq_T sched t.     
*)

*)

End ProsaTr.

(* translation with the trivial activation model: the scheduler is
   activated by each job arrival. *)
(*
Definition triv_act_arrival_seq_translation
           (arr_seq: arrival_sequence Job) : Arrival_seq :=
  fun t => let tjs := arrival_seq_translation arr_seq t in
    match tjs with
    | nil => nil
    | _ => QI t :: tjs end.
*)

