Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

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

Import ListNotations.

(**********************************************************************)
(*** Arrival sequences *********)

(* Prosa-style arrival sequence (enhanced with locking events) *)
Definition Arrival_seq : Type := time -> list Event.

(*** Partitioning the event in the arrival sequence *)

(* discriminate over an event: either a job arrival, an activation
   event, or a lock event *)
Definition discr_event (t: time) (l: Event) 
   (md: ModelData) : ModelData :=
  (*   (time * arv_type * compl_type * entry_type * exit_type) :=  *)
  match md with
  | MD acs ars cms ens exs =>   
  match l with
  | ACT => MD (t :: acs) ars cms ens exs
  | JA c j => MD acs ((j, J2 t c) :: ars) cms ens exs 
  | JC j => MD acs ars ((t, j) :: cms) ens exs
  | EN le => MD acs ars cms ((t, le) :: ens) exs
  | EX le => MD acs ars cms ens ((t, le) :: exs) end end.             

Definition add_instant_events (arv: Arrival_seq) (t: time) 
           (md: ModelData) : ModelData :=
  let evs := arv t
  in fold_right (discr_event t) md evs.                


Fixpoint add_interval_events (arv: Arrival_seq) (t d: time) 
         (md: ModelData) : ModelData :=
  match d with
  | 0 => md
  | S n => let rc := add_interval_events arv t n md
           in add_instant_events arv (t + d) rc end.                 

Fixpoint add_interval_events_A (arv: Arrival_seq) (t d: time) 
         (md: ModelData) : ModelData :=
  match d with
  | 0 => md
  | S n => let rc := add_interval_events_A arv t n md
           in match md_acts rc with
              | nil => add_instant_events arv (t + d) rc
              | _ => rc
              end end.                 

Parameter InitSchedState : forall M: Model, @State (model_imms M).

Definition InitModelData : ModelData := MD nil nil nil nil nil.


(**** Traces **********************************************************)
(*** Model Frame Traces **)

Definition ModelFrame (M: Model) : Type := ModelData * @State (model_imms M).

Definition InitModelFrame (M: Model) : ModelFrame M :=
  (InitModelData, InitSchedState M).

Definition activation_cond (M: Model) (sst: @State (model_imms M))
           (md: ModelData) (t: time) : bool :=
  let pp := TM_next sst
  in let t1 := fst pp
  in let t2 := snd pp
  in match (ltb t t1) with
     | true => false
     | false => match (ltb t t2) with
                | true => match md_acts md with
                          | nil => false
                          | _ => true
                          end
                | false => true
                end
     end.             
                    
Definition modelframe_step (M: Model) (arv: Arrival_seq) (t1: time) 
         (md: ModelData) (sst: @State (model_imms M)) : RS (ModelFrame M) := 
   let md1 := add_instant_events arv t1 md                 
   in match activation_cond M sst md1 t1 with
      | false => OK _ (md1, sst)
      | true => RS_Bind (SchedStateUpdate M md1 t1 sst) 
                        (fun y => OK _ (InitModelData, y))
      end.                 
 
Fixpoint modelframe_rec (M: Model) (arv: Arrival_seq) (t d: time) 
         (md: ModelData) : @State (model_imms M) -> RS (ModelFrame M) :=
  let t1 := t + d
  in let F := modelframe_step M arv t1
  in match d with
     | 0 => F md 
     | S n => fun sst => RS_Bind (modelframe_rec M arv t n md sst)
                                 (fun rc => F (fst rc) (snd rc))
     end.


(*** The deterministic scheduler *)
Definition Scheduler (M: Model) (arv: Arrival_seq) (t: time) :
  RS (ModelFrame M) :=
  modelframe_rec M arv 0 t InitModelData (InitSchedState M).


(******************************************************************)
(******************************************************************)

(*** SUPERSEDED *********************************************)

Fixpoint add_interval_events_B (M: Model) (arv: Arrival_seq) (t d: time) 
         (md: ModelData) : @State (model_imms M) -> RS (ModelFrame M) :=
  match d with
  | 0 => fun sst => OK _ (md, sst) 
  | S n => fun sst => RS_Bind (add_interval_events_B M arv t n md sst)
          (fun rc => let md1 := fst rc in let sst1 := snd rc
           in let t1 := t + d        
           in match md_acts md1 with
              | nil => 
                OK _ (add_instant_events arv t1 md1, sst1)
              | _ => RS_Bind (SchedStateUpdate M md1 t1 sst1) 
                (fun y =>
                  OK _ (add_instant_events arv t1 InitModelData, y))
              end) end.                 

Definition Scheduler_B (M: Model) (arv: Arrival_seq) (t: time) :
  RS (ModelFrame M) :=
  add_interval_events_B M arv 0 t InitModelData (InitSchedState M).


(*
Lemma add_interval_events_B (M: Model) (arv: Arrival_seq) (t d: time) 
         (md: ModelData) : @State (model_imms M) -> RS (ModelFrame M).
  induction d.
  exact (fun sst => OK _ (md, sst)).
  intro sst.
  specialize (IHd sst).
  remember IHd as X.
  destruct X as [ rc | ].
  Focus 2.
  exact (Error _ None). 

  destruct rc as [ md1 sst1 ].
  remember md1 as md1b.
  destruct md1.
  destruct md_acts.
  exact (OK _ (fun x => add_instant_events arv (t + d) md1b, sst1)).
*)  
  
(*

Fixpoint add_interval_events_B (M: Model) (arv: Arrival_seq) (t d: time) 
         (md: ModelData) : @State (model_imms M) -> RS (ModelFrame M) :=
  match d with
  | 0 => fun sst => OK _ (md, sst) 
  | S n => fun sst => RS_Bind (add_interval_events_B M arv t n md sst)
          (fun rc => let md1 := fst rc in let sst1 := snd rc
           in let t1 := t + d        
           in match md_acts md1 with
              | nil => 
                OK _ (fun x => add_instant_events arv t1 md1, sst1)
              | _ => RS_Bind (SchedStateUpdate M md1 t1 sst1) 
                       (fun y => OK _ (InitModelData, y))
              end) end.                 



Fixpoint Schedule (M: Model) (arv: Arrival_seq) (t: time) :
  RS (ModelFrame M) :=
  match t with
  | 0 => OK _ InitModelFrame  
  | S n => let RC := Schedule M arv n
           in match RC with
              | OK md sst =>
                


Definition SliceModelFrameUpdate (M: Model) (arv: Arrival_seq)
           (mf: ModelFrame M) : ModelFrame M := 
  let t := SchedTime M (sched_state M mf)
  in let bd := NextActBound M (sched_state M mf) 
  in let EA := event_act_pol (model_activation_pol M) bd 
     in MF M (intv_update_ModelData EA 
                                    arv t bd (model_data M mf))
           (sched_state M mf) (slice_time M mf + 1).

(**** the State Update takes place at the end, 
   after the Slice-long ModelFrame Update *)
Definition EndSliceModelFrame (M: Model) (arv: Arrival_seq)
           (mf: ModelFrame M) :
  RS (ModelFrame M) :=
  let mf1 := SliceModelFrameUpdate M arv mf
  in ModelFrameUpdateP M mf1.                                 

(**** Scheduler trace, associating an arrival sequence and a sequence
of model frames. Notice that InitModelFrame here works as end of the
empty slice (no job arriving at time t<0). The schedule in the output
state is determined by the arrivals in the current slice, and it is
executed in the next slice. Also notice: two possible ways to locate
temporally State Update: either A) End=StateUpdate, Start=End + 1; or
B) StateUpdate=End +1, Start=StateUpdate. here we use B, but in the
CertiKOS paper A seemed better to interface Prosa. *)
Inductive ModelFrameTrace (M: Model) (arv: Arrival_seq) :
  forall (mf: ModelFrame M), Type := 
| MFTraceF : ModelFrameTrace M arv (InitModelFrame M)
| MFTraceN : forall mf, ModelFrameTrace M arv mf ->
                      forall mf1, OK _ mf1 = EndSliceModelFrame M arv mf ->
                      ModelFrameTrace M arv mf1.                      








Definition GenInitModelFrame (M: Model) (sst: SchedState M) :
  ModelFrame M :=
     {| model_data := InitModelData ;
        sched_state := sst ;
        slice_time := 0 
      |}.                      

Definition InitModelFrame (M: Model) : ModelFrame M :=
  GenInitModelFrame M (InitSchedState M).



(* updates ModelData with t-time events *)
Definition unit_update_ModelData (EA: act_type -> bool)
           (arv: Arrival_seq) (t: time)
  (md: ModelData) : ModelData :=
  match md with
  | MD js rs cs => let act := act_in arv t
    in if EA act then md else                                
      MD (jobs_in arv t :: js) (res_int_in arv t :: rs)
         (act :: cs) end.

(* updates ModelData with d-interval events *)
Fixpoint intv_update_ModelData (EA: act_type -> bool)
         (arv: Arrival_seq) (t d: time)
  (md0: ModelData) : ModelData := 
  match d with
  | 0 => md0
  | S n => intv_update_ModelData EA arv t n
                                 (unit_update_ModelData EA arv (t + n) md0)
                                 end.
           

(******** State Update ************************************************)
(*
Definition SchedStateUpdate_main (M: Model)
           (md: ModelData) (sst: SchedState M) :
     RS1 (SchedState M) :=
  let t := SchedTime M sst               
  in let d := NextAct M sst
  in let nt := t + d
  in SchedStateUpdate M md nt sst.                       
*)
(*  in match (M, md) with
  | (MM le te re ar ac sp lp mp, MD jobs reqs acts) =>         
         let rs := map fst re
         in SchedStateUpdate (task_pol sp) (job_pol sp)
                          lp (arch_core_list ar)
                          rs nt jobs reqs acts sst end.                
*)

Section ModelUpdate.

Variable SSTUpdate : forall M: Model, ModelData -> time -> SM0 M. 

Definition ModelFrameUpdateP (M: Model) (F: ModelFrame M) :
         RS (ModelFrame M) :=
  match F with
  | MF _ md sst d =>
    match M with
    | MM le te re ar ac sp lp mp al =>   
      let nscs := SSTUpdate M md d sst 
      in match nscs with
         | OK _ (_, scs) => OK _ (MF M (MD nil nil nil) scs 0) 
         | _ => Error _ None
      end end end.




  (*   (time * arv_type * compl_type * entry_type * exit_type) :=  *)


Definition discr_event (l: Event) :
   (xs: arv_type * compl_type * entry_type * exit_type) :
  list (job_id * Job) * list LEvent * list AEvent :=
  match xs with
  | (xs1, xs2, xs3) =>    
    match l with
    | AE t ae => (xs1, xs2, ae :: xs3)              
    | LE t le => (xs1, le :: xs2, xs3)          
    | JA t c i j => ((i, J3 t c j) :: xs1, xs2, xs3) end end.      

(* partition the list of the incoming events *)
Definition part_events (ls: list Event) :
  list (job_id * Job) * list LEvent * list AEvent :=
  fold_right discr_event (nil, nil, nil) ls.

(* partition the events arriving at a given time *)
Definition timed_event_partition (arv: Arrival_seq) (t: time) :
  arv_type * larv_type * act_type :=
  let pp := part_events (arv t) in
  match pp with
  | (pp1, pp2, pp3) =>   
    ((t, pp1), (t, pp2), (t, pp3)) end.


(*** MODEL DATA *)

(* job arrivals at time t *)
Definition jobs_in (arv: Arrival_seq) (t: time) : arv_type :=
  fst (fst (timed_event_partition arv t)).

(* incoming lock events at time t *)
Definition res_int_in  (arv: Arrival_seq) (t: time) : larv_type :=
  snd (fst (timed_event_partition arv t)).

(* incoming activation-relevant events at t *)
Definition act_in  (arv: Arrival_seq) (t: time) : act_type :=
  snd (timed_event_partition arv t).

(* updates ModelData with t-time events *)
Definition unit_update_ModelData (EA: act_type -> bool)
           (arv: Arrival_seq) (t: time)
  (md: ModelData) : ModelData :=
  match md with
  | MD js rs cs => let act := act_in arv t
    in if EA act then md else                                
      MD (jobs_in arv t :: js) (res_int_in arv t :: rs)
         (act :: cs) end.

(* updates ModelData with d-interval events *)
Fixpoint intv_update_ModelData (EA: act_type -> bool)
         (arv: Arrival_seq) (t d: time)
  (md0: ModelData) : ModelData := 
  match d with
  | 0 => md0
  | S n => intv_update_ModelData EA arv t n
                                 (unit_update_ModelData EA arv (t + n) md0)
                                 end.
           

(******** State Update ************************************************)
(*
Definition SchedStateUpdate_main (M: Model)
           (md: ModelData) (sst: SchedState M) :
     RS1 (SchedState M) :=
  let t := SchedTime M sst               
  in let d := NextAct M sst
  in let nt := t + d
  in SchedStateUpdate M md nt sst.                       
*)
(*  in match (M, md) with
  | (MM le te re ar ac sp lp mp, MD jobs reqs acts) =>         
         let rs := map fst re
         in SchedStateUpdate (task_pol sp) (job_pol sp)
                          lp (arch_core_list ar)
                          rs nt jobs reqs acts sst end.                
*)

Section ModelUpdate.

Variable SSTUpdate : forall M: Model, ModelData -> time -> SM0 M. 

Definition ModelFrameUpdateP (M: Model) (F: ModelFrame M) :
         RS (ModelFrame M) :=
  match F with
  | MF _ md sst d =>
    match M with
    | MM le te re ar ac sp lp mp al =>   
      let nscs := SSTUpdate M md d sst 
      in match nscs with
         | OK _ (_, scs) => OK _ (MF M (MD nil nil nil) scs 0) 
         | _ => Error _ None
      end end end.


(*** Initialisation *************************************************)

Definition init_Task_info (tsk: Task) : Task_info :=
  TKI tsk nil (fun _ => None) (fun _ => None).

Definition init_Core_info (f: core_id -> cluster_id) (c: core_id) :
  Core_info := CFI (f c) 1 (TJI None None) 0.

Definition init_Res_info (r: Resource) : Res_info := RFI r None nil.

Definition init_Cluster_info (c: Cluster) : Cluster_info :=
  CLS c nil None. 

Definition InitCoreEnv (M: Model) := map (fun x =>
         (x, init_Core_info (model_core2cluster M) x)) (model_core_list M).

Definition InitTimeMod (M: Model) : TimeMod :=
  TMM 0 0 (act_bound_pol (model_activation_pol M) (InitCoreEnv M) nil 0).

Definition PreInitSchedState (M: Model) : SchedState M :=
  {| task_env := mapE init_Task_info (model_task_env M) ;
     job_env := nil ;
     core_env := InitCoreEnv M ;
     res_env := mapE init_Res_info (model_resource_env M) ;
     cluster_env := mapE init_Cluster_info (model_cluster_env M) ;
     time_mod := InitTimeMod M |}.

Definition InitModelData : ModelData := MD nil nil nil.

Variable MODEL_init : forall M: Model, SchedState M -> SchedState M.

Definition InitSchedState (M: Model) : SchedState M :=
  MODEL_init M (PreInitSchedState M).

Definition GenInitModelFrame (M: Model) (sst: SchedState M) :
  ModelFrame M :=
     {| model_data := InitModelData ;
        sched_state := sst ;
        slice_time := 0 
      |}.                      

Definition InitModelFrame (M: Model) : ModelFrame M :=
  GenInitModelFrame M (InitSchedState M).

(**** Traces **********************************************************)
(*** Model Frame Traces **)

Definition SliceModelFrameUpdate (M: Model) (arv: Arrival_seq)
           (mf: ModelFrame M) : ModelFrame M := 
  let t := SchedTime M (sched_state M mf)
  in let bd := NextActBound M (sched_state M mf) 
  in let EA := event_act_pol (model_activation_pol M) bd 
     in MF M (intv_update_ModelData EA 
                                    arv t bd (model_data M mf))
           (sched_state M mf) (slice_time M mf + 1).

(**** the State Update takes place at the end, 
   after the Slice-long ModelFrame Update *)
Definition EndSliceModelFrame (M: Model) (arv: Arrival_seq)
           (mf: ModelFrame M) :
  RS (ModelFrame M) :=
  let mf1 := SliceModelFrameUpdate M arv mf
  in ModelFrameUpdateP M mf1.                                 

(**** Scheduler trace, associating an arrival sequence and a sequence
of model frames. Notice that InitModelFrame here works as end of the
empty slice (no job arriving at time t<0). The schedule in the output
state is determined by the arrivals in the current slice, and it is
executed in the next slice. Also notice: two possible ways to locate
temporally State Update: either A) End=StateUpdate, Start=End + 1; or
B) StateUpdate=End +1, Start=StateUpdate. here we use B, but in the
CertiKOS paper A seemed better to interface Prosa. *)
Inductive ModelFrameTrace (M: Model) (arv: Arrival_seq) :
  forall (mf: ModelFrame M), Type := 
| MFTraceF : ModelFrameTrace M arv (InitModelFrame M)
| MFTraceN : forall mf, ModelFrameTrace M arv mf ->
                      forall mf1, OK _ mf1 = EndSliceModelFrame M arv mf ->
                      ModelFrameTrace M arv mf1.                      


(*******************)

(**** the State Update takes place at the start, 
   before the Slice-long ModelFrame Update *)
Definition StartSliceModelFrame (M: Model) (arv: Arrival_seq)
           (mf: ModelFrame M) :
  RS (ModelFrame M) :=
  let pmf1 := ModelFrameUpdateP M mf            
  in match pmf1 with
     | OK _ mf1 => OK _ (SliceModelFrameUpdate M arv mf1)
     | _ => ErrorN end.                                      

Definition SliceModelFrameUpdateS (M: Model) (arv: Arrival_seq)
           (pmf: RS (ModelFrame M)) : RS (ModelFrame M) :=
  match pmf with
  | Error _ _ => ErrorN
  | OK _ mf => OK _ (SliceModelFrameUpdate M arv mf) end.

(**** Scheduler trace, associating an arrival sequence and a sequence
of model frames. Notice that since InitModelFrame has empty data, it
either corresponds to the start of a slice, or to the end of an empty
slice. For the slice to be empty, though, we need to assume that there
are no jobs coming at 0. The schedule in the output state is
determined by the arrivals in the previous slice, and it is executed
in the current slice. *)
Inductive ModelFrameTraceS (M: Model) (arv: Arrival_seq) :
  forall (mf: ModelFrame M), Type := 
| MFTraceSF : ModelFrameTraceS M arv (InitModelFrame M)
| MFTraceSN : forall mf, ModelFrameTraceS M arv mf ->
                      forall mf1, OK _ mf1 = StartSliceModelFrame M arv mf ->
                      ModelFrameTraceS M arv mf1.                      


(*** Slice Traces **)

Record SliceP (M: Model) (arv: Arrival_seq) : Type :=
  SL { slice_start : ModelFrame M ;
       slice_end : ModelFrame M :=
         SliceModelFrameUpdate M arv slice_start ;
       slice_complete : RS (ModelFrame M) :=
         EndSliceModelFrame M arv slice_start ;

       slice_ok : bool := match slice_complete with
                          | OK _ _ => true
                          | _ => false end ;
       slice_sched_state : SchedState M := sched_state M slice_start ;
       slice_model_data : ModelData :=
         model_data M slice_end ;         
       
       slice_start_time : time := SchedTime M slice_sched_state ;
       slice_length : time := slice_time M slice_end ;
       
       slice_end_time : time := slice_start_time + slice_length ;
       
       slice_end_sched_state : RS (SchedState M) :=
         match slice_complete with
         | OK _ s => OK _ (sched_state M s)
         | _ => ErrorN end ;
      }.


Definition InitSlice (M: Model) (arv: Arrival_seq) : SliceP M arv :=
  {| slice_start := InitModelFrame M |}.

(* Scheduler trace, associating an arrival sequence and a sequence of
slices *)
Inductive SliceTraceP (M: Model) (arv: Arrival_seq) :
  list (SliceP M arv) -> Prop :=
| SliceTraceNil : SliceTraceP M arv [InitSlice M arv]
| SliceTraceCons : forall sl1 sl2 sls0 sls1 sls2 s,
    SliceTraceP M arv sls1 ->
    sls1 = sls0 ++ [sl1] -> sls2 = sls1 ++ [sl2] ->
    OK _ s = slice_complete M arv sl1 ->
    s = slice_start M arv sl2 ->
    SliceTraceP M arv sls2.


(***********************)

Record SliceS (M: Model) (arv: Arrival_seq) : Type :=
  SLS { slice_startS : ModelFrame M ;
       slice_initS : RS (ModelFrame M) :=
         StartSliceModelFrame M arv slice_startS ;
       slice_endS : RS (ModelFrame M) :=
         SliceModelFrameUpdateS M arv slice_initS ;

       slice_okS : bool := match slice_endS with
                          | OK _ _ => true
                          | _ => false end ;
       slice_sched_stateS : RS (SchedState M) :=
         Lift (sched_state M) slice_endS ;
       slice_model_dataS : RS ModelData :=
         Lift (model_data M) slice_endS ;         
       
       slice_start_timeS : RS time :=
         Lift (SchedTime M) slice_sched_stateS ;
       slice_lengthS : RS time :=
         Lift (slice_time M) slice_endS ;
       
       slice_end_timeS : RS time :=
         match (slice_start_timeS, slice_lengthS) with
         | (OK _ x1, OK _ x2) => OK _ (x1 + x2)
         | _ => ErrorN end ;
       
       slice_start_sched_stateS : SchedState M :=
         sched_state M slice_startS ;
      }.

Definition InitSliceS (M: Model) (arv: Arrival_seq) : SliceS M arv :=
  {| slice_startS := InitModelFrame M |}.

(* Scheduler trace, associating an arrival sequence and a sequence of
slices *)
Inductive SliceTraceS (M: Model) (arv: Arrival_seq) :
  list (SliceS M arv) -> Prop :=
| SliceTraceNilS : SliceTraceS M arv [InitSliceS M arv]
| SliceTraceConsS : forall sl1 sl2 sls0 sls1 sls2 s,
    SliceTraceS M arv sls1 ->
    sls1 = sls0 ++ [sl1] -> sls2 = sls1 ++ [sl2] ->
    OK _ s = slice_endS M arv sl1 ->
    s = slice_startS M arv sl2 ->
    SliceTraceS M arv sls2.


(************************************************************************)

Definition ModelTime_aux (M: Model) (x: RS (ModelFrame M)) : time :=
  match x with
  | OK _ y => ModelTime M y
  | _ => 0
  end.         

Fixpoint end_seq_time (M: Model) (arv: Arrival_seq)
         (sls: list (SliceP M arv)) : time :=
  match sls with
  | nil => 0
  | [x] => ModelTime_aux M (slice_complete M arv x)
  | _ :: xs => end_seq_time M arv xs end.



(*********************************************************************)
(*** NOT USED ********************************************************)

Fixpoint function_slice {A} (f: nat -> A) (t d: nat) : list A :=
    match d with
    | 0 => nil
    | S n => (f n) :: function_slice f t n
    end.               

(* updates with reversed list *)
Definition unit_update_RModelData (arv: Arrival_seq) (t: time)
  (md: ModelData) : ModelData :=
  match md with
  | MD js rs cs =>   
    MD (js ++ [jobs_in arv t]) (rs ++ [res_int_in arv t])
       (cs ++ [act_in arv t]) end.

Definition SliceC (M: Model) (arv: Arrival_seq)
           (mf1 mf2: ModelFrame M) : Prop :=
   OK _ mf2 = EndSliceModelFrame M arv mf1.

End ModelUpdate.


(*
(* jobs arrived at t are queued at t+1.  Each slice starts (and ends)
   with a scheduler activation. The start state of a slice
   coincides with the end state of the previous slice (or with the
   initial state). The end state of the slice is 'completed' by
   updating the scheduler and emptying the arrival queues. Notice that
   if the slice starts at t0 and ends at time t+1, the scheduler
   activated at t+1 adds all the jobs arrived in the closed interval
   [t0, t]. *)
Inductive BuildSlice (arv: Arrival_seq) :
  forall (n: duration) (mf1 mf2: ModelFrame), Type :=
| StartState : forall t mf, t = mod_SchedTime mf ->
                            is_start_frame mf = true -> 
                            BuildSlice arv 0 mf mf
| InnerState : forall n t ls1 ls2 ls3 mf mf1 mf2,
    t = mod_SchedTime mf1 ->
    is_start_frame mf1 = false ->
    ls1 = jobs_in arv t ->
    ls2 = res_int_in arv t ->
    ls3 = act_in arv t ->
    mf2 = MF (t + 1) (NextAct mf1) (job_arrivals mf1 ++ [ls1])
             (res_int_arrivals mf1 ++ [ls2])
             (act_arrivals mf1 ++ [ls3]) (sched_state mf1) ->
    BuildSlice arv n mf mf1 ->
   BuildSlice arv (n + 1) mf mf2.



Inductive BuildSlice (arv: Arrival_seq) :
  forall (n: duration) (mf1 mf2: ModelFrame), Type :=
| StartState : forall t mf, t = mod_SchedTime mf ->
                            is_start_frame mf = true -> 
                            BuildSlice arv 0 mf mf
| InnerState : forall n t ls1 ls2 ls3 mf mf1 mf2,
    t = mod_SchedTime mf1 ->
    is_start_frame mf1 = false ->
    ls1 = jobs_in arv t ->
    ls2 = res_int_in arv t ->
    ls3 = act_in arv t ->
    mf2 = MF (t + 1) (NextAct mf1) (job_arrivals mf1 ++ [ls1])
             (res_int_arrivals mf1 ++ [ls2])
             (act_arrivals mf1 ++ [ls3]) (sched_state mf1) ->
    BuildSlice arv n mf mf1 ->
   BuildSlice arv (n + 1) mf mf2.

Variant CompleteSlice (M: Model) (arv: Arrival_seq) :
  forall (s0: ModelFrame) (s2: RS1 ModelFrame), Prop :=
  | Build : forall n (mf1 mf2: ModelFrame) (rf3: RS1 ModelFrame),
    BuildSlice arv n mf1 mf2 ->
    rf3 = ModelFrameUpdate M mf2 ->
    is_start_frame mf2 = true ->
    CompleteSlice M arv mf1 rf3.

Definition slice_end_time_aux (x: RS1 ModelFrame) : time :=
  match x with
  | OK _ _ _ y => ModelTime y
  | _ => 0 end.                        

Definition slice_lock_trace_aux (x: RS1 ModelFrame) : larvs_type :=
  match x with
  | OK _ _ _ y => res_int_arrivals y
  | _ => nil end.
  
Record Slice (M: Model) (arv: Arrival_seq) : Type :=
  SL { slice_start : ModelFrame ;
       slice_end : RS1 ModelFrame ;
       slice : CompleteSlice M arv slice_start slice_end ;

       slice_ok : bool := match slice_end with
                          | OK _ _ _ _ => true
                          | _ => false end ;                
       slice_start_time : time := ModelTime slice_start ;
       slice_end_time : time := slice_end_time_aux slice_end ;
       slice_job_trace : arvs_type := job_arrivals slice_start ;
       slice_lock_trace : larvs_type :=
         slice_lock_trace_aux slice_end ;
       slice_sched_state : SchedState := sched_state slice_start ;
       slice_end_sched_state : RS1 SchedState :=
         match slice_end with
         | OK _ _ _ s => OK1 (sched_state s)
         | _ => Error1 end ;
      }.

Inductive SliceSeq0 (M: Model) (arv: Arrival_seq) :
  list (Slice M arv) -> Prop :=
| SliceSeqNil0 : forall sl, SliceSeq0 M arv [sl]
| SliceSeqCons0 : forall sl1 sl2 sls0 sls1 sls2 s,
    SliceSeq0 M arv sls1 ->
    sls1 = sls0 ++ [sl1] ->
    sls2 = sls1 ++ [sl2] ->
    OK1 s = slice_end M arv sl1 ->
    s = slice_start M arv sl2 ->
    SliceSeq0 M arv sls2.

(** Initialisation ****************************************************)

Definition init_Task_info (tsk: Task) : Task_info :=
  TKI tsk nil (fun _ => None) (fun _ => None).

Definition init_Core_info (f: core_id -> cluster_id) (c: core_id) :
  Core_info := CFI (f c) 1 (TJI None None) 0.

Definition init_Res_info (r: Resource) : Res_info := RFI r None nil.

Definition init_Cluster_info (c: Cluster) : Cluster_info :=
  CLS c nil None. 

Definition InitSchedState (M: Model) : SchedState :=
  {| job_env := nil ;
     task_env := mapE init_Task_info (model_task_env M) ;
     core_env := map (fun x =>
         (x, init_Core_info (model_core2cluster M) x)) (model_core_list M) ;
     res_env := mapE init_Res_info (model_resource_env M) ;
     cluster_env := mapE init_Cluster_info (model_cluster_env M) ;
     SchedTime := 0 ;
     LastSlice := 0 ;
     model := M ; |}.

Definition GenInitModelFrame (M: Model) (sst: SchedState) :
  ModelFrame :=
  let tm := SchedTime sst
  in {| ModelTime := tm ;
        NextAct := tm ;
        job_arrivals := nil ;
        res_int_arrivals := nil ;
        act_arrivals := nil ;
        sched_state := MODEL_init_task_policy (InitSchedState M) ; |}.

Definition InitModelFrame (M: Model) : ModelFrame :=
  GenInitModelFrame M (InitSchedState M).

Definition InitBuildSlice (M: Model) (arv: Arrival_seq) :
  BuildSlice arv 0 (InitModelFrame M) (InitModelFrame M) :=
  let mf := InitModelFrame M
  in let sst := sched_state mf
  in StartState arv (ModelTime mf) mf eq_refl eq_refl.

Definition InitCompleteSlice (M: Model) (arv: Arrival_seq) :
  CompleteSlice M arv (InitModelFrame M)
                (ModelFrameUpdate M (InitModelFrame M)) :=
  let mf := InitModelFrame M
  in let mf1 := ModelFrameUpdate M mf
  in Build M arv 0 mf mf mf1 (InitBuildSlice M arv) eq_refl eq_refl.      

Definition InitSlice (M: Model) (arv: Arrival_seq) :
  Slice M arv := {|
    slice_start := InitModelFrame M ;
    slice_end := ModelFrameUpdate M (InitModelFrame M) ;
    slice := InitCompleteSlice M arv ; |}.


(************************************************************************)

Inductive SliceSeq (M: Model) (arv: Arrival_seq) :
  list (Slice M arv) -> Prop :=
| SliceSeqNil : SliceSeq M arv [InitSlice M arv]
| SliceSeqCons : forall sl1 sl2 sls0 sls1 sls2 s,
    SliceSeq M arv sls1 ->
    sls1 = sls0 ++ [sl1] -> sls2 = sls1 ++ [sl2] ->
    OK1 s = slice_end M arv sl1 ->
    s = slice_start M arv sl2 ->
    SliceSeq M arv sls2.

(************************************************************************)

Definition ModelTime_aux (x: RS1 ModelFrame) : time :=
  match x with
  | OK _ _ _ y => ModelTime y
  | _ => 0
  end.         

Fixpoint end_seq_time (M: Model) (arv: Arrival_seq)
         (sls: list (Slice M arv)) : time :=
  match sls with
  | nil => 0
  | [x] => ModelTime_aux (slice_end M arv x)
  | _ :: xs => end_seq_time M arv xs end.


(*
(* the scheduler is activated at time t *)
Definition QI_in : Arrival_seq -> time -> Prop :=
  fun arv t => In (QI t) (arv t).
*)
(*
(* the scheduler is not activated at time t *)
Definition no_QI_in : Arrival_seq -> time -> Prop :=
  fun arv t => not (QI_in arv t).
*)

(*
Lemma QI_in_simpl (M: Model) (arv: Arrival_seq) :
  QI_in arv 0 -> QI_in arv (ModelTime (InitModelFrame M)).
  simpl; auto.  Qed.
*)
*)


*)
