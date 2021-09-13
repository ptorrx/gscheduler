Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Require Import utils_BaseAux2.
Require Import utils_EnvAux2.
Require Import input_ArrivalData2.
Require Import model_DataStruct2.
Require Import model_Policies2.
Require Import lib_DataLib2.
(*
Require Import AuxLib.
Require Import ArrivalData.
Require Import DataStruct.
Require Import DataLib.
Require Import State.
Require Import SchedAuxLib.
*)

Import ListNotations.

(* from SchedAuxLib *)

Open Scope nat_scope.

Definition init_job_entry_base IM (P: SchedPolicies) (*tenv: TEnv Task *)
           (t: time) 
           (x: job_id) (j: AJob) : (job_id * Job_info) :=
  let TS := ITasks IM in
  let A := IArch IM in
  let ti := job_task TS x in
  let c := arrival_core j in
  let tj := (j, t) in
  let l := A_core2cluster A c in
  let a := job_affinity P IM tj ti l None in
  let B := job_budget P IM tj ti l in
  let tm := TJ_info t (0, None) 0 in
  let N1 := task_NP_bias TS ti in
(*  let N2 := task_suspend_bias TS ti in *)
(*  let fbf := match P with
             | RR bdg => bdg
             | _ => fun _ _ => None end in              
  let fb := fbf ti (h c) in  
*)
(*  in match (findE tenv tid) with
     | None => Error _ None  
     | Some tsk => OK _
*)
                (x, J_info tj (*FJ t (t + task_deadline tsk) (task_cost tsk)) *)
                           l
                           a
                           (SJ_info 0 None N1)
 (*               (LJ_info None nil nil nil) *)
                           tm
                           LPPS_none).
                         (*  (None, None)). *)

Definition init_job_entry IM (P: SchedPolicies)       
           (t: time) 
           (x: job_id * AJob) : (job_id * Job_info) :=
  init_job_entry_base IM P t (fst x) (snd x).

(* Updates the job environment, adding the new arrivals *)
Definition update_jenv_with_new_job IM (P: SchedPolicies)      
           (t: time)
           (x: job_id * AJob) (jenv: Job_envs) : RS Job_envs :=
  let w := init_job_entry IM P t x
  in let j := fst w
  in if InList (present_jobs jenv) j then Error _ None else                 
     JE_add_new (fst w) (snd w) jenv.                        

(* Updates the job environment, adding the new arrivals *)
Definition update_jenv_with_new_jobs IM (P: SchedPolicies) 
           (tm: TimeMod) 
           (arvs: arvs_type) (jenv: Job_envs) : RS Job_envs :=
(*  let arvs1 := concat (map snd arvs) in *)
  fold_rightRS (update_jenv_with_new_job IM P (TM_time tm))
                  jenv arvs. 


(**********************************************************************)

(*** GENERIC SCHEDULING OPERATIONS *)
(*
Definition JEnv_complete_Old (env: Job_envs) (j: job_id) : option bool :=
(*  let fenv := Full_info_map (ST_tenv sst) (ST_jenv sst) *)
  option_Bind (Job_info_map env j) (fun x => Ret (supp_completed x)).
*)
(*
Definition LJEnv_blocked (env: JEnv Lock_info) (j: job_id) : option bool :=
  option_Bind (findE env j) (fun x => match (LJ_reqs x) with
                                          | None => Ret false      
                                          | Some (nil, _) => Ret false
                                          | _ => Ret true end).

Definition JEnv_blocked (env: Job_envs) (j: job_id) : option bool :=
  let renv := JE_lock env                  
  in LJEnv_blocked renv j.
*)


(* job j is assigned to cluster l (either executing or not) *)
Definition JEnv_in_cluster (l: clus_id) (env: Job_envs) (j: job_id) :
  option bool :=
  let senv := JE_cluster env in
  option_Bind (findE senv j) (fun x => if T_eqb x l then Ret true else None).                  
(* the job is on the core, nominally executing. It may be either
   receiving service, requesting (includes np-blocked) or
   task-blocked. In the latter case, it is just waiting for
   preemption. In case it is requesting, it is waiting either for
   resource allocation or preemption. *)
Definition on_core_jobs (cenv: CEnv (option (job_id * time))) :
  list job_id := map fst (mapP snd cenv).

Definition on_core (cenv: CEnv (option (job_id * time))) (j: job_id) :
  bool := InList (on_core_jobs cenv) j.

Fixpoint job_which_core (cenv: CEnv (option (job_id * time)))
         (j: job_id) : option core_id :=
  match cenv with
  | nil => None
  | c :: cs => let k := job_which_core cs j
    in match (snd c) with
       | Some (x, _) => if (T_eqb x j) then Some (fst c) else k
       | _ => k
       end end.         


Fixpoint task_which_cores TS (cenv: CEnv (option (job_id * time)))
         (j: task_id) : list core_id :=
  match cenv with
  | nil => nil
  | c :: cs => let k := task_which_cores TS cs j
    in match (snd c) with
       | Some (x, _) => if (T_eqb (job_task TS x) j)
                        then (fst c) :: k else k
       | _ => k 
       end end.         


Definition job_pinned_to_core (res: Res_envs) 
           (jenv: Job_envs)
           (cenv: CEnv (option (job_id * time))) (j: job_id) :
  option core_id :=
  option_Bind (spinning_weakly_blocked res jenv j) 
  (fun x => if x then (job_which_core cenv j) else None).
     

(**********************************************************************)
(*
Definition task_zero_used_budget (lenv: LEnv (task_id -> duration))
        (l: clus_id) (j: task_id) : bool :=
  match findE lenv l with
  | None => false
  | Some f => T_eqb (f j) 0 end.          
*)

Definition job_zero_TJ_used_budget_W (env: JEnv duration)
        (j: job_id) : bool :=
  match findE env j with
  | None => false
  | Some x => T_eqb x 0 end.

Definition job_zero_TJ_used_budget_WP (env: JEnv duration)
           (j: job_id) : option bool :=
  option_Bind (findE env j) (fun y => Some (T_eqb y 0)).

(*********************************************************************)

(* a job has 0 remaining budget only if the full budget is defined *)
Definition zero_rem_budget
           (used_b: duration) (full_b: option duration) : option bool :=
      match full_b with 
      | None => Some false
      | Some y => Some (leb y used_b) end.

(*
Definition task_zero_rem_budget
           (lenv: LEnv (task_id -> duration))   
           (tenv: TEnv (clus_id -> option duration))   
         (l: clus_id) (t: task_id) : option bool :=
  match (findE lenv l, findE tenv t) with                 
  | (Some f1, Some f2) => zero_rem_budget (f1 t) (f2 l)
  | _ => None                                        
  end. 
*)
(*
Definition core_budget (cenv: Core_envs) (j: job_id) : option duration :=
  match job_which_core (CE_job cenv) j with
                          | None => Some 0   (* job not running *)  
                          | Some c => findE (CE_budget cenv) c end.
*)
(*
Definition job_zero_rem_budget_base
        (usd_env: JEnv (duration * option duration))
        (fll_env: JEnv (option duration))
        (j: job_id) : option bool :=
  match (findE usd_env j, findE fll_env j) with
  | (Some (x1, x3), Some x2) => zero_rem_budget (x1 + x3)%nat x2
  | _ => None end.
*)

Definition job_zero_rem_budget
        (env: Job_envs)  
        (FllBdg: job_id -> Job_info -> option nat)
        (cur_t: time)
        (j: job_id) : option bool :=
  match (Job_info_map env j) with
  | Some v =>
    let ub := TJ_budget v
    in match (snd ub) with
       | Some x => zero_rem_budget (fst ub + (cur_t - x))%nat (FllBdg j v)
       | _ => Some false   (* job already preempted *)
       end            
  | _ => None   (* error *)
  end.


(*
Definition job_zero_rem_budgetP_base (env: Job_info)
        (FllBdg: job_id -> Job_info -> option nat)
        (j: job_id) : option bool :=
  match (Job_info_map env j) with
  | None => false
  | Some v =>             
    match (FllBdg j v) with
(*  match (findE (SJE_budget (JE_sched env)) j) with *)
    | None => false
    | Some _ => job_zero_budget_W (TJE_budget (JE_time env)) j end end.         
  
  match (findE senv j, findE tenv j) with
  | (Some x1, Some x2) => match x2 with
                          | None => Some false
                          | Some y => Some (leb y x1) end               
  | _ => None end.

Definition job_zero_rem_budgetP (senv: JEnv duration)
        (tenv: JEnv (option duration))
        (j: job_id) : option bool :=
  match (findE senv j, findE tenv j) with
  | (Some x1, Some x2) => match x2 with
                          | None => Some false
                          | Some y => Some (leb y x1) end               
  | _ => None end.

*)


(*
    match x with
              | None => false
              | Some x => T_eqb x 0 end end.           
*)

(*
Definition job_zero_used_budget (env: Job_envs)
           (FllBdg: job_id -> Job_info -> option nat)
           (j: job_id) : bool :=
  match (Job_info_map env j) with
  | None => false
  | Some v =>             
    match (FllBdg j v) with
(*  match (findE (SJE_budget (JE_sched env)) j) with *)
    | None => false
    | Some _ => job_zero_budget_W (TJE_budget (JE_time env)) j end end.                   
Definition job_zero_budget_P (env: Job_envs)
           (FllBdg: job_id -> Job_info -> option nat)
           (j: job_id) : option bool :=
  match (Job_info_map env j) with
  | None => None
  | Some v =>             
    match (FllBdg j v) with
(*  match (findE (SJE_budget (JE_sched env)) j) with *)
    | None => None
    | Some _ => job_zero_budget_WP (TJE_budget (JE_time env)) j end end.        *)           

(*
Definition zero_budget_tasks IM
           (lenv: LEnv (task_id -> duration))   
           (tenv: TEnv (clus_id -> option duration))  
           (l: clus_id) : list task_id :=
  filterP (task_zero_rem_budget lenv tenv l) (present_tasks IM).
*)

Definition zero_budget_jobs (env: Job_envs) (t: time)
           (FllBdg: job_id -> Job_info -> option nat) : list job_id :=
  filterP (job_zero_rem_budget env FllBdg t) (present_jobs env).

Definition in_cluster_jobs (l: clus_id) (env: Job_envs) : list job_id :=
  filterP (JEnv_in_cluster l env) (present_jobs env).

(* should be: waiting jobs, or requesting jobs *)
Definition requesting_jobs (jrenv: list ReqInfo) (env: Job_envs) :
  list job_id :=
  filter (requesting jrenv) (present_jobs env).

Definition weakly_blocked_jobs (jrenv1: list ReqInfo)
           (jrenv2: list LockInfo) (env: Job_envs) :
  list job_id :=
  filter (weakly_blocked jrenv1 jrenv2) (present_jobs env).

Definition strongly_blocked_jobs IM 
           (renv: Res_envs) (env: Job_envs) (tenv: Task_env) :
  list job_id :=
  filterP (strongly_blocked IM renv tenv env) (present_jobs env).

Definition non_preemptible_jobs IM 
           (renv: Res_envs) (env: Job_envs) (tenv: Task_env) :
  list job_id :=
  filterP (non_preemptible IM renv tenv env) (present_jobs env).

(*
Definition blocked_to_suspend_jobs IM 
           (renv: Res_envs) (env: Job_envs) (tenv: Task_envs) :
  list job_id :=
  filterP (strongly_blocked_to_suspend IM renv tenv env) (present_jobs env).

Definition blocked_to_preempt_jobs IM 
           (renv: Res_envs) (env: Job_envs) (tenv: Task_envs) :
  list job_id :=
  filterP (strongly_blocked_to_preempt IM renv tenv env) (present_jobs env).
*)


Definition runnable_on_core_jobs IM
           (jaff: Job_info -> aff_id)
           (tenv: Task_env) (lenv: Clus_envs)
           (jenv: Job_envs)
           (c: core_id) : list job_id :=
  filterP (runnable_on_core IM jaff lenv jenv c) (present_jobs jenv).
  
Definition job_runnable_on_cores IM
           (jaff: Job_info -> aff_id)
           (tenv: Task_env) (lenv: Clus_envs)
           (jenv: Job_envs)
           (j: job_id) : list core_id :=
  filterP (fun c => runnable_on_core IM jaff lenv jenv c j)
          (present_cores IM).
  
Definition non_preemptible_cores (IM: ImmS) 
           (renv: Res_envs) (env: Job_envs) (tenv: Task_env)
           (cenv: Core_env) : list core_id :=
  let js := non_preemptible_jobs IM renv env tenv
  in unoptL (map (job_which_core cenv) js).
  
Definition preemptible_cores IM 
           (renv: Res_envs) (env: Job_envs) (tenv: Task_env)
           (cenv: Core_env) : list core_id :=
  let ls := non_preemptible_cores IM renv env tenv cenv 
  in filter (fun x => negb (InList ls x)) (present_cores IM). 

Definition zero_budget_cores
           (FllBdg: job_id -> Job_info -> option nat) (t: time)
           (env: Job_envs) (cenv: Core_env) : list core_id :=
  let js := zero_budget_jobs env t FllBdg
  in unoptL (map (job_which_core cenv) js).

Definition no_more_runnable_on_core IM (* tm: TimeMod *)
           (jaff: job_id -> Job_info -> aff_id)
           (lenv: Clus_envs)
           (jenv: Job_envs) (cenv: Core_env) 
           (j: job_id) : option bool :=
     match job_which_core cenv j with
     | Some c => not_runnable_on_core IM (jaff j) lenv jenv c j
     | _ => None end.                                 

Definition flatten_false {A} (b: A -> option bool) : A -> bool :=
  fun a => match b a with
           | Some x => x | _ => false end.  


(* RR preempting condition (null remaining budget); strong preemption
-> back to the ready queue *)
Definition RR_preempt_cond
           (FllBdg: job_id -> Job_info -> option nat) (tm: TimeMod)
           (env: Job_envs) (j: job_id) : option bool :=
  let tenv := JE_time env
  in let benv := TJE_budget tenv
  in job_zero_rem_budget env FllBdg (TM_time tm) j.



(*
  option_Bind (findE renv j) (fun x => match (LJ_reqs x) with
                                          | None => Ret false      
                                          | Some (nil, _) => Ret false
                                          | _ => Ret true end).
*)
(*
Definition SST_strongly_blocked (sst: State) (j: job_id) : option bool :=
  let je := ST_jenv sst
  in let te := ST_tenv sst
  in let re := ST_renv sst
  in let fenv := Full_info_map te je
     in option_Bind (fenv j) (fun x => Ret (strongly_blocked re x)).
*)

(*
           (te: Task_envs)
           (re: Res_envs) (je: Job_envs) (j: job_id) : option bool :=
  let fenv := Full_info_map te je
  in option_Bind (fenv j) (fun x => Ret (strongly_blocked re x)).
*)
(*
Definition SST_complete (sst: State) (j: job_id) : option bool :=
  let fenv := Full_info_map (ST_tenv sst) (ST_jenv sst)
  in option_Bind (fenv j) (fun x => match x with FI a b =>
                          Ret (completed b (T_task a)) end).                          
Definition SST_blocked (sst: State) (j: job_id) : option bool :=
  let rr := ST_jenv sst
  in let renv := JE_lock rr                  
(*  in let renv := LJE_reqs xr  *)
  in option_Bind (findE renv j) (fun x => match (LJ_reqs x) with
                                          | None => Ret false      
                                          | Some (nil, _) => Ret false
                                          | _ => Ret true end).

Definition SST_strongly_blocked (sst: State) (j: job_id) : option bool :=
  let je := ST_jenv sst
  in let te := ST_tenv sst
  in let re := ST_renv sst
  in let fenv := Full_info_map te je
     in option_Bind (fenv j) (fun x => Ret (strongly_blocked re x)).
*)

(*********************************************************************)
(*
Definition cumul_service (jenv: JEnv duration)
           (cenv2: CEnv (option job_id)) (cenv3: CEnv duration)
           (j: job_id) : duration :=
  let old_srv := findE jenv j
  in match old_srv with
     | None => 0  (* error *)
     | Some x => let wc := job_which_core cenv2 j
                 in match wc with
                    | None => x  
                    | Some c => match (findE cenv3 c) with
                                | None => x  (* error *)
                                | Some ns => ns + x end end end.   

Definition core_service (cenv: Core_envs) (j: job_id) : option duration :=
  match job_which_core (CE_job cenv) j with
  | Some c => findE (CE_service cenv) c | _ => None end.
*)

Definition cumul_service (jenv: JEnv duration)
        (*   (cenv2: CEnv (option job_id)) (cenv3: CEnv duration)  *)
           (j: job_id) : duration :=
     match findE jenv j with
     | None => 0  (* error *)
     | Some x => x end.

Definition full_supp_pendingA IM 
           (j: job_id) (x: Job_info) : bool :=
    Nat.ltb (TJ_service x) (job_cost IM j).
(*
  match core_service cenv j with
  | Some s => Nat.ltb (rec_service x + s) (job_cost IM j)
  | _ => supp_pending IM j x end.
*)

Definition full_supp_pending IM (jenv: Job_envs)
           (j: job_id) : bool :=
  let cml := cumul_service (TJE_service (JE_time jenv)) j 
  in Nat.ltb cml (job_cost IM j). 
                         
Definition complete_jobs (ls: compls_type) (env: Job_envs) : list job_id :=
  filter (completed ls) (present_jobs env).

Definition dyn_weakly_completed IM (ls: compls_type)
           (env: Job_envs)
           (x: job_id) : bool :=
  orb (completed ls x) (negb (full_supp_pending IM env x)).   


(*********************************************************************)

Definition filter_complete (ls: compls_type) (env: Job_envs) : Job_envs :=
  JE_filter0 (fun _ => completed ls) env.

Definition filter_weakly_complete IM (ls: compls_type) (env: Job_envs) :
  Job_envs :=
  JE_filter0 (fun _ => weakly_completed IM ls env) env.

Definition filter_requesting (jrenv: list ReqInfo) (env: Job_envs) :
  Job_envs := JE_filter0 (fun _ => requesting jrenv) env.

Definition filter_weakly_blocked (jrenv1: list ReqInfo)
           (jrenv2: list LockInfo) (je: Job_envs) : Job_envs :=
  JE_filter0 (fun _ => weakly_blocked jrenv1 jrenv2) je.

Definition filter_in_cluster (l: clus_id) (env: Job_envs) : Job_envs :=
  J_filterFP (JEnv_in_cluster l) env.

(**********************************************************************)

(* Job budget reset *)

(* RR preempting condition (null remaining budget); strong preemption
-> back to the ready queue *)
(*
Definition RR_preempt_cond
           (FllBdg: job_id -> Job_info -> option nat)
           (env: Job_envs) (cenv: Core_envs) (j: job_id) : option bool :=
  job_zero_rem_budget env cenv FllBdg j.

*)

(* USE IT INDEPENDENTLY OF PREEMPTION RR-style preemption: update
   enqueuing time, reset used budget to zero.  Notice that teh core
   budget is also set to Some 0. It will be reset to None only if and
   when the job is actually preempted (preemption is determined by the
   priority, not by the budget). *)
Definition enqueue_budget_reset
           (enqt: time) (j: job_id) 
           (env: Time_envs) : Time_envs := 
  match env with 
  | TJ_envs x1 x2 x3 =>
    TJ_envs (updateE j enqt x1) (updateE j (0, Some enqt) x2) x3
  end.                              

Definition fold_enqueue_budget_reset
           (FllBdg: job_id -> Job_info -> option nat)
           (tm: TimeMod)
           (env: Job_envs) : Time_envs :=
  let t := TM_time tm 
  in fold_right (enqueue_budget_reset t) (JE_time env)
             (zero_budget_jobs env t FllBdg). 

Definition JEnv_enqueue_budget_reset
           (FllBdg: job_id -> Job_info -> option nat)
           (tm: TimeMod)
           (env: Job_envs) : Job_envs :=
   JE_time_UD (fun _ => fold_enqueue_budget_reset FllBdg tm env) env.


(**********************************************************************)


Definition idle_core : Core_info := None. 

(* basic reschedule *)
Definition base_core_reschedule (j: option (job_id * time)) (c: core_id)
           (cenv: Core_env) : Core_env :=
  updateE c j cenv. 
                       
(* basic preempt *)
Definition base_core_preempt (c: core_id) (cenv: Core_env) : 
                                 Core_env :=
  base_core_reschedule None c cenv.                        

(*
(* returns budget; needed to update the cumulative used budget. 
   enqueing time does not change *)
Definition base_core_suspend (c: core_id) (cenv: Core_envs) : 
                                 Core_envs * time :=
  let cenv1 := CE_update c idle_core cenv 
  in let pt := option_default 0 (findE (CE_budget cenv) c)
  in (cenv1, pt).             

(* returns enq time (trivially); used budget is reset to zero *)
Definition base_core_reenqueue (t: time) (c: core_id) (cenv: Core_envs) : 
   Core_envs * time :=
  let cenv1 := CE_update c idle_core cenv in (cenv1, t).


(* returns budget *)
Definition base_core_suspend_schedule IM (j: job_id) (c: core_id)
           (cenv: Core_envs) : Core_envs * time :=
  let ncr := C_info (Some (job_task IM j)) (Some j) 0
  in let cenv1 := CE_update c ncr cenv 
  in let pt := option_default 0 (findE (CE_budget cenv) c)
  in (cenv1, pt).             

(* returns enq time *)
Definition base_core_reenqueue_schedule IM (t: time) (j: job_id) 
           (c: core_id) (cenv: Core_envs) : Core_envs * time :=
  let ncr := C_info (Some (job_task IM j)) (Some j) 0
  in let cenv1 := CE_update c ncr cenv in (cenv1, t).
*)

(*****)

(* suspension: update the cumulative used budget, reset the currently 
   used budget to None (as this is used for preemption) *)
Definition TJEnvs_bdg_preempt_update
           (j: job_id)
           (env: Time_envs) : Time_envs :=
  match env with 
  | TJ_envs x1 x2 x3 =>
    TJ_envs x1 (updateF j (fun x =>
                             (match (snd x) with
                              | Some y => ((fst x + y)%nat, None)
                              | _ => (fst x, None)   (* error? *)
                              end)) x2) x3
  end. 


(*
Definition gen_base_core_preempt IM (tm: TimeMod) (res: Res_envs) 
           (tenv: Task_envs) (jenv: Job_envs) (j: job_id)
           (c: core_id)
           (cenv: Core_envs) : Core_envs * time :=
  match (currentSchedInfoP IM jenv res tenv j) with         
     | Some x => match (CR_blockbeh x) with
                 | PreemptT => base_core_preempt (TM_time tm) cenv c
                 | SuspendT => base_core_suspend cenv c
*)                                                 





(* updates the core to idle, returns the udate and the core service *)
(*
Definition base_core_suspend (c: core_id) (cenv: Core_envs) : 
                                 option (Core_envs * time) :=
  let cenv1 := CE_update c idle_core cenv 
  in option_Bind (findE (CE_budget cenv) c) (fun t => Some (cenv1, t)).
*)

(* generic function, to preempt a job from the core environment 
  and update the job environment (according to g), when the condition f
  holds *)
(*
Definition gen_cond_preempt_and_update_OLD 
           (f: job_id -> option bool)  (* preemption condition *)
           (g: time -> job_id -> Time_envs -> Time_envs)
           (senv: job_id -> option Current_info)
                                              (* only needed for the budget *)
           (c: core_id) (env: Time_envs) (cenv: Core_envs) :
  RS (Time_envs * Core_envs) :=
  match (findE (CE_job cenv) c) with
  | None => Error _ None 
  | Some mi => match mi with
               | None => Ret (env, cenv)  (* core is idle *)
               | Some j => match (f j) with
                           | None => Error _ None  (* f should be boolean *) 
                           | Some b => if b 
                             then (match (senv j,
                                        Time_info_map env j) with  
                                | (Some si, Some ji) =>
                                let bdg := CR_budget si
                                in let pp := base_core_preemptM c cenv
                                in match pp with
                                     | None => Error _ None
                                     | Some (cenv1, srv) =>
                                       Ret (g srv j env, cenv1) end
                                | _ => Error _ None end) 
                             else Ret (env, cenv)       
                           end end end.
*)

(* h: CEnv update function (returns time value, 
      important in the case of budget);
   f: preemption condition;
   g: JEnv update function (either entq or bdg);
 *)
(*
Definition cond_preempt_and_update_OLD
           (h: core_id -> Core_envs -> Core_envs * time)
           (f: job_id -> option bool)  (* preemption condition *)
           (g: time -> job_id -> Time_envs -> Time_envs) (* update function *)
           (c: core_id) (env: Time_envs) (cenv: Core_envs) :
  RS (Time_envs * Core_envs) :=
  match (findE (CE_job cenv) c) with
  | None => Error _ None 
  | Some mi => match mi with
               | None => Ret (env, cenv)  (* core is idle *)
               | Some j => match (f j) with
                           | None => Error _ None  (* f should be boolean *) 
                           | Some b => if b 
                             then (match (Time_info_map env j) with  
                                | (Some ji) =>
                                   match h c cenv with
                                   | (cenv1, bdg) =>
                                         Ret (g bdg j env, cenv1) end
                                | _ => Error _ None end) 
                             else Ret (env, cenv)       
                           end end end.


Definition cond_preempt_schedule_and_update_OLD
           (h: job_id -> core_id -> Core_envs -> Core_envs * time)
           (f: job_id -> option bool)  (* preemption condition *)
           (g: time -> job_id -> Time_envs -> Time_envs) (* update function *)
           (j1: job_id) (c: core_id) (env: Time_envs) (cenv: Core_envs) :
  RS (Time_envs * Core_envs) :=
  cond_preempt_and_update_OLD (h j1) f g c env cenv.
*)

(**** NEW ********************************************)
(*
Definition preempt_aux
           (h: core_id -> Core_envs -> Core_envs * time) (* CE update *)
           (g: time -> job_id -> Time_envs -> Time_envs) (* JE update *)
           (env: Time_envs) (cenv: Core_envs) (j: job_id) (c: core_id) :
  RS (Time_envs * Core_envs) :=
    match (Time_info_map env j) with  
    | (Some ji) =>
      match h c cenv with
      | (cenv1, tm) => Ret (g tm j env, cenv1) end
      | _ => Error _ None end. 
  
Definition abs_cond_preempt_main_OLD
           (PS: job_id -> option bool) (* suspend tag *) 
           (h1 h2: core_id -> Core_envs -> Core_envs * time) (* CE update *)
           (g1 g2: time -> job_id -> Time_envs -> Time_envs) (* JE update *)
           (f: job_id -> bool)  (* preemption condition *)
           (c: core_id) (env: Time_envs) (cenv: Core_envs) :
  RS (Time_envs * Core_envs) :=
  match (findE (CE_job cenv) c) with
  | None => Error _ None 
  | Some mi => match mi with
               | None => Ret (env, cenv)  (* core is idle *)
               | Some j => if (f j) then
                 (match (PS j) with
                  | None => Error _ None  (* smth not OK *) 
                  | Some b => if b then preempt_aux h1 g1 env cenv j c
                              else preempt_aux h2 g2 env cenv j c end) 
                 else Ret (env, cenv) end end.  
*)

Definition cond_reschedule_main
(*           (h1 h2: core_id -> Core_envs -> Core_envs * time) (* CE update *)
           (g1 g2: time -> job_id -> Time_envs -> Time_envs) (* JE update *) *)
           (f: job_id -> bool)  (* preemption condition *)
           (pj: option (job_id * time)) (c: core_id)
           (env: Time_envs) (cenv: CEnv (option (job_id * time))) :
  RS (Time_envs * CEnv (option (job_id * time))) :=
  match (findE cenv c) with
  | None => Error _ None 
  | Some mi => match mi with
               | None => Ret (env, cenv)  (* core is idle *)
               | Some (j, _) =>
                 if (f j)
                 then Ret (TJEnvs_bdg_preempt_update j env, updateE c pj cenv)
                 else Ret (env, cenv) end end.                

Definition cond_preempt_main
(*           (h1 h2: core_id -> Core_envs -> Core_envs * time) (* CE update *)
           (g1 g2: time -> job_id -> Time_envs -> Time_envs) (* JE update *) *)
           (f: job_id -> bool)  (* preemption condition *)
           (c: core_id)
           (env: Time_envs) (cenv: CEnv (option (job_id * time))) :
  RS (Time_envs * CEnv (option (job_id * time))) :=
  cond_reschedule_main f None c env cenv.


(*                             
                 (match (PS j) with
                  | None => Error _ None  (* smth not OK *) 
                  | Some b => if b then preempt_aux h1 g1 env cenv j c
                              else preempt_aux h2 g2 env cenv j c end) 
                 else Ret (env, cenv) end end.  
*)

(*
Definition abs_cond_preempt_main
           (PS: job_id -> option bool) (* suspend tag *) 
           (h1 h2: core_id -> Core_envs -> Core_envs * time) (* CE update *)
           (g1 g2: time -> job_id -> Time_envs -> Time_envs) (* JE update *)
           (f: job_id -> bool)  (* preemption condition *)
           (c: core_id) (cenv: Core_envs) :
  RS Time_envs :=
  match (findE (CE_job cenv) c) with
  | None => Error _ None 
  | Some mi => match mi with
               | None => Ret (env, cenv)  (* core is idle *)
               | Some j => if (f j) then
                 (match (PS j) with
                  | None => Error _ None  (* smth not OK *) 
                  | Some b => if b then preempt_aux h1 g1 env cenv j c
                              else preempt_aux h2 g2 env cenv j c end) 
                 else Ret (env, cenv) end end.  



Definition abs_schedule_update_main
           (PS: job_id -> option bool) (* suspend tag *) 
           (h1 h2: job_id -> core_id -> Core_envs -> Core_envs * time)
           (g1 g2: time -> job_id -> Time_envs -> Time_envs) 
           (j: job_id) (c: core_id) (env: Time_envs) (cenv: Core_envs) :
  RS (Time_envs * Core_envs) :=
  abs_cond_preempt_main PS (h1 j) (h2 j) g1 g2 (fun _ => true) c env cenv.
*)

(*********************)

(*
Definition cond_preempt_main
           (PS: job_id -> option bool) (* suspend tag *) 
           (f: job_id -> bool)  (* preemption condition *)
           (t: time)
           (c: core_id) (env: Time_envs) (cenv: Core_envs) :
  RS (Time_envs * Core_envs) :=
  abs_cond_preempt_main PS base_core_suspend (base_core_reenqueue t)
                        TJEnvs_enqt_preempt_update TJEnvs_bdg_preempt_update f
                        c env cenv.

Definition RR_cond_preempt_main
           (f: job_id -> bool)  (* preemption condition *)
           (t: time)
           (c: core_id) (env: Time_envs) (cenv: Core_envs) :
  RS (Time_envs * Core_envs) :=
  cond_preempt_main (fun _ => Some false) f t c env cenv.

Definition schedule_update_main IM 
           (PS: job_id -> option bool) (* suspend tag *)
           (t: time)
           (j: job_id) (c: core_id) (env: Time_envs) (cenv: Core_envs) :
  RS (Time_envs * Core_envs) :=
  abs_schedule_update_main PS (base_core_suspend_schedule IM)
                           (base_core_reenqueue_schedule IM t)
                           TJEnvs_enqt_preempt_update TJEnvs_bdg_preempt_update
                           j c env cenv.

*)
(*****************************************)

Definition cond_preempt_all IM 
           (f: job_id -> bool)  (* preemption condition *)
           (env: Time_envs) (cenv: Core_env) :
  RS (Time_envs * Core_env) :=
  let cs := present_cores IM
  in let h := (fun y x => cond_preempt_main f y (fst x) (snd x)) 
  in fold_rightRS h (env, cenv) cs.
  
(*
           IM 
           (h1 h2: core_id -> Core_envs -> Core_envs * time)
           (f: job_id -> option bool)
           (g: time -> job_id -> Time_envs -> Time_envs)  
           (env: Time_envs) (cenv: Core_envs) :
  RS (Time_envs * Core_envs) :=
  let cs := present_cores IM
  in let h := (fun y x => cond_preempt_and_update h f g y
                                                  (fst x) (snd x)) 
  in fold_rightRS h (env, cenv) cs.
*)

(* map preempts *)
Definition preempt_list 
(*           (PS: job_id -> option bool) (* suspend tag *) 
           (t: time) *)
           (env: Time_envs) (cenv: Core_env) (cs: list core_id) :
  RS (Time_envs * Core_env) :=
  let h := (fun y x => cond_preempt_main (fun _ => true)
                                          y (fst x) (snd x)) 
  in fold_rightRS h (env, cenv) cs.


(* Out-of-budget preemption: BACK TO THE READY QUEUE.
   instantiation of the abstract function to match Round Robin:
   preemption is forced, and the enqueing time/budget is updated
   correspondingly (NOTICE: here running service is not updated, which means
   it need to have been already updated) *)
(*
Definition RR_preempt_all 
           (FllBdg: job_id -> Job_info -> option nat)
           (tm: TimeMod) 
           (env: Job_envs) (cenv: Core_envs) : RS (Time_envs * Core_envs) :=
  let t := TM_time tm
  in preempt_list (fun _ => Some false) t (JE_time env) cenv
                  (zero_budget_cores FllBdg env cenv).
*)

Definition reschedule_list 
           (env: Time_envs) (cenv: Core_env)
           (ls: list (option (job_id * time) * core_id)) :
  RS (Time_envs * Core_env) :=
  let h := (fun y x => cond_reschedule_main (fun _ => true)
                                            (fst y) (snd y)
                                            (fst x) (snd x)) 
  in fold_rightRS h (env, cenv) ls.
   
(******************************************************************)

Definition JEnv_cond_preempt_all IM 
           (f: job_id -> bool)  (* preemption condition *)
           (env: Job_envs) (cenv: Core_env) :
  RS (Job_envs * Core_env) :=
  let tmenv := JE_time env                    
  in let ww := cond_preempt_all IM f tmenv cenv 
  in match ww with 
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env,
                                   cenv1)
     | _ => Error _ None end.                           

Definition JEnv_preempt_list 
           (PS: job_id -> option bool) (* suspend tag *) 
           (env: Job_envs) (cenv: Core_env) (cs: list core_id) :
  RS (Job_envs * Core_env) :=
  let tmenv := JE_time env                   
  in let ww := preempt_list tmenv cenv cs
  in match ww with 
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env,
                                   cenv1)
     | _ => Error _ None end.                           
                               
(*
Definition JEnv_RR_preempt_all
           (FllBdg: job_id -> Job_info -> option nat)
           (tm: TimeMod) 
           (env: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
  let tenv := JE_time env
  in let ww := RR_preempt_all FllBdg tm env cenv 
  in match ww with
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env, cenv1)
     | _ => Error _ None end.                           
*)

Definition JEnv_reschedule_list  
           (env: Job_envs) (cenv: Core_env)
           (ls: list (option (job_id * time) * core_id)) :
  RS (Job_envs * Core_env) :=
  let tmenv := JE_time env                 
  in let ww := reschedule_list tmenv cenv ls
  in match ww with 
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env,
                                   cenv1)
     | _ => Error _ None end.                           


(************************************************************************)

(*

Definition JEnv_gen_cond_preempt_and_update_all IM 
           (h: core_id -> Core_envs -> Core_envs * time)
           (ff: Job_envs -> Core_envs -> job_id -> option bool)
           (gg: time -> job_id -> Time_envs -> Time_envs)  
           (env: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
  let tenv := JE_time env
  in let ww := cond_preempt_and_update_all IM h (ff env cenv) gg tenv cenv
  in match ww with
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env, cenv1)
     | _ => Error _ None end.                           


Definition JEnv_bdg_preempt_and_update_list 
           (cs: list core_id) (env: Job_envs) (cenv: Core_envs) :
  RS (Job_envs * Core_envs) :=
  let tenv := JE_time env
  in let ww := bdg_preempt_and_update_list tenv cenv cs
  in match ww with
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env, cenv1)
     | _ => Error _ None end.                           

Definition JEnv_bdg_cond_preempt_and_update_all IM 
           (ff: Job_envs -> Core_envs -> job_id -> option bool)
           (env: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
  let tenv := JE_time env                       
  in let ww := cond_preempt_and_update_all IM base_core_suspend
                        (ff env cenv) 
                         TJEnvs_bdg_preempt_update tenv cenv
  in match ww with
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env, cenv1)
     | _ => Error _ None end.                           


(* RR preempting condition (null remaining budget); strong preemption
-> back to the ready queue *)
Definition RR_preempt_cond
           (FllBdg: job_id -> Job_info -> option nat)
           (env: Job_envs) (cenv: Core_envs) (j: job_id) : option bool :=
  let tenv := JE_time env
  in let benv := TJE_budget tenv
  in job_zero_rem_budget env cenv FllBdg j.



(* Out-of-budget preemption: BACK TO THE READY QUEUE.
   instantiation of the abstract function to match Round Robin:
   preemption is forced, and the enqueing time/budget is updated
   correspondingly (NOTICE: here running service is not updated, which means
   it need to have been already updated) *)
Definition RR_preempt_and_update_all IM
           (FllBdg: job_id -> Job_info -> option nat)
           (tm: TimeMod) 
           (env: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
  let t := TM_time tm
  in JEnv_gen_cond_preempt_and_update_all IM (base_core_preempt t)
                                          (RR_preempt_cond FllBdg)
          TJEnvs_enqt_preempt_update env cenv.





(*
           (h: core_id -> Core_envs -> Core_envs * time)
           (g: time -> job_id -> Time_envs -> Time_envs)  
           (env: Time_envs) (cenv: Core_envs)
           (cs: list core_id) :
  RS (Time_envs * Core_envs) :=
  let h := (fun y x => cond_preempt_and_update h (fun _ => Some true)
                                               g y (fst x) (snd x)) 
  in fold_rightRS h (env, cenv) cs.
*)



(*
                 match (PS j) with
                           | None => Error _ None  (* smth not OK *) 
                           | Some b => if b 
                             then (match (Time_info_map env j) with  
                                | (Some ji) =>
                                   match h c cenv with
                                   | (cenv1, bdg) =>
                                         Ret (g bdg j env, cenv1) end
                                | _ => Error _ None end) 
                             else Ret (env, cenv)       
                           end end end.
*)


(*
  match (findE (CE_job cenv) c) with
  | None => Error _ None 
  | Some mi => match mi with
               | None => Ret (env, cenv)  (* core is idle *)
               | Some j => match (f j) with
                           | None => Error _ None  (* f should be boolean *) 
                           | Some b => if b 
                             then (match (Time_info_map env j) with  
                                | (Some ji) =>
                                   match h j1 c cenv with
                                   | (cenv1, bdg) =>
                                         Ret (g bdg j env, cenv1) end
                                | _ => Error _ None end) 
                             else Ret (env, cenv)       
                           end end end.
*)

(*
Definition minimal_cond_preempt_and_update (* t: time *) 
           (f: job_id -> option bool)
           (g: time -> job_id -> Time_envs -> Time_envs)
           (c: core_id) (env: Time_envs) (cenv: Core_envs) :
  RS (Time_envs * Core_envs) :=
  match (findE (CE_job cenv) c) with
  | None => Error _ None (* Ret (env, cenv) *)  
  | Some mi => match mi with
               | None => Ret (env, cenv)
               | Some j => match (f j) with
                           | None => Error _ None   
                           | Some b => if b 
                             then (match (Time_info_map env j) with  
                                | (Some ji) =>
                                let pp := base_core_preemptM c cenv
                                in match pp with
                                     | None => Error _ None
                                     | Some (cenv1, srv) =>
                                       Ret (g srv j env, cenv1) end
                                | _ => Error _ None end) 
                             else Ret (env, cenv)       
                           end end end.
*)

(* map preempts *)
Definition cond_preempt_and_update_all IM 
           (h: core_id -> Core_envs -> Core_envs * time)
           (f: job_id -> option bool)
           (g: time -> job_id -> Time_envs -> Time_envs)  
           (env: Time_envs) (cenv: Core_envs) :
  RS (Time_envs * Core_envs) :=
  let cs := present_cores IM
  in let h := (fun y x => cond_preempt_and_update h f g y
                                                  (fst x) (snd x)) 
  in fold_rightRS h (env, cenv) cs.

(* map preempts *)
Definition preempt_and_update_list 
           (h: core_id -> Core_envs -> Core_envs * time)
           (g: time -> job_id -> Time_envs -> Time_envs)  
           (env: Time_envs) (cenv: Core_envs)
           (cs: list core_id) :
  RS (Time_envs * Core_envs) :=
  let h := (fun y x => cond_preempt_and_update h (fun _ => Some true)
                                               g y (fst x) (snd x)) 
  in fold_rightRS h (env, cenv) cs.

(*
Definition gminimal_cond_preempt_and_update_all IM 
           (f: job_id -> option bool)
           (g: time -> job_id -> Time_envs -> Time_envs) 
           (env: Time_envs) (cenv: Core_envs) :
  RS (Time_envs * Core_envs) :=
  let cs := present_cores IM
  in let h := (fun y x => minimal_cond_preempt_and_update f g y
                                                      (fst x) (snd x)) 
  in fold_rightRS h (env, cenv) cs.

(* map preempts *)
Definition gminimal_preempt_and_update_list (* t: time *)
           (g: time -> job_id -> Time_envs -> Time_envs)  
           (env: Time_envs) (cenv: Core_envs)
           (cs: list core_id) :
  RS (Time_envs * Core_envs) :=
  let h := (fun y x => minimal_cond_preempt_and_update (fun _ => Some true)
                                                      g y
                                                      (fst x) (snd x)) 
  in fold_rightRS h (env, cenv) cs.
*)

Definition cond_preempt_and_updateJ (* t: time *) 
           (h: core_id -> Core_envs -> Core_envs * time)
           (f: Job_info -> bool)
           (g: time -> job_id -> Job_envs -> Job_envs)
           (c: core_id) (env: Job_envs) (cenv: Core_envs) :
  RS (Job_envs * Core_envs) :=
  match (findE (CE_job cenv) c) with
  | None => Error _ None (* Ret (env, cenv) *)  
  | Some mi => match mi with
               | None => Ret (env, cenv)
               | Some j => match (Job_info_map env j) with  
                           | None => Error _ None   
                           | Some ji =>
                             if (f ji)
                             then match h c cenv with
                                     | (cenv1, bdg) =>
                                        Ret (g bdg j env, cenv1) end 
                             else Ret (env, cenv)       
                           end end end.

Definition preempt_and_updateJ (* t: time *) 
           (h: core_id -> Core_envs -> Core_envs * time)
           (g: time -> job_id -> Job_envs -> Job_envs)
           (c: core_id) (env: Job_envs) (cenv: Core_envs) :
  RS (Job_envs * Core_envs) :=
  cond_preempt_and_updateJ h (fun x => true) g c env cenv.


(* map preempts *)
Definition cond_preempt_and_updateJ_all IM (* t: time *)
           (h: core_id -> Core_envs -> Core_envs * time)
           (f: Job_info -> bool)
           (g: time -> job_id -> Job_envs -> Job_envs)  
           (env: Job_envs) (cenv: Core_envs) :
  RS (Job_envs * Core_envs) :=
  let cs := present_cores IM
  in let h := (fun y x => cond_preempt_and_updateJ h f g y (fst x) (snd x)) 
  in fold_rightRS h (env, cenv) cs.


(***** Preempt out-of-budget jobs (for RR) ****************************)

(*
Definition switch_enq_time (JP: JPSpec) 
           (et0 et: option time) : option time :=
  match JP with
  | RR _ => et
  | _ => et0 end.                                                      
*)

(* updates enqueing time and resets remaining budget (for RR). The
 idea is to update the enqueing time and reset the budget (whenever
 the remaining budget hits zero) before recomputing the
 priorities. For the freshly preempted job, the enqueing time will
 then be the highest one, and thus the priority will be the lowest
 anyway. *)                   
(*
Definition update_enq_time_info (JP: JPSpec) (t: time)
           (ji: Job_info) : Job_info := 
  match ji with
  | JFI x1 x2 (SFI w1 w2 w3 w4 fb) x4 (TMI et z1 z2) x6 x7 =>
    let n_et := switch_enq_time JP et (Some t) in
    JFI x1 x2 (SFI w1 w2 w3 w4 fb) x4 (TMI n_et fb z2) x6 x7 end.
*)

(* RR-style preemption: update enqueuing time, reset used budget to zero *)
Definition TJEnvs_enqt_preempt_update
           (enqt: time) (j: job_id)
           (env: Time_envs) : Time_envs :=
  match env with 
  | TJ_envs x1 x2 x3 =>
    TJ_envs (updateE j enqt x1) (updateE j 0 x2) x3
  end.                              

(* suspension: update the cumulative budget *)
Definition TJEnvs_bdg_preempt_update
           (bdg: time) (j: job_id)
           (env: Time_envs) : Time_envs :=
  match env with 
  | TJ_envs x1 x2 x3 =>
    TJ_envs x1 (updateF j (fun x => (x + bdg)%nat) x2) x3
  end.                              

(* differentiates preemption style based on the tag (for blocked jobs) *)
Definition TJEnvs_blocked_preempt_update
           (enqt: time) (b: BlockBeh) (j: job_id)
           (env: Time_envs) : Time_envs :=
  match b with 
  | SpinT => env
  | PreemptT => TJEnvs_enqt_preempt_update enqt j env
  | SuspendT => TJEnvs_bdg_preempt_update enqt j env  
  end.                              

(*
Definition TJEnvs_full_preempt_update
           (enqt: time) (bdg: time) (j: job_id)
           (env: Time_envs) : Time_envs :=
  match env with 
  | TJ_envs x1 x2 x3 =>
    TJ_envs (updateE j enqt x1) (updateE j 0 x2) (updateE j srv x3)
  end.                              

Definition TJEnvs_minimal_preempt_update
           (srv: time) (j: job_id) 
           (env: Time_envs) : Time_envs :=
  match env with 
  | TJ_envs x1 x2 x3 => TJ_envs x1 x2 (updateE j srv x3)
  end.                              
 *)
(*
(* alternative: to be used separately from service update *)
Definition TJEnvs_enq_and_budget_preempt_update
           (enqt: time) (j: job_id)
           (env: Time_envs) : Time_envs :=
  match env with 
  | TJ_envs x1 x2 x3 =>
    TJ_envs (updateE j enqt x1) (updateE j 0 x2) x3
  end.                              
*)

(******************************************************************)

(*
Definition F_enq_and_budget_preempt_update
           (ent: time) (bdg: job_id -> option (option time)) (j: job_id)
           (env: Time_envs) : RS Time_envs :=
  match (bdg j) with
  | Some x => OK _ (TJEnvs_enq_and_budget_preempt_update ent j env)
  | _ => Error _ None end.               
*)

(* NO MORE USEFUL; NEED TO DEFINE SERVICE UPDATE FUNCTION INSTEAD *)
(*
Definition fold_enq_and_budget_preempt_update
           (ent: time)
           (ls: list job_id)
           (env: Time_envs) : Time_envs :=
  fold_right (TJEnvs_enqt_preempt_update ent) env ls.

(* updates enqueing time and resets budget for zero-budget jobs;
  this allows for using only minimal preempt *)
Definition enq_and_budget_preempt_update
           (FllBdg: job_id -> Job_info -> option nat)
           (tm: TimeMod) 
           (cenv: Core_envs) (env: Job_envs) : Time_envs :=
  fold_enq_and_budget_preempt_update (TM_time tm)
               (zero_budget_jobs env cenv FllBdg) (JE_time env).

(*                                     
           (fun x => option_Bind (currentSchedInfo env x)
                     (fun y => Some (SJ_budget y)))
           (zero_budget_jobs env FllBdg) (JE_time env).
*)

Definition PM_enq_and_budget_preempt_update
           (FllBdg: job_id -> Job_info -> option nat)
           (tm: TimeMod) 
           (cenv: Core_envs) (env: Job_envs) : Job_envs :=
  JE_time_UD (fun _ =>
                   enq_and_budget_preempt_update FllBdg tm cenv env) env.
*)

(******************************************************************)

(* NOT USEFUL; rather include rem budget in LPPS *)
(*
Definition TJEnvs_budget_reset
           (bdg: time) (j: job_id)
           (env: Time_envs) : Time_envs :=
  match env with 
  | TJ_envs x1 x2 x3 =>
    TJ_envs x1 (updateE j bdg x2) x3
  end.                              

Definition F_budget_reset
           (bdg: job_id -> option time) (j: job_id)
           (env: Time_envs) : RS Time_envs :=
  match (bdg j) with
  | Some x => OK _ (TJEnvs_budget_reset x j env)
  | _ => Error _ None end.               

Definition fold_budget_reset
           (bdg: job_id -> option time)
           (ls: list job_id)
           (env: Time_envs) : RS Time_envs :=
  fold_rightRS (F_budget_reset bdg) env ls.
*)

(******************************************************************)

(*
Definition enq_and_budget_preempt_update_I
           (ent bdg: option time) 
           (ti: Time_info) : Time_info :=
  match ti with 
  | TJ_info x1 x2 x3 =>
    if (T_eqb x2 (Some 0)) then TJ_info ent bdg x3 else ti
  end.                              

Definition enq_and_budget_preempt_update_J
           (ent: time)
           (bdg: job_id -> option time)
           (j: job_id) (ti: Time_info)
           (env: Time_envs) : Time_envs :=
  let nti := enq_and_budget_preempt_update_I (Some ent) (bdg j) ti
  in TJE_update j nti env.                                                                 
Definition fold_enq_and_budget_preempt_update
           (ent: time)
           (bdg: job_id -> option time) (js: list job_id)
           (env: Time_envs) : Time_envs :=
  fold_right (fun x => enq_and_budget_preempt_update_J ent bdg (fst x) (snd x))
             env (map (fun x => (x, Time_info_map env x)) js). 

Definition enq_and_budget_preempt_update (t: time)
           (f: job_id -> Sched_info) (j: job_id)
           (env: Time_envs) : Time_envs :=
    TJEnvs_enq_and_budget_preempt_update (Some t) (SJ_budget (f j)) j env.
*)

(******************************************************************)

Definition enqt_preempt_and_update_list (t: time)
           (env: Time_envs) (cenv: Core_envs)
           (cs: list core_id) :
  RS (Time_envs * Core_envs) :=
    preempt_and_update_list (base_core_preempt t)
           TJEnvs_enqt_preempt_update env cenv cs.

Definition bdg_preempt_and_update_list 
           (env: Time_envs) (cenv: Core_envs)
           (cs: list core_id) :
  RS (Time_envs * Core_envs) :=
    preempt_and_update_list base_core_suspend
           TJEnvs_bdg_preempt_update env cenv cs.


Definition cond_enqt_preempt_and_update (t: time) 
           (f: job_id -> option bool)
           (c: core_id) 
           (env: Time_envs) (cenv: Core_envs) : RS (Time_envs * Core_envs) :=
    cond_preempt_and_update (base_core_preempt t) f
           TJEnvs_enqt_preempt_update c env cenv.

Definition cond_bdg_preempt_and_update  
           (f: job_id -> option bool)
           (c: core_id) 
           (env: Time_envs) (cenv: Core_envs) : RS (Time_envs * Core_envs) :=
    cond_preempt_and_update base_core_suspend f
           TJEnvs_bdg_preempt_update c env cenv.


(* FULL: RR style preemption, with enqueing time update and budget
resetting. BACK TO THE READY QUEUE *)
Definition cond_enqt_preempt_and_update_all IM (t: time) 
           (f: job_id -> option bool)
           (env: Time_envs) (cenv: Core_envs) : RS (Time_envs * Core_envs) :=
  cond_preempt_and_update_all IM (base_core_preempt t) f
     TJEnvs_enqt_preempt_update env cenv.                 

(* MINIMAL: basic preemption, only service is updated; works with
   budgetless, non-reenqueing policies. BACK TO THE BLOCKED QUEUE *)
Definition cond_bdg_preempt_and_update_all IM (* t: time *) 
           (f: job_id -> option bool) 
           (env: Time_envs) (cenv: Core_envs) : RS (Time_envs * Core_envs) :=
  cond_preempt_and_update_all IM base_core_suspend f 
     TJEnvs_bdg_preempt_update env cenv.                 


Definition JEnv_gen_preempt_and_update_list 
           (h: core_id -> Core_envs -> Core_envs * time)
           (gg: time -> job_id -> Time_envs -> Time_envs)  
           (cs: list core_id) (env: Job_envs) (cenv: Core_envs) :
  RS (Job_envs * Core_envs) :=
  let tenv := JE_time env
  in let ww := preempt_and_update_list h gg tenv cenv cs
  in match ww with
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env, cenv1)
     | _ => Error _ None end.                           

Definition JEnv_gen_cond_preempt_and_update_all IM 
           (h: core_id -> Core_envs -> Core_envs * time)
           (ff: Job_envs -> Core_envs -> job_id -> option bool)
           (gg: time -> job_id -> Time_envs -> Time_envs)  
           (env: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
  let tenv := JE_time env
  in let ww := cond_preempt_and_update_all IM h (ff env cenv) gg tenv cenv
  in match ww with
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env, cenv1)
     | _ => Error _ None end.                           


Definition JEnv_bdg_preempt_and_update_list 
           (cs: list core_id) (env: Job_envs) (cenv: Core_envs) :
  RS (Job_envs * Core_envs) :=
  let tenv := JE_time env
  in let ww := bdg_preempt_and_update_list tenv cenv cs
  in match ww with
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env, cenv1)
     | _ => Error _ None end.                           

Definition JEnv_bdg_cond_preempt_and_update_all IM 
           (ff: Job_envs -> Core_envs -> job_id -> option bool)
           (env: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
  let tenv := JE_time env                       
  in let ww := cond_preempt_and_update_all IM base_core_suspend
                        (ff env cenv) 
                         TJEnvs_bdg_preempt_update tenv cenv
  in match ww with
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env, cenv1)
     | _ => Error _ None end.                           


(* RR preempting condition (null remaining budget); strong preemption
-> back to the ready queue *)
Definition RR_preempt_cond
           (FllBdg: job_id -> Job_info -> option nat)
           (env: Job_envs) (cenv: Core_envs) (j: job_id) : option bool :=
  let tenv := JE_time env
  in let benv := TJE_budget tenv
  in job_zero_rem_budget env cenv FllBdg j.



(* Out-of-budget preemption: BACK TO THE READY QUEUE.
   instantiation of the abstract function to match Round Robin:
   preemption is forced, and the enqueing time/budget is updated
   correspondingly (NOTICE: here running service is not updated, which means
   it need to have been already updated) *)
Definition RR_preempt_and_update_all IM
           (FllBdg: job_id -> Job_info -> option nat)
           (tm: TimeMod) 
           (env: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
  let t := TM_time tm
  in JEnv_gen_cond_preempt_and_update_all IM (base_core_preempt t)
                                          (RR_preempt_cond FllBdg)
          TJEnvs_enqt_preempt_update env cenv.


*)

(*

(* weak version, with minimal preemption; requires budget and enq time
update *)
Definition RR_preempt_and_update_all_W IM 
           (FllBdg: job_id -> Job_info -> option nat)
           (env: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
  JEnv_gen_cond_preempt_and_update_all IM (RR_preempt_cond FllBdg) 
           TJEnvs_minimal_preempt_update env cenv.

Definition RR_preempt_and_update_all_WI IM (renv: list LockInfo) 
           (env: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
  RR_preempt_and_update_all_W IM 
         (compute_current_budget renv) env cenv.



Definition JEnv_minimal_preempt_and_update_list (* tm: TimeMod *)
           (cs: list core_id) (env: Job_envs) (cenv: Core_envs) :
  RS (Job_envs * Core_envs) :=
(*  let ct := TM_time tm *)
  let tenv := JE_time env
(*  in let penv := JE_csec env                       
  in let benv := TJE_budget tenv            *)    
  in let ww := minimal_preempt_and_update_list tenv cenv cs
  in match ww with
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env, cenv1)
     | _ => Error _ None end.                           

Definition JEnv_minimal_cond_preempt_and_update_all IM (* tm: TimeMod *)
           (ff: Job_envs -> job_id -> option bool)
           (env: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
(*  let ct := TM_time tm  *)
  let tenv := JE_time env                       
(*  in let penv := JE_csec env
  in let ps := base_sched_info ct senv penv renv                        
  in let benv := TJE_budget tenv             *)   
  in let ww := cond_preempt_and_update_all IM (ff env) 
                         TJEnvs_minimal_preempt_update tenv cenv
  in match ww with
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env, cenv1)
     | _ => Error _ None end.                           


(* RR preempting condition (null remaining budget); strong preemption
-> back to the ready queue *)
Definition RR_preempt_cond
           (FllBdg: job_id -> Job_info -> option nat)
           (env: Job_envs) (j: job_id) : option bool :=
  let tenv := JE_time env
  in let benv := TJE_budget tenv
  in job_zero_rem_budget env FllBdg j.




(*
Definition enqt_preempt_and_update_list (t: time)
           (env: Time_envs) (cenv: Core_envs)
           (cs: list core_id) :
  RS (Time_envs * Core_envs) :=
    preempt_and_update_list 
           TJEnvs_enqt_preempt_update env cenv cs.

Definition minimal_preempt_and_update_list 
           (env: Time_envs) (cenv: Core_envs)
           (cs: list core_id) :
  RS (Time_envs * Core_envs) :=
    preempt_and_update_list 
         TJEnvs_minimal_preempt_update env cenv cs.
*)

(*
Definition cond_full_preempt_and_update (t: time) 
           (f: job_id -> option bool)
           (senv: job_id -> option Sched_info)
           (c: core_id) 
           (env: Time_envs) (cenv: Core_envs) : RS (Time_envs * Core_envs) :=
  cond_preempt_and_update f
     (TJEnvs_full_preempt_update t) c env cenv.                 

Definition cond_minimal_preempt_and_update 
           (f: job_id -> option bool)
           (c: core_id) 
           (env: Time_envs) (cenv: Core_envs) : RS (Time_envs * Core_envs) :=
  cond_preempt_and_update f TJEnvs_minimal_preempt_update c env cenv.                 

(* FULL: RR style preemption, with enqueing time update and budget
resetting. BACK TO THE READY QUEUE *)
Definition cond_full_preempt_and_update_all IM (t: time) 
           (f: job_id -> option bool)
           (env: Time_envs) (cenv: Core_envs) : RS (Time_envs * Core_envs) :=
  cond_preempt_and_update_all IM f
     (TJEnvs_full_preempt_update t) env cenv.                 

(* MINIMAL: basic preemption, only service is updated; works with
   budgetless, non-reenqueing policies. BACK TO THE BLOCKED QUEUE *)
Definition cond_minimal_preempt_and_update_all IM (* t: time *) 
           (f: job_id -> option bool) 
           (env: Time_envs) (cenv: Core_envs) : RS (Time_envs * Core_envs) :=
  cond_preempt_and_update_all IM f
     TJEnvs_minimal_preempt_update env cenv.                 
*)


(* NOTE: last -> active *)
Definition JEnv_gen_preempt_and_update_list (* tm: TimeMod *)
           (gg: time -> job_id -> Time_envs -> Time_envs)  
           (cs: list core_id) (env: Job_envs) (cenv: Core_envs) :
  RS (Job_envs * Core_envs) :=
  let tenv := JE_time env
(*  in let senv := JE_sched env
  in let penv := JE_csec env *)
(*  in let ps := currentSchedInfo env      *)  
(*  in let benv := TJE_budget tenv           *)     
  in let ww := preempt_and_update_list gg tenv cenv cs
  in match ww with
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env, cenv1)
     | _ => Error _ None end.                           

(* NOTE: last -> active *)
Definition JEnv_gen_cond_preempt_and_update_all IM (* tm: TimeMod *)
           (ff: Job_envs -> job_id -> option bool)
           (gg: time -> job_id -> Time_envs -> Time_envs)  
           (env: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
  let tenv := JE_time env
(*  in let senv := JE_sched env                       
  in let penv := JE_csec env
  in let ps := currentSchedInfo env  *)                      
(*  in let benv := TJE_budget tenv *)               
  in let ww := cond_preempt_and_update_all IM (ff env) gg tenv cenv
  in match ww with
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env, cenv1)
     | _ => Error _ None end.                           

Definition JEnv_minimal_preempt_and_update_list (* tm: TimeMod *)
           (cs: list core_id) (env: Job_envs) (cenv: Core_envs) :
  RS (Job_envs * Core_envs) :=
(*  let ct := TM_time tm *)
  let tenv := JE_time env
(*  in let penv := JE_csec env                       
  in let benv := TJE_budget tenv            *)    
  in let ww := minimal_preempt_and_update_list tenv cenv cs
  in match ww with
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env, cenv1)
     | _ => Error _ None end.                           

Definition JEnv_minimal_cond_preempt_and_update_all IM (* tm: TimeMod *)
           (ff: Job_envs -> job_id -> option bool)
           (env: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
(*  let ct := TM_time tm  *)
  let tenv := JE_time env                       
(*  in let penv := JE_csec env
  in let ps := base_sched_info ct senv penv renv                        
  in let benv := TJE_budget tenv             *)   
  in let ww := cond_preempt_and_update_all IM (ff env) 
                         TJEnvs_minimal_preempt_update tenv cenv
  in match ww with
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env, cenv1)
     | _ => Error _ None end.                           


(* RR preempting condition (null remaining budget); strong preemption
-> back to the ready queue *)
Definition RR_preempt_cond
           (FllBdg: job_id -> Job_info -> option nat)
           (env: Job_envs) (j: job_id) : option bool :=
  let tenv := JE_time env
  in let benv := TJE_budget tenv
  in job_zero_rem_budget env FllBdg j.

(*
     option_Bind (findE benv j)
                 (fun y => strict_lift_eqb y (Some 0)).
*)

(* Out-of-budget preemption: BACK TO THE READY QUEUE.
   instantiation of the abstract function to match Round Robin:
   preemption is forced, and the enqueing time/budget is updated
   correspondingly (NOTICE: here running service is not updated, which means
   it need to have been already updated) *)
Definition RR_preempt_and_update_all_S IM
           (FllBdg: job_id -> Job_info -> option nat)
           (tm: TimeMod) 
           (env: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
  let t := TM_time tm
  in JEnv_gen_cond_preempt_and_update_all IM (RR_preempt_cond FllBdg)
          (TJEnvs_full_preempt_update t) env cenv.

(* weak version, with minimal preemption; requires budget and enq time
update *)
Definition RR_preempt_and_update_all_W IM 
           (FllBdg: job_id -> Job_info -> option nat)
           (env: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
  JEnv_gen_cond_preempt_and_update_all IM (RR_preempt_cond FllBdg) 
           TJEnvs_minimal_preempt_update env cenv.

Definition RR_preempt_and_update_all_WI IM (renv: list LockInfo) 
           (env: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
  RR_preempt_and_update_all_W IM 
         (compute_current_budget renv) env cenv.

*)
(*
  let t := TM_time tm
  in let senv := JE_sched env                       
  in let tenv := JE_time env                 
  in let ww := cond_full_preempt_and_update_all IM t
                           (fun x => option_Bind (findE benv x)
                              (fun y => strict_lift_eqb y (Some 0)))
                           senv tenv cenv
  in match ww with
     | OK _ (tenv1, cenv1) => Ret (JE_time_UD (fun _ => tenv1) env, cenv1)
     | _ => Error _ None end.                           


(*
(* updates enqueing time and reset budget (for RR) *)
Definition map_update_enq_time (t: time)
           (j: job_id) (env: Job_envs) : Job_envs :=
  match (Job_info_map env j) with
  | None => env
  | Some ji => let fbdg := SJ_budget (J_sched ji)
               in JE_time_UD (TJEnvs_update_enq_time j (Some t) fbdg) env end.
*)

(* instantiation of the abstract function to match Round Robin:
   preemption is forced, and the enqueing time/budget is updated
   correspondingly (NOTICE: here service is not updated, which means
   it need to have been already updated) *)
Definition RR_preempt_and_update_enq IM (tm: TimeMod) 
           (env: Job_envs) (cenv: Core_envs) 
  : RS (Job_envs * Core_envs) :=
  let t := TM_time tm 
  in preempt_and_update_enq_all IM t
                           (fun x => lift_eqb (rem_budget x) (Some 0))
                           (map_update_enq_time t)
                           env cenv.

*)

(*
Definition JEnvs_update_enq_time
           (j: job_id) (env: Job_envs) : Job_envs :=
  match env with 
  | J_ x1 x2 x3 x4 x5 => 
     
Definition map_update_enq_time (JP: JPSpec) (t: time)
           (j: job_id) (env: Job_envs) : Job_envs :=
  match env with
  | J_envs x1 x2 x3 x4 x5 =>
    J_envs x1 (updateE j )
  
  match (Job_info_map env j) with
  | None => env
  | Some ji => let full_bdg := SJ_budget (J_sched ji)
               in J
  
  updateF env j (update_enq_time_info JP t). 
*)

(* instantiation of the abstract function to match Round Robin:
   preemption is forced, and the enqueing time is updated
   correspondingly *)
(*
Definition preempt_and_update_enq (JP: JPSpec) (t: time) 
           (env: JEnv) (cenv: CEnv) (* cs: list core_id *)
  : RS (JEnv * CEnv) :=
  let cs := map fst cenv 
  in preempt_and_update_enq_all t
                           (fun x => lift_eqb (rem_budget x) (Some 0))
                           (fun env j => map_update_enq_time JP t j env)
                           env cenv cs.
*)


(****************************************************************)

(*

(* preempts job, not task *)
Definition basic_preemptM {T: Type} (cenv: CEnv (option T)) (c: core_id) :
  RS (CEnv (option T)) := strict_updateE c None cenv.  
(*
match (findE cenv c) with
  | None => Error _ None
  | Some x => Ret (updateE c None cenv) end.                
 *)

Definition basic_preempt {T: Type} (cenv: CEnv (option T)) (c: core_id) :
  CEnv (option T) := updateE c None cenv.                

Definition preempt_jobM (c: core_id) (cenv: Core_envs) : RS Core_envs :=
  match cenv with
  | C_envs x1 x2 x3 =>
    RS_Bind (basic_preemptM x1 c) (fun x1' => RS_Bind (basic_preemptM x2 c) 
                               (fun x2' => Ret (C_envs x1' x2' x3))) end.

Definition preempt_job (c: core_id) (cenv: Core_envs) : Core_envs :=
  match cenv with
  | C_envs x1 x2 x3 =>
    let x1' := basic_preempt x1 c
    in let x2' := basic_preempt x2 c
    in C_envs x1' x2' x3 end.

(*
  match c with
  | CFI x1 x2 mj _ =>
    match mj with
    | (TJI (Some i) _) => CFI x1 x2 (TJI None None) 0 
    | _ => c end end.
*)

(*****************)
(*
Definition preempt_job (c: Core_info) : Core_info :=
  match c with
  | CFI x1 x2 mj _ =>
    match mj with
    | (TJI (Some i) _) => CFI x1 x2 (TJI None None) 0 
    | _ => c end end.

Definition preempt_jobE (c: core_id) (cenv: CEnv) : CEnv :=
  updateF cenv c preempt_job.
*)

(* cs are the cores to be preempted *)
Definition preempt_jobs (cs: list core_id) (cenv: Core_envs) : Core_envs := 
  fold_right preempt_job cenv cs.

(* generic function, to preempt a job from the core environment 
  and update the job environment (according to g), when the condition f
  holds *)
Definition preempt_and_update_enq_one (t: time) 
           (f: Job_info -> bool)
           (g: job_id -> Job_envs -> Job_envs)
           (c: core_id) (env: Job_envs) (cenv: Core_envs) :
  RS (Job_envs * Core_envs) :=
  match (findE (CE_job cenv) c) with
  | None => Ret (env, cenv)  
  | Some mi => match mi with
               | None => Ret (env, cenv)
               | Some j => match (Job_info_map env j) with  
                           | None => Error _ None   
                           | Some ji => if (f ji)
                                        then Ret (g j env,
                                                 preempt_job c cenv)
                                        else Ret (env, cenv)       
                           end end end.

(* generic function, to preempt a job from the core environment when
  the condition f holds *)
Definition cond_preempt_oneJ 
           (f: Job_info -> bool)
           (c: core_id) (env: Job_envs) (cenv: Core_envs) :
  RS Core_envs :=
  match (findE (CE_job cenv) c) with
  | None => Ret cenv  
  | Some mi => match mi with
               | None => Ret cenv
               | Some j => match (Job_info_map env j) with  
                           | None => Error _ None   
                           | Some ji => if (f ji)
                                        then Ret (preempt_job c cenv)
                                        else Ret cenv      
                           end end end.

(* map preempts *)
Definition cond_preempt_allJ IM 
           (f: Job_info -> bool)
           (env: Job_envs) (cenv: Core_envs) : RS Core_envs :=
  let cs := present_cores IM
  in let h := (fun y x => cond_preempt_oneJ f y env x) 
  in fold_rightRS h cenv cs.


(* generic function, to preempt a job from the core environment when
  the condition f holds *)
Definition cond_preempt_oneF IM
           (f: FInfo -> bool)
           (c: core_id) (tenv: Task_envs) (env: Job_envs) (cenv: Core_envs) :
  RS Core_envs :=
  match (findE (CE_job cenv) c) with
  | None => Ret cenv  
  | Some mi => match mi with
               | None => Ret cenv
               | Some j => match (Full_info_map IM tenv env j) with  
                           | None => Error _ None   
                           | Some ji => if (f ji)
                                        then Ret (preempt_job c cenv)
                                        else Ret cenv      
                           end end end.

(* map preempts *)
Definition cond_preempt_allF IM 
           (f: FInfo -> bool)
           (tenv: Task_envs) (env: Job_envs) (cenv: Core_envs) :
  RS Core_envs :=
  let cs := present_cores IM
  in let h := (fun y x => cond_preempt_oneF IM f y tenv env x) 
  in fold_rightRS h cenv cs.

(* generic function, to preempt a job from the core environment when
  the condition f holds *)
Definition cond_preempt_oneI 
           (f: job_id -> bool)
           (c: core_id) (cenv: Core_envs) :
  RS Core_envs :=
  match (findE (CE_job cenv) c) with
  | None => Ret cenv  
  | Some mi => match mi with
               | None => Ret cenv
               | Some j => if (f j) then Ret (preempt_job c cenv)
                           else Ret cenv      
                           end end.

(* map preempts *)
Definition cond_preempt_allI IM 
           (f: job_id -> bool)
           (cenv: Core_envs) :
  RS Core_envs :=
  let cs := present_cores IM
  in let h := (fun y x => cond_preempt_oneI f y x) 
  in fold_rightRS h cenv cs.

(* map preempts *)
Definition preempt_and_update_enq_all IM (t: time)
           (f: Job_info -> bool)
           (g: job_id -> Job_envs -> Job_envs)           
           (env: Job_envs) (cenv: Core_envs) :
  RS (Job_envs * Core_envs) :=
  let cs := present_cores IM
  in let h := (fun y x => preempt_and_update_enq_one t f g y (fst x) (snd x)) 
  in fold_rightRS h (env, cenv) cs.
*)


(**** preempt task-blocked *****************************************)

(* weak preemption -> back to the blocked queue *)
Definition preempt_task_blocked (IM: ImmS)
           (jaff: job_id -> Job_info -> aff_id)
           (tenv: Task_envs) (lenv: Clus_envs)
           (jenv: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
  JEnv_cond_preempt_all IM  
          (flatten_false (no_more_runnable_on_core IM jaff tenv lenv jenv cenv))
           jenv cenv.

Definition LM_preempt_task_blocked IM
           (renv: Res_envs) (tenv: Task_envs) (lenv: Clus_envs)
           (jenv: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
  let ls := RE_locks renv
  in preempt_task_blocked IM 
                          (current_affinity ls) tenv lenv jenv cenv.                   

(**** preempt strongly blocked *****************************************)

(* weak preemption -> back to the blocked queue *)
Definition preempt_strongly_blocked (IM: ImmS)
(*           (PS: job_id -> option bool) (* suspend tag *)  *)
           (* tm: TimeMod *)
           (renv: Res_envs) (tenv: Task_envs)
           (env: Job_envs) (cenv: Core_envs) : RS (Job_envs * Core_envs) :=
  JEnv_cond_preempt_all IM 
         (flatten_false (strongly_blocked IM renv tenv env)) 
         env cenv.

(*
(* minimal preemption (back to the blocked queue) *)
Definition preempt_strongly_blocked IM 
           (cenv: Core_envs)
            (jrenv1: list ReqInfo)
            (jrenv2: list LockInfo)
  (* cs: list core_id *) : RS Core_envs :=
(*  let cs := map fst (CE_cluster cenv) *)
  cond_preempt_allI IM (strongly_blocked jrenv1 jrenv2) cenv.
*)

(***** Preempt blocked *******************************************)
(*
Definition preempt_blocked IM (* jenv: Job_envs *)
           (jrenv1: list ReqInfo)
           (cenv: Core_envs) :
  RS Core_envs := 
(*           (env: JEnv) (c: core_id) (cenv: CEnv) : CEnv := *)
(*  let f := InList (map fst (JE_job (filter_blocked jrenv1))) in *)
  cond_preempt_allI IM (blocked jrenv1) cenv.
*)

(***** Preempt and delete completed ******************************)

(* needs to be applied *after* received service update. 
   1. preempt completed jobs from the executing jobs 
   2. remove them from the environment
*)

Definition preempt_weakly_complete (IM: ImmS) (ls: compls_type)   
           (env: Job_envs) (cenv: Core_envs) :
   RS (Job_envs * Core_envs) := 
  JEnv_cond_preempt_all IM 
          (dyn_weakly_completed IM ls env) env cenv.

Definition preempt_complete IM (ls: compls_type) 
           (env: Job_envs) (cenv: Core_envs) :
   RS (Job_envs * Core_envs) := 
  JEnv_cond_preempt_all IM (completed ls) env cenv.

(*
Definition preempt_weakly_complete (IM: ImmS)  (ls: compl_type) 
           (tm: TimeMod) (tenv: Task_envs) (renv: Res_envs)
           (env: Job_envs) (cenv: Core_envs) :
  RS (Job_envs * Core_envs) :=
  abs_preempt_weakly_complete IM ls 
 (current_suspendP IM (RE_locks renv) tenv env) tm env cenv.

Definition preempt_complete (IM: ImmS)  (ls: compl_type) 
           (tm: TimeMod) (tenv: Task_envs) (renv: Res_envs)
           (env: Job_envs) (cenv: Core_envs) :
  RS (Job_envs * Core_envs) :=
  abs_preempt_complete IM ls 
 (current_suspendP IM (RE_locks renv) tenv env) tm env cenv.
*)


Definition jenv_delete_complete (ls: compls_type) (jenv: Job_envs) :
  Job_envs := filter_complete ls jenv.

Definition jenv_delete_weakly_complete IM (ls: compls_type)
           (jenv: Job_envs) : Job_envs := filter_weakly_complete IM ls jenv.

Definition req_info_delete (f: job_id -> bool) (rs: list ReqInfo) :
  list ReqInfo := filter (fun x => match x with
                         | (j, _, _, _, _) => negb (f j) end) rs.

Definition lock_info_delete (f: job_id -> bool) (rs: list LockInfo) :
  list LockInfo := filter (fun x => match x with
                         | (j, _, _, _) => negb (f j) end) rs.


Definition timer_lock_info_delete (t: time) (rs: list LockInfo) :
  list LockInfo := filter (fun x =>
                             match x with
                             | (_, _, (_, t0), (d, _)) =>
                               match d with
                               | None => true
                               | Some v =>             
                                    ltb t (t0 + v) end end) rs.

Definition req_info_delete_complete (ls: compls_type) (res: Res_envs) :
  Res_envs := RE_reqs_UD (req_info_delete (completed ls)) res.

Definition req_info_delete_weakly_complete IM (ls: compls_type)
           (jenv: Job_envs) (res: Res_envs) :
  Res_envs := RE_reqs_UD (req_info_delete (weakly_completed IM ls jenv)) res.

Definition lock_info_delete_complete (ls: compls_type) (res: Res_envs) :
  Res_envs := RE_locks_UD (lock_info_delete (completed ls)) res.

Definition lock_info_delete_weakly_complete IM (ls: compls_type)
           (jenv: Job_envs) (res: Res_envs) :
  Res_envs := RE_locks_UD (lock_info_delete (weakly_completed IM ls jenv)) res.

(*
Definition req_delete (j: job_id) (rs: list ReqInfo) :
  list ReqInfo := filter (fun x => match x with
                         | (_, (j0, _, _), _) => negb (T_eqb j0 j) end) rs.
*)
(*
Definition preempt_complete IM (ls: compl_type) (*jenv: Job_envs*)
           (cenv: Core_envs) :
  RS Core_envs := 
(*           (env: JEnv) (c: core_id) (cenv: CEnv) : CEnv := *)
(*  let f := InList (map fst (JE_job (filter_complete jenv))) in *)
  cond_preempt_allI IM (completed ls) cenv.

Definition delete_complete (ls: compl_type) (jenv: Job_envs) : Job_envs :=
  filter_complete ls jenv.
*)

(*
  let ls := map fst (filter_completed env) in
  match (findE cenv c) with
  | None => cenv
  | Some x => match (ci_job x) with
              | None => cenv
              | Some j => if (inList ls j)
                          then updateF cenv c preempt_job
                          else cenv end end.                              

Definition IQM_preempt_comp (env: JEnv) (cenv: CEnv)
           (cs: list core_id) : CEnv :=
  fold_right (preempt_comp env) cenv cs.
*)


(*
Definition preempt_blocked (env: JEnv) (c: core_id) (cenv: CEnv) : CEnv :=
  let ls := map fst (filter_blocked env) in
  match (findE cenv c) with
  | None => cenv
  | Some x => match (ci_job x) with
              | None => cenv
              | Some j => if (inList ls j)
                          then updateF cenv c preempt_job
                          else cenv end end.                              

Definition IQM_preempt_blocked (env: JEnv) (cenv: CEnv)
           (cs: list core_id) : CEnv :=
  fold_right (preempt_blocked env) cenv cs.
*)

(**** Delete completed jobs ****************************************)

(* needs to be applied *after* received service update. 
   1. preempt completed jobs from the executing jobs 
   1. remove them from the environment
*)
(*   
Definition preempt_completed_job (env: JEnv)
           (c: Core_info) : Core_info :=
    match (findP env (ci_job c)) with
    | Some ji => if pending ji then c else preempt_job c 
    | None => c end.              

(* for 1 *)
Definition map_preempt_complete (env: JEnv) (cenv: CEnv) : CEnv :=
  mapE (preempt_completed_job env) cenv.

(* for 2 *)
Definition delete_completed_jobs (env: JEnv) : JEnv :=
  filter (fun x => completed (snd x)) env.  
*)


(************************************************************************)

Definition cluster_task_exchange {V} 
           (env: TEnv (clus_id -> option V)) :
  clus_id -> task_id -> option V := map_fun_env env.

Definition cluster_task_switch {V} (F: clus_id -> task_id -> V -> V)
           (env: LEnv (task_id -> V)) : LEnv (task_id -> V) :=
  env_map_upd F env.

Definition cluster_task_list_switch (F: LEnv (task_id -> list aff_id) ->
                          list task_id -> clus_id -> task_id -> list aff_id)
           (l: clus_id) (ts: list task_id)
           (env: LEnv (task_id -> list aff_id))
           : LEnv (task_id -> list aff_id) :=
  env_map_upd_list (F env ts) l ts env.

(*  
  MapToEnv (map_fun_env env) (present_tasks IM).
*)

(* DOES NOT REALLY WORK!!
updates Cluster_info, based on 1) active task shift and 2) budget
   update *)
(*
Definition abs_cluster_switch_update' (tenv: Task_envs) 
          (newacts: clus_id -> task_id -> list aff_id -> list aff_id) 
(*          (newacts: Clus_info -> task_id -> list aff_id) *)
(*           (flbdg: Task_envs -> list task_id ->
                   clus_id -> task_id -> option time) *)
           (l: clus_id) (lenv: Clus_envs) : Clus_envs :=
  let tenv2 := TE_budget tenv 
(*  match (Clus_info_map lenv l) with
  | None => lenv
  | Some ci => *)
    (* new active tasks in the cluster *)
    in let acts1 := cluster_task_switch newacts (LE_active lenv)
    (* the (resetted) remaining budgets for the new active tasks *)  
    in let tbg1 := cluster_task_exchange tenv2 l
    in match lenv with
    | L_envs x2 x3        
      => L_envs acts1 (updateE l tbg1 x3) end.
*)

Definition reset_task_used_budget 
(*          (newacts: clus_id -> task_id -> list aff_id -> list aff_id) *)
(*          (newacts: Clus_info -> task_id -> list aff_id) *)
(*           (flbdg: Task_envs -> list task_id ->
                   clus_id -> task_id -> option time) *)
           (l: clus_id) (* tp: task_id * (clus_id -> option duration) *)
           (t: task_id) (lenv: LEnv (task_id -> nat)) :
  LEnv (task_id -> nat) :=
  let nff := fun ff tsk => if T_eqb tsk t then 0 else (ff tsk)
  in updateF l nff lenv.                                                        

(* reset the task zero-budgets *)
Definition fold_reset_task_used_budget (ts: list task_id) (l: clus_id)
           (lenv: LEnv (task_id -> nat)) :
  LEnv (task_id -> nat) :=
  fold_right (reset_task_used_budget l) lenv ts.

Definition fold2_reset_task_used_budget IM 
           (ts: list task_id) (lenv: LEnv (task_id -> nat))  :
  LEnv (task_id -> nat) :=
  fold_right (fold_reset_task_used_budget ts) lenv (present_clusters IM).



(* IN PROGRESS -
updates Cluster_info, based on 1) active task shift and 2) used budget
   update *)
Definition abs_cluster_switch_update (IM: ImmS) 
            (F: LEnv (task_id -> list aff_id) ->
                          list task_id -> clus_id -> task_id -> list aff_id)
(*          (newacts: clus_id -> task_id -> list aff_id -> list aff_id) *)
(*          (newacts: Clus_info -> task_id -> list aff_id) *)
(*           (flbdg: Task_envs -> list task_id ->
                   clus_id -> task_id -> option time) *)
           (tenv: Task_envs) (l: clus_id) (lenv: Clus_envs) : Clus_envs :=
  let lenv2 := LE_budget lenv                       
  in let tenv2 := TE_budget tenv                       
  in let ts := zero_budget_tasks IM lenv2 tenv2 l
  in let gg := fold2_reset_task_used_budget IM ts    
  in let ff := cluster_task_list_switch F l ts
  in LE_budget_UD gg (LE_active_UD ff lenv).                                         

(*
Definition replenish_task_budget (tenv: Task_envs)
(*          (newacts: clus_id -> task_id -> list aff_id -> list aff_id) *)
(*          (newacts: Clus_info -> task_id -> list aff_id) *)
(*           (flbdg: Task_envs -> list task_id ->
                   clus_id -> task_id -> option time) *)
           (l: clus_id) (* tp: task_id * (clus_id -> option duration) *)
           (lenv: Clus_envs) : Clus_envs :=
  let lenv2 := LE_budget lenv
(*  in let t := fst tp
  in let tf := snd tp  *)
  in let nf := fun t0 =>
     match (findE lenv2 l, findE (TE_budget tenv) t0) with 
     | (Some lf, Some tf) => match lf t0 with
                 | Some x => if T_eqb x 0
                          then tf l
                          else Some x
                 | _ => None end
     | _ => None
     end                   
  in let ff := updateE l nf  
  in LE_budget_UD ff lenv.                                         
*)


(* updates the active tasks *)
Definition fold_abs_cluster_switch_update IM 
            (F: LEnv (task_id -> list aff_id) ->
                list task_id -> clus_id -> task_id -> list aff_id)
            (tenv: Task_envs) (lenv: Clus_envs) : Clus_envs :=
  fold_right (abs_cluster_switch_update IM F tenv) lenv (present_clusters IM).


(*
(* reset the task zero-budgets *)
Definition fold_replenish_task_budget IM (tenv: Task_envs) 
            (lenv: Clus_envs) : Clus_envs :=
  fold_right (replenish_task_budget tenv) lenv (present_clusters IM).
*)

(******** TDMA budget manager ***************************************)
(*
  updares the TDMA task budgets. 
  This involves three sequential actions.
  1. update remaining task budgets
  2. switch active tasks, if needed (for empty budgets)
  3. reset empty budgets
*)

(* for 1: update the remaining budget for running tasks in
   Cluster_info *)
Definition update_task_rem_budget 
           (d: duration) (c: task_id -> duration) :
  task_id -> duration :=
  fun tsk => 
  match c tsk with | z => (z + d)%nat end.

(* for 1: map update (for all tasks) *)
Definition map_update_task_rem_budget
           (d: duration) (cenv: LEnv (task_id -> duration)) :
  LEnv (task_id -> duration) :=
  mapE (update_task_rem_budget d) cenv.

Definition TDMA_update_task_rem_budget
           (tm: TimeMod) (cenv: Clus_envs) : Clus_envs :=
  LE_budget_UD (map_update_task_rem_budget (TM_last tm)) cenv.


(**********************************************************************)

(*                                 
  let tenv2 := TE_budget tenv 
(*  match (Clus_info_map lenv l) with
  | None => lenv
  | Some ci => *)
    (* new active tasks in the cluster *)
    in let acts1 := cluster_task_switch newacts (LE_active lenv)
    (* the (resetted) remaining budgets for the new active tasks *)  
    in let tbg1 := cluster_task_exchange tenv2 l
    in match lenv with
    | L_envs x2 x3        
      => L_envs acts1 (updateE l tbg1 x3) end.
*)

(*
Definition abs_cluster_switch_update IM (tenv: Task_envs) 
           (newacts: Clus_info -> list task_id)
(*           (flbdg: Task_envs -> list task_id ->
                   clus_id -> task_id -> option time) *)
           (l: clus_id) (lenv: Clus_envs) : Clus_envs :=
  let tenv2 := TE_budget tenv in
  match (Clus_info_map lenv l) with
  | None => lenv
  | Some ci =>
    (* new active tasks in the cluster *)
    let acts1 := newacts ci
    (* the (resetted) remaining budgets for the new active tasks *)  
    in let tbg1 := flbdg tenv acts1 l
    in match lenv with
    | L_envs x2 x3        
      => L_envs (updateE l acts1 x2) (updateE l tbg1 x3) end end.
*)
(*
(* updates Cluster_info, based on 1) active task shift and 2) budget
   update *)
Definition abs_cluster_switch_update (tenv: Task_envs) 
           (newacts: Clus_info -> list task_id)
           (flbdg: Task_envs -> list task_id -> clus_id -> option time)
           (ci: clus_id) (l: Clus_info) : Clus_info :=
    let acts1 := newacts l in
    let tbg1 := flbdg tenv acts1 ci in
    match l with
    | CLS x1 _ _ => CLS x1 acts1 tbg1 end.
*)


(* NOT USED  *****************************************)
(*
(* NOT GOOD -
abstractly: switch task to the next in the cluster list, if the
   remaining budget is zero; then reset the remaining budget to the
   full one for the new task, and preempts the job *)
Definition abs_gen_shift_act_task_one' IM (tenv: Task_envs) 
           (clup: Task_envs -> clus_id -> Clus_envs -> Clus_envs)
           (PrAUp: Time_envs -> Core_envs -> list core_id ->
              RS (Time_envs * Core_envs))
(*           (tm: TimeMod) (senv: Sched_envs) (penv: CSec_envs) *)
           (l: clus_id) (ti: task_id)
           (xenv: Time_envs * Core_envs * Clus_envs) :
  RS (Time_envs * Core_envs * Clus_envs) :=
(*  let ct := TM_time tm in *)
  let lenv := snd xenv                
  in let cenv := snd (fst xenv)
  in let tmenv := fst (fst xenv)
(*  in let ps := last_sched_info senv penv *)                     
  in let FF := PrAUp tmenv cenv 
(*            full_preempt_and_update_list ct ps tmenv cenv *)         
  in match (Clus_info_map lenv l) with
  | None => Error _ None
  | Some ci =>             
    match (L_budget ci ti) with
    | None => Ret xenv
    | Some rb =>
      if eqb rb 0
            (* update wrt task *) 
      then let lenv1 := clup tenv l lenv
            (* preempt wrt to task *)                 
           in let cs := A_cluster2cores IM l
           in RS_Bind (FF cs) (fun denv => RS_Ret (denv, lenv1))          
      else Ret xenv end end.                        


(* IN PROGRESS - 
abstractly: switch task to the next in the cluster list, if the
   remaining budget is zero; then reset the remaining budget to the
   full one for the new task *)
Definition abs_gen_shift_act_task_one IM (tenv: Task_envs) 
           (clup: task_id -> clus_id -> Clus_envs -> Clus_envs)
           (PrAUp: Time_envs -> Core_envs -> list core_id ->
              RS (Time_envs * Core_envs))
(*           (tm: TimeMod) (senv: Sched_envs) (penv: CSec_envs) *)
           (l: clus_id) (ti: task_id)
           (xenv: Time_envs * Core_envs * Clus_envs) :
  RS (Time_envs * Core_envs * Clus_envs) :=
(*  let ct := TM_time tm in *)
  let lenv := snd xenv                
  in let cenv := snd (fst xenv)
  in let tmenv := fst (fst xenv)
(*  in let ps := last_sched_info senv penv *)                     
  in let FF := PrAUp tmenv cenv 
(*            full_preempt_and_update_list ct ps tmenv cenv *)         
  in match (Clus_info_map lenv l) with
  | None => Error _ None
  | Some ci =>             
    match (L_budget ci ti) with
    | None => Ret xenv
    | Some rb =>
      if eqb rb 0
            (* update wrt task *) 
      then let lenv1 := clup ti l lenv
            (* preempt wrt to task. better cut this out, 
               and apply preempt_task_blocked afterwards *)                 
           in let cs := A_cluster2cores IM l
           in RS_Bind (FF cs) (fun denv => RS_Ret (denv, lenv1))          
      else Ret xenv end end.                        
*)
(********************************************************************)


(*
(* OLD -
abstractly: switch task to the next in the cluster list, if the
   remaining budget is zero; then reset the remaining budget to the
   full one for the new task, and preempts the job *)
Definition abs_gen_shift_act_task_one IM (tenv: Task_envs) 
           (clup: Task_envs -> clus_id -> Clus_envs -> Clus_envs)
           (tm: TimeMod) (senv: Sched_envs) (penv: CSec_envs)
           (l: clus_id) (ti: task_id)
           (xenv: Time_envs * Core_envs * Clus_envs) :
  RS (Time_envs * Core_envs * Clus_envs) :=
  let ct := TM_time tm
  in let lenv := snd xenv                
  in let cenv := snd (fst xenv)
  in let tmenv := fst (fst xenv)
  in let ps := last_sched_info senv penv                      
  in let FF := full_preempt_and_update_list ct ps tmenv cenv          
  in match (Clus_info_map IM lenv l) with
  | None => Error _ None
  | Some ci =>             
    match (L_budget ci ti) with
    | None => Ret xenv
    | Some rb =>
      if eqb rb 0 
      then let lenv1 := clup tenv l lenv  
           in let cs := cluster_cores (L_cluster ci) 
           in RS_Bind (FF cs) (fun denv => RS_Ret (denv, lenv1))          
      else Ret xenv end end.                        


(* OLD. NEEDED? *)
Definition abs_minimal_shift_act_task_one IM (tenv: Task_envs) 
           (clup: Task_envs -> clus_id -> Clus_envs -> Clus_envs)
     (* (tm: TimeMod) (renv: Res_envs) (senv: Sched_envs) (penv: CSec_envs) *)
           (l: clus_id) (ti: task_id)
           (xenv: Time_envs * Core_envs * Clus_envs) :
  RS (Time_envs * Core_envs * Clus_envs) :=
(*  let ct := TM_time tm *)
  let lenv := snd xenv                
  in let cenv := snd (fst xenv)
  in let tmenv := fst (fst xenv)
(*  in let ps := base_sched_info ct senv penv renv *)                    
  in let FF := minimal_preempt_and_update_list tmenv cenv          
  in match (Clus_info_map IM lenv l) with
  | None => Error _ None
  | Some ci =>             
    match (L_budget ci ti) with
    | None => Ret xenv
    | Some rb =>
      if eqb rb 0 
      then let lenv1 := clup tenv l lenv  
           in let cs := cluster_cores (L_cluster ci) 
           in RS_Bind (FF cs) (fun denv => RS_Ret (denv, lenv1))          
      else Ret xenv end end.                        


Definition abs_gen_shift_act_task IM (tenv: Task_envs) 
           (clup: Task_envs -> clus_id -> Clus_envs -> Clus_envs) 
           (tm: TimeMod) (renv: Res_envs) (senv: Sched_envs) (penv: CSec_envs)
           (l: clus_id)
           (tmenv: Time_envs) (lenv: Clus_envs) (cenv: Core_envs) :
  RS (Time_envs * Core_envs * Clus_envs) := 
  fold_rightRS (abs_gen_shift_act_task_one IM tenv clup tm renv senv penv l)
               (tmenv, cenv, lenv) (present_tasks IM).


Definition abs_minimal_shift_act_task IM (tenv: Task_envs) 
           (clup: Task_envs -> clus_id -> Clus_envs -> Clus_envs) 
  (*  (tm: TimeMod) (renv: Res_envs) (senv: Sched_envs) (penv: CSec_envs) *)
           (l: clus_id)
           (tmenv: Time_envs) (lenv: Clus_envs) (cenv: Core_envs) :
  RS (Time_envs * Core_envs * Clus_envs) := 
  fold_rightRS (abs_minimal_shift_act_task_one IM tenv clup l)
               (tmenv, cenv, lenv) (present_tasks IM).

*)


(**********************************************************************)
(*
(* retrieve full task budget *)
Definition default_full_active_task_budget IM 
           (tenv: Task_envs)
           (acts: list task_id) (c: clus_id) (ti: task_id) : option time := 
   let ww := Task_info_map IM tenv  
   in match (InList acts ti) with
   | false => None      
   | true => match ww ti with 
               | Some v => T_budget v c
               | _ => None end end.
(** for 2: shift active task (for TDMA) *)
Definition TDMA_shift (cl: Clus_info) : list task_id :=
  match cl with L_info cl acts _ =>
    match acts with          
    | k :: ks => (nextL (cluster_tasks cl) k) ++ ks 
    | _ => nil end end.
*)

(*
Definition update_task_rem_budget 
           (d: duration) (c: Cluster_info) : Cluster_info :=
  match c with
  | CLS x1 x2 y2rb =>
    let w := match y2rb with
             | Some z => Some (z - d)
             | _ => None end in                  
    CLS x1 x2 w end.

(* for 1: map update *)
Definition map_update_task_rem_budget
           (d: duration) (cenv: LEnv) : LEnv :=
  mapE (update_task_rem_budget d) cenv.

(** for 2: shift active task (for TDMA) *)
Definition TDMA_shift (cl: Cluster_info) : list task_id :=
  match cl with CLS cl acts _ =>
    match acts with          
    | k :: ks => (nextL (cluster_tasks cl) k) ++ ks 
    | _ => nil end end.
*)


(*
Definition default_full_active_task_budget
           (tenv: Task_envs)
           (acts: list task_id) (c: clus_id) (ti: task_id) : option time := 
(*   let ww := Task_info_map tenv  *)
   in match (InList acts ti) with
   | nil => None      
   | x :: _ => match ww x with 
               | Some v => T_budget v c
               | _ => None end end.
*)
(*
(* retrieve full task budget *)
Definition default_full_active_task_budget (tenv: Task_envs)
           (acts: list task_id) : clus_id -> option time := fun c => 
   match (findH tenv acts) with
   | Some v => task_budget v c
   | _ => None end.
*)
(*
Definition cluster_switch_update IM (tenv: Task_envs) 
            (ci: clus_id) (lenv: Clus_envs) : Clus_envs :=
  abs_cluster_switch_update IM tenv TDMA_shift
                            (default_full_active_task_budget IM) ci lenv.

Definition shift_act_task IM (tenv: Task_envs) (ci: clus_id) 
           (lenv: Clus_envs) (cenv: Core_envs) : Clus_envs * Core_envs :=
  abs_shift_act_task IM tenv (cluster_switch_update IM) ci lenv cenv.

Definition TDMA_switch_act_tasks IM (tenv: Task_envs) (lenv: Clus_envs)
           (cenv: Core_envs) : Clus_envs * Core_envs :=
  let ls := present_clusters IM
  in let f := fun x y => shift_act_task IM tenv x (fst y) (snd y) 
  in fold_right f (lenv, cenv) ls.

*)
(*** Adding lock requests *********************************************)

(*
Definition format_ReqMs (rm: ReqMs) : list (res_id * sec_id) :=
  match rm with LReq rs z => map (fun x => (x, z)) rs end.

Definition format_SEntry (te: time * SEntry) :
  list (core_id * job_id * (time * (res_id * sec_id))) :=
  match te with
  | (t, ENT c j rm) => map (fun x => (c, j, (t, x))) (format_ReqMs rm) end.  

Definition format_SEntry_list (t: time) (es: list SEntry) :
  list (time * SEntry) := map (fun x => (t, x)) es.

Definition format_SEntries (es: entries_type) :
  list (core_id * job_id * (time * (res_id * sec_id))) :=
  concat (concat (map (fun x => let ls := format_SEntry_list (fst x) (snd x)
                in map format_SEntry ls) es)). 
*)
(*
Variable suspending_policy : task_id -> core_id ->
                             list (res_id * sec_id) -> bool. 
*)

(* Variable list_max : list nat -> nat. *)

Definition compute_new_core_service A
           (F : core_id -> list ReqContent ->
                time -> time -> duration) 
           (es: list ReqContent) (curr_t prec_t: time)
           (c: core_id) : time :=
  let spd := A_core_speed A (A_core2cluster A c)
  in let t := option_default 0 (list_minP (map fst es)) 
  in let d1 := t - prec_t
  in let srv1 := d1 * spd
  in let srv2 := F c es prec_t curr_t
  in srv1 + srv2.                            
                      

Definition update_rec_service 
           (F : core_id -> list ReqContent ->
                time -> time -> duration) 
           (renv: list ReqInfo) (curr_t prec_t: time)
           (cenv3: CEnv (option job_id)) 
           (c: core_id) (env: JEnv time) : RS (JEnv time) := 
  match (findE cenv3 c) with
  | Some mi =>   
     Ret match mi with 
         | None => env 
         | Some j => let rs := job_requests renv j
                     in let es := map snd (map snd (reformat_ReqInfos rs))    
                     in let ns := F c es curr_t prec_t 
           in updateF j (fun x => (ns + x)%nat) env end
  | _ => Error _ None end.

Definition fold_update_rec_service IM 
           (F : core_id -> list ReqContent ->
                time -> time -> duration) 
           (renv: list ReqInfo) (curr_t prec_t: time)
           (cenv3: CEnv (option job_id)) 
           (env: JEnv time) : RS (JEnv time) :=
  fold_rightRS (update_rec_service F renv curr_t prec_t cenv3)
               env (present_cores IM).

Definition TM_update_rec_service IM
           (F : core_id -> list ReqContent ->
                time -> time -> duration) 
           (tm: TimeMod) (renv: Res_envs)           
           (cenv: Core_envs)
           (env: Time_envs) : RS (Time_envs) :=
  let cenv3 := CE_job cenv
  in TJE_service_MUD _
         (fold_update_rec_service IM F (RE_reqs renv)  
                                       (TM_time tm)
                                       (TM_previous tm)
                                       cenv3) env.

Definition JEnv_update_rec_service IM
           (F : core_id -> list ReqContent ->
                time -> time -> duration) 
           (tm: TimeMod) (renv: Res_envs)           
           (cenv: Core_envs)
           (env: Job_envs) : RS (Job_envs) :=
  JE_time_MUD _ (TM_update_rec_service IM F tm renv cenv) env.

(*                          

Definition compute_new_core_service A
           (F : core_id -> list ReqContent ->
                time -> time -> duration) 
           (es: list ReqContent) (curr_t prec_t: time)
           (* cenv1: CEnv (option task_id) *) (cenv: Core_envs)
                                                 (* CEnv duration) *)
            (c: core_id) : time :=
  let spd := A_core_speed A (A_core2cluster A c)
  in match (Core_info_map cenv c) with
     | None => 0  
     | Some ci =>
       match C_job ci with
       | None => 0
       | Some _ =>
         let srv0 := C_service ci in
         match (list_minP (map fst es)) with
         | Some t =>   
           let d1 := t - prec_t
           in let srv1 := d1 * spd 
(*         in let d2 := curr_t - max t prec_t
         in let ls := map snd es                   *)
           in let srv2 := F c es prec_t curr_t
           in srv0 + srv1 + srv2                            
(*       if suspending_policy t c ls then (s + d1) else (s + d2) *)
         | _ => srv0 + (curr_t - prec_t) * spd             
   end end end.                     

*)

(********************************************************************)
(** WRONG, NOT NEEDED, service update managed together with preemption *)

(* IMPORTANT NOTE: we update job service ONLY when we preempt;
   cumulative service for running jobs should be defined by referring
   to core info *)
(*
Definition update_job_rec_service (* cenv: CEnv *)
           (cenv3: CEnv (option job_id)) (cenv4: CEnv duration)
           (c: core_id) (env: JEnv time) : RS (JEnv time) := 
(*  let t := C_service ci 
  in let mi := C_job ci in *)
  match (findE cenv3 c, findE cenv4 c) with
  | (Some mi, Some serv) =>   
     Ret match mi with 
         | None => env 
         | Some j => updateF j (fun x => x + serv) env end
  | _ => Error _ None end.

Definition fold_update_job_rec_service 
           (cenv3: CEnv (option job_id)) (cenv4: CEnv duration)
           (env: JEnv time) : RS (JEnv time) :=
  fold_rightRS (update_job_rec_service cenv3 cenv4) env (map fst cenv3).

Definition TM_update_job_rec_service 
           (cenv: Core_envs)
           (env: Time_envs) : RS (Time_envs) :=
  let cenv3 := CE_job cenv
  in let cenv4 := CE_service cenv
  in TJE_service_MUD _ (fold_update_job_rec_service cenv3 cenv4) env.

(*************************************************************************)


Definition compute_new_core_service A
           (F : core_id -> list ReqContent ->
                time -> time -> duration) 
           (es: list ReqContent) (curr_t prec_t: time)
           (* cenv1: CEnv (option task_id) *) (cenv: Core_envs)
                                                 (* CEnv duration) *)
            (c: core_id) : time :=
  let spd := A_core_speed A (A_core2cluster A c)
  in match (Core_info_map cenv c) with
     | None => 0  
     | Some ci =>
       match C_job ci with
       | None => 0
       | Some _ =>
         let srv0 := C_service ci in
         match (list_minP (map fst es)) with
         | Some t =>   
           let d1 := t - prec_t
           in let srv1 := d1 * spd 
(*         in let d2 := curr_t - max t prec_t
         in let ls := map snd es                   *)
           in let srv2 := F c es prec_t curr_t
           in srv0 + srv1 + srv2                            
(*       if suspending_policy t c ls then (s + d1) else (s + d2) *)
         | _ => srv0 + (curr_t - prec_t) * spd             
   end end end.                     


(*
(* not needed *)
Definition compute_new_core_serviceM (cenv: Core_envs)
           (es: list (time * (res_id * sec_id)))
           (curr_t prec_t: time) (c: core_id) (j: job_id) : RS time :=
  let t := list_max (map fst es)
  in let d1 := t - prec_t
  in let d2 := curr_t - prec_t                    
  in let ls := map snd es                   
  in match (Core_info_map cenv c) with
     | None => Error _ None
     | Some ci => let s := C_service ci
       in match (C_task ci, C_job ci) with
          | (Some t, Some j0) => if T_eqb j0 j then 
                                  Ret (if suspending_policy t c ls
                                       then (s + d1) else (s + d2))
                                 else Error _ None  
          | _ => Error _ None  
          end end.                     

Definition compute_new_core_service
           (es: list (time * (res_id * sec_id))) (curr_t prec_t: time)
           (cenv1: CEnv (option task_id)) (cenv3: CEnv duration)
            (c: core_id) : time :=
  let t := list_max (map fst es)
  in let d1 := t - prec_t
  in let d2 := curr_t - prec_t                    
  in let ls := map snd es                   
  in match (findE cenv1 c, findE cenv3 c) with
     | (Some (Some t), Some s) =>
       if suspending_policy t c ls then (s + d1) else (s + d2)
     | _ => 0  
     end.                     
*)

Definition update_core_service A
           (F : core_id -> list ReqContent ->
                time -> time -> duration) 
           (es: list RReqInfo) (tm: TimeMod)  (*curr_t prec_t: time*)
           (c: core_id)
           (cenv: Core_envs) : Core_envs :=  
  let ls := k_filter_vs es c
  in let d1 := compute_new_core_service A F (map snd ls)
                                        (TM_time tm) (TM_previous tm)
                                        cenv c
  in CE_service_UD (fun _ => updateE c d1 (CE_service cenv)) cenv.         

Definition fold_update_core_service IM
           (F : core_id -> list ReqContent ->
                time -> time -> duration) 
           (es: list RReqInfo) (tm: TimeMod)  (*curr_t prec_t: time*)
           (cenv: Core_envs) : Core_envs :=  
  fold_right (update_core_service (IArch IM) F es tm) cenv (present_cores IM).   

Definition PM_update_core_service IM
           (F : core_id -> list ReqContent ->
                time -> time -> duration) 
           (rs: Res_envs) (tm: TimeMod)  (*curr_t prec_t: time*)
           (cenv: Core_envs) : Core_envs :=
  let es := reformat_ReqInfos (RE_reqs rs) 
  in fold_update_core_service IM F es tm cenv.


(*
Definition Envs_update_core_service IM
           (es: list RReqInfo) (tm: TimeMod)
           (cenv: Core_envs) : Core_envs :=
  CE_service_UD (fold_update_core_service IM es tm (CE_task cenv)) cenv.
*)  

*)

(*************************************************************************)

(* simply adding new lock reqs *)
Definition TL_add_lock_reqs IM 
           (larvs: entries_type) (sst: State) : State :=
  let t := TM_time (ST_tm sst)
  in let ls := input_SEntries t larvs
  in let ff := RE_reqs_UD (fun ys => ls ++ ys)   
  in ST_renv_UD IM ff sst.                                 

(*
(* NOT NEEDED: adding new lock reqs, updating the core service *)
Definition TL_add_lock_reqs_with_serv_upd IM (P: SchedPolicies)
           (larvs: entries_type) (tm: TimeMod) (sst: State) : State :=
  let t := TM_time (ST_tm sst)
  in let ls := input_SEntries t larvs
  in let xs := reformat_ReqInfos ls
  in let ff := RE_reqs_UD (fun ys => ls ++ ys)
  in let gg := fold_update_core_service IM (service_policy P) xs tm      
  in ST_renv_UD IM ff (ST_cenv_UD IM gg sst).                                 
*)
(*
Definition LockInfo' : Type :=
                         ((clus_id *
                                 option aff_id) * nat).      

  (((job_id * option res_id) *
                                (sec_id * time)) * 
                                (time *
                                 option aff_id * option LocalPol)).
*)

Definition delete_locks (ls: list Lock) (renv: list LockInfo) :
  list LockInfo :=
  filterE (fun x => negb (InList ls x)) renv.

Definition delete_reqs (ls: list Req) (renv: list ReqInfo) :
  list ReqInfo :=
  filterE (fun x => negb (InList ls x)) renv.

Definition delete_reqs_eq (renv ls: list ReqInfo) :
  list ReqInfo :=
  filter (fun x => negb (InList ls x)) renv.


(*
Definition delete_locks (ls: list Lock) (renv: list LockInfo) :
  list LockInfo :=
  fold_right delete_lock renv ls.

Definition delete_req (l: ReqInfo) (renv: list ReqInfo) :
  list ReqInfo :=
  filter (fun x => T_eqb x l) renv.

Definition delete_reqs (ls: list ReqInfo) (renv: list ReqInfo) :
  list ReqInfo :=
  fold_right delete_req renv ls.
*)

(* process release notifications *)
Definition TL_release_locks IM
           (exts: exits_type) (sst: State) : State :=
  let ls := input_Nots exts
  in let ff := RE_locks_UD (delete_locks ls)     
  in ST_renv_UD IM ff sst.


(* remove timers *)
Definition TL_delete_timers IM
            (sst: State) : State :=
  let t := TM_time (ST_tm sst) 
  in let ff := RE_locks_UD (timer_lock_info_delete t)     
  in ST_renv_UD IM ff sst.

(************************************************************************)
(* processing requests *)

Definition req2lockInfo (A: ReqInfo -> option aff_id)
           (B: ReqInfo -> option duration)
           (P: ReqInfo -> option LocalPol)
           (t: time) (ri: ReqInfo) : LockInfo :=
  match ri with
  | (j, r, d, (s, t1), (t0, c)) =>
                 (j, r, (s, t1), (d, (A ri, B ri, P ri))) end.
    
Definition map_req2lockInfo (A: ReqInfo -> option aff_id)
           (B: ReqInfo -> option duration)
           (P: ReqInfo -> option LocalPol)
           (t: time) (ri: list ReqInfo) : list LockInfo :=
  map (req2lockInfo A B P t) ri.

(* ???? PROBLEM: SOME CONFUSION BETWEEN COMPUTATION AND RETRIEVING.
       affinity should be computed from ALL the locks.
       similarly for blocktag. budget and shced info (local pol) are
       computed from the unconditional requests. *)
Definition process_unconditional_reqs 
           (A: ReqInfo -> option aff_id)
           (B: ReqInfo -> option duration)
           (P: ReqInfo -> option LocalPol)
           (t: time) (renv: Res_envs) : Res_envs :=
  let rs := filter UncondReq (RE_reqs renv)
  in let ls := map_req2lockInfo A B P t rs
  in let renv1 := RE_reqs_UD (delete_reqs (map fst rs)) renv
  in RE_locks_UD (fun ys => ls ++ ys) renv1.                               


(* IMPORTANT *)
Definition compute_conditional_reqs_full 
           (A: ReqInfo -> option aff_id)
           (B: ReqInfo -> option duration)
           (P: ReqInfo -> option LocalPol)
           (t: time) (renv: Res_envs) (j: job_id) :
  (list ReqInfo * list LockInfo) :=
  let rs := job_requests (RE_reqs renv) j
  in let ls := map_req2lockInfo A B P t rs
  in (rs, ls).                               

Definition compute_conditional_reqs2locks 
           (A: ReqInfo -> option aff_id)
           (B: ReqInfo -> option duration)
           (P: ReqInfo -> option LocalPol)
           (t: time) (rs: list ReqInfo) : list LockInfo :=
  map_req2lockInfo A B P t rs.                               

Definition compute_conditional_reqs 
           (A: ReqInfo -> option aff_id)
           (B: ReqInfo -> option duration)
           (P: ReqInfo -> option LocalPol)
           (t: time) (renv: Res_envs) (j: job_id) :
  list LockInfo :=
  snd (compute_conditional_reqs_full A B P t renv j).


(* for post-processing *)
Definition process_conditional_reqs 
           (A: ReqInfo -> option aff_id)
           (B: ReqInfo -> option duration)
           (P: ReqInfo -> option LocalPol)
           (t: time) (j: job_id) (renv: Res_envs) : Res_envs :=
  let rs := compute_conditional_reqs_full A B P t renv j
  in let renv1 := RE_reqs_UD (delete_reqs (map fst (fst rs))) renv
  in RE_locks_UD (fun ys => (snd rs) ++ ys) renv1.          

Definition JEnv_process_conditional_reqs 
           (A: ReqInfo -> option aff_id)
           (B: ReqInfo -> option duration)
           (P: ReqInfo -> option LocalPol)
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs) : Res_envs :=
  fold_right (process_conditional_reqs A B P (TM_time tm)) renv
             (present_jobs jenv).


(*
Definition req2lockInfo (t: time) (r: ReqInfo) : LockInfo :=
  match r with
  | (k, (_, s, _)) => (k, (s, t)) end.  

(* granting requests, turning them into locks *)
Definition grant_reqs (t: time) (rs: list ReqInfo)
           (renv: Res_envs) : Res_envs :=
  let ls := map (req2lockInfo t) rs
  in let renv1 := RE_reqs_UD (delete_reqs rs) renv
  in RE_locks_UD (fun ys => ls ++ ys) renv1.                            
*)                          

(*           
           (w: res_id * (NotMs * duration))
           (renv: REnv (option (job_id * time))) :
             REnv (option (job_id * time)) :=
  updateF (fst w) (fun _ => None) renv.  

Definition full_delete_reling 
           (w: res_id * (NotMs * duration))
           (renv: Res_envs) : Res_envs :=
  RE_locked_UD (delete_reling w)
  (RE_hist_UD (update_reling_hist w) renv).             
  
Definition delete_reling_update (serv: JEnv time) (t: time)
           (x: res_id * option (time * NotMs)) (renv: Res_envs) : Res_envs :=   
  let w := rel_notif_info serv t x
  in match w with
     | Some z => full_delete_reling z renv
     | _ => renv end.                          


(* adding new lock reqs, updating the core service *)
Definition TL_release_locks IM (P: SchedPolicies)
           (exts: exits_type) (tm: TimeMod) (sst: State) : State :=
  let ls := input_Nots exts
  in let ff := RE_reqs_UD (fun ys => ls ++ ys)
  in let gg := fold_update_core_service IM (service_policy P) xs tm      
  in ST_renv_UD IM ff (ST_cenv_UD IM gg sst).                                 
*)

(*                 
           (cenv: Core_envs) : Core_envs :=
           : RS (Job_envs) := 
 (es:  list RReqInfo) (tm: TimeMod)
           (cenv: Core_envs) : Core_envs :=
*)

(*

(* instr_lock_reqs *)
Definition ReqMs2ReqInfos 
               (curr_t: time) (serv: duration) (j: job_id) (rm: ReqMs) :
  list ReqInfo := (* (list ReqMs * (time * duration)) := *)
  match rm with
  | LReq rs z =>
    map (fun x => ((j, x), (z, (curr_t, serv)))) rs end.        

Definition TmSEntries2ReqInfos (curr_t prec_t: time)
           (serv: duration) (e: entry_type) : list ReqInfo :=
  match e with
  | (t, ls) => let serv1 := serv + (t - prec_t)  
               in concat (map (SEntry2ReqInfos curr_t serv1) ls) end.    

Definition SEntries2ReqInfos (es: entries_type) (curr_t prec_t: time)
           (serv: duration) : list ReqInfo :=
   concat (map (TmSEntries2ReqInfos curr_t prec_t serv) es).




(* instr_lock_reqs *)
Definition SEntry2ReqInfos 
               (curr_t: time) (serv: duration) (rm: SEntry) :
  list ReqInfo := (* (list ReqMs * (time * duration)) := *)
  match rm with
  | ENT j (LReq rs z) =>
    map (fun x => ((j, x), (z, (curr_t, serv)))) rs end.        

Definition TmSEntries2ReqInfos (curr_t prec_t: time)
           (serv: duration) (e: entry_type) : list ReqInfo :=
  match e with
  | (t, ls) => let serv1 := serv + (t - prec_t)  
               in concat (map (SEntry2ReqInfos curr_t serv1) ls) end.    

Definition SEntries2ReqInfos (es: entries_type) (curr_t prec_t: time)
           (serv: duration) : list ReqInfo :=
   concat (map (TmSEntries2ReqInfos curr_t prec_t serv) es).

(*
Definition instr_lock_reqs (x: option (time * list ReqMs))
           (prev_t: time) (serv: duration) :
  option ReqInfo := (* (list ReqMs * (time * duration)) := *)
  match x with
  | Some w => let t0 := fst w
              in let d1 := t0 - prev_t
              in let d2 := serv + d1                                
                 in Some (snd w, (t0, d2)) 
  | _ => None end.                       

Definition update_history (h: list ReqInfo)
           (x: option (list ReqMs * (time * duration))) : list ReqInfo := 
  match (x, h) with
  | (Some w, a1) => w :: a1     
  | _ => h end.  

Check new_lock_reqs.
*)

(* add lock requests, also updates access history *)
Definition add_lock_reqs_base (es: entries_type) (curr_t prec_t: time)
           (serv: duration) (jrenv: list ReqInfo) : list ReqInfo :=
  (SEntries2ReqInfos ) ++ jrenv                       

           (nlrs: option (time * list ReqMs))
           (prev_t: time) (ji: Lock_info) (serv: time) :
   Lock_info :=
(*  let nlrs := new_lock_reqs larvs j *)
  let nlrs1 := instr_lock_reqs nlrs prev_t serv       
  in match ji with 
     | LJ_info w1 w2 w3 w4 =>
       LJ_info nlrs1 w2 (update_history w3 nlrs1) w4 end. 

Definition add_lock_reqs (larvs: larvs_type) (se: JEnv duration) 
           (prev_t: time) (j: job_id) (ji: Lock_info) :
  RS (job_id * Lock_info) :=
   let nlrs := new_lock_reqs larvs j
   in match (findE se j) with
      | Some x => OK _ (j, add_lock_reqs_base nlrs prev_t ji x)
      | _ => Error _ None end.               

(*
(* add lock requests, also updates access history *)
Definition add_lock_reqs_base (larvs: larvs_type)
           (prev_t: time) (j: job_id) (ji: Lock_info) (serv: time) :
   Lock_info :=
  let nlrs := new_lock_reqs larvs j
  in let nlrs1 := instr_lock_reqs nlrs prev_t serv       
  in match ji with 
     | LJ_info w1 w2 w3 w4 =>
       LJ_info nlrs1 (update_history w2 nlrs1) w3 w4 end. 

Definition add_lock_reqs (larvs: larvs_type) (se: JEnv duration) 
           (prev_t: time) (j: job_id) (ji: Lock_info) :
   option Lock_info := 
   option_Bind (findE se j)
               (fun x => Ret (add_lock_reqs_base larvs prev_t j ji x)). 
*)

(* updates the job env by adding all the new lock requests *)
Definition TL0_add_lock_reqs (larvs: larvs_type) (tm: TimeMod)
           (env: Job_envs) : RS (JEnv Lock_info) :=
  let prev_t := TM_previous tm
  in let jse := TJE_service (JE_time env)
  in let jlo := JE_lock env                           
     in fold_rightRS (fun x ys =>
           match (add_lock_reqs larvs jse prev_t (fst x) (snd x)) with 
           | OK _ w => OK _ (w :: ys) | _ => Error _ None end) nil jlo.

Definition TL1_add_lock_reqs (larvs: larvs_type) (tm: TimeMod)
           (env: Job_envs) : RS (Job_envs) := 
  JE_lock_MUD _ (fun _ => TL0_add_lock_reqs larvs tm env) env.

(*
     in map (fun x => (fst x,
                    add_lock_reqs larvs jse prev_t (fst x) (snd x))) jlo.
*)

(*************************************************************************)
(* computes the service received during the last slice; if the job has
   queued a request, we assume it has not been receiving service since
   then
 *)
Definition compute_core_rec_service {T} (pt: option (time * T))
           (prev_t sl_dur: time) : time :=
  match pt with
  | None => sl_dur
  | Some x => (fst x) - prev_t 
  end.            

Definition update_core_rec_service_base (larvs: larvs_type)
           (prev_t sl_dur: time) (ji: option job_id)
           (dd: duration) : duration :=
  match ji with
  | None => dd
  | Some x => let pt := new_lock_reqs larvs x  
              in compute_core_rec_service pt prev_t sl_dur end.           

Definition update_core_rec_service (larvs: larvs_type)
           (prev_t sl_dur: time) (cenv3: CEnv (option job_id))
           (cenv4: CEnv duration) : CEnv duration :=
  map2Ef (update_core_rec_service_base larvs prev_t sl_dur) cenv3 cenv4. 


Definition Envs_update_core_rec_service (larvs: larvs_type)
           (tm: TimeMod) (cenv: Core_envs) : Core_envs :=
  let prev_t := TM_previous tm
  in let sl_dur := TM_last tm 
  in let cenv3 := CE_job cenv                           
  in CE_service_UD (update_core_rec_service larvs prev_t sl_dur cenv3) cenv.

(*
Definition update_core_rec_service (larvs: larvs_type)
           (prev_t sl_dur: time) (ci: Core_info): Core_info :=
  match ci with
  | CFI x1 x2 (TJI j t) _ =>
    match j with
    | None => ci
    | Some i => let pt := new_lock_reqs larvs i in 
                let nb := compute_core_rec_service pt prev_t sl_dur in
                CFI x1 x2 (TJI j t) nb end end.
*)

*)

(*********** Computation of budgets and priorities *****)

(******* update job remaining budget ************************************)

(*************************************************************************)
(* computes the service received during the last slice; if the job has
   queued a request, we assume it has not been receiving service since
   then
 *)
Definition update_core_budget 
           (sl_dur: time) (cenv3: CEnv (option job_id))
           (c: core_id) (cenv4: CEnv duration) : CEnv duration :=
  match (findE cenv3 c) with
  | (Some (Some x)) => updateF c (fun x => x + sl_dur) cenv4 
  | (Some None) => cenv4                                  
  | None => cenv4  (* would be error *)
  end.            
  
Definition fold_update_core_budget IM 
           (sl_dur: time) (cenv3: CEnv (option job_id))
           (cenv4: CEnv duration) : CEnv duration :=
  fold_right (update_core_budget sl_dur cenv3) cenv4 (present_cores IM). 


Definition Envs_update_core_budget IM 
           (tm: TimeMod) (cenv: Core_envs) : Core_envs :=
  let sl_dur := TM_last tm 
  in let cenv3 := CE_job cenv                              
  in CE_budget_UD (fold_update_core_budget IM sl_dur cenv3) cenv.


(*
Definition compute_core_budget {T} (pt: option (time * T))
           (prev_t sl_dur: time) : time :=
  match pt with
  | None => sl_dur
  | Some x => (fst x) - prev_t 
  end.            

Definition update_core_rec_service_base
           (prev_t sl_dur: time) (ji: option job_id)
           (dd: duration) : duration :=
  match ji with
  | None => dd
  | Some x => let pt := new_lock_reqs larvs x  
              in compute_core_rec_service pt prev_t sl_dur end.           

Definition update_core_rec_service (larvs: larvs_type)
           (prev_t sl_dur: time) (cenv3: CEnv (option job_id))
           (cenv4: CEnv duration) : CEnv duration :=
  map2Ef (update_core_rec_service_base larvs prev_t sl_dur) cenv3 cenv4. 


Definition Envs_update_core_rec_service (larvs: larvs_type)
           (tm: TimeMod) (cenv: Core_envs) : Core_envs :=
  let prev_t := TM_previous tm
  in let sl_dur := TM_last tm 
  in let cenv3 := CE_job cenv                           
  in CE_service_UD (update_core_rec_service larvs prev_t sl_dur cenv3) cenv.
*)

(*
Definition update_core_rec_service (larvs: larvs_type)
           (prev_t sl_dur: time) (ci: Core_info): Core_info :=
  match ci with
  | CFI x1 x2 (TJI j t) _ =>
    match j with
    | None => ci
    | Some i => let pt := new_lock_reqs larvs i in 
                let nb := compute_core_rec_service pt prev_t sl_dur in
                CFI x1 x2 (TJI j t) nb end end.
*)


(*

(* the used budget is increased by the last slice duration (provided 
   the job has a budget) *)
Definition update_job_used_budget (d: duration)
           (fbdg : JEnv (option duration))
           (mi: option job_id)
           (env: JEnv time) : JEnv time := 
     match mi with 
     | None => env 
     | Some j => match (findE fbdg j) with
                 | Some (Some _) =>     (* the job has a budget *)        
                   updateF j (fun x => (x + d)%nat) env
                 | _ => env
                 end end.

(* the update is made only in the executing jobs. Applied only to the
running jobs. *)
Definition map_update_job_used_budget 
           (tm: TimeMod) (cenv: CEnv (option job_id))
           (fbdg : JEnv (option duration))
           (bdgE: JEnv duration) : JEnv duration :=
  let lastSl := TM_last tm 
  in fold_right (update_job_used_budget lastSl fbdg) bdgE (map snd cenv).

Definition TM_update_job_used_budget (tm: TimeMod)
           (cenv: Core_envs) (jenv1: Sched_envs) (jenv: Time_envs) :
  Time_envs :=
  TJE_budget_UD (map_update_job_used_budget tm (CE_job cenv)
                (SJE_budget jenv1)) jenv.

*)


(***** Job priority update *********************************************)


(* defines a generic job policy based on Job_info information *)
(*
Definition compute_job_priority (env: Job_envs)
           (ff: Job_info -> option nat) :
  job_id -> option nat :=
     fun j: job_id => match Job_info_map env j with
                      | Some ji => ff ji
                      | None => None
                      end.                            

Definition Job_policy (JP: JPSpec) (tm: TimeMod) (env: Job_envs) :
  job_id -> option nat :=
  let infoE := Job_info_map env 
  in match JP with
     | FCFS => compute_job_priority env
                        (fun x => Some (sync_arrival x))
     | EDF => compute_job_priority env (fun x => Some (abs_deadline x))
     | LLF => compute_job_priority env (fun x => Some (laxity x t))
     | RR _ => compute_job_priority env last_ready
     end.                             
 *)

Definition compute_task_priority (PF: TaskPriority)
           (lenv: Clus_envs) (t: task_id) (ti: Task_info) :
  clus_id -> nat := PF lenv ti t.

Definition compute_task_full_budget (PF: TaskBudget)
           (lenv: Clus_envs) (t: task_id) (ti: Task_info) :
  clus_id -> option nat := PF lenv ti t.

Definition compute_job_priority IM (PF: JobPriority) (tm: TimeMod)
           (j: job_id) (ji: Job_info) : nat :=
  PF IM tm (J_job ji) (J_time ji) (job_task (ITasks IM) j) (J_cluster ji).

Definition compute_job_full_budget (T: Tasks) (PF: JobBudget)
           (j: job_id) (ji: Job_info) : option nat :=
  PF (J_job ji) (job_task T j) (J_cluster ji).

Definition compute_job_preempt_policy (T: Tasks) (PF: PreemptPolicy)
           (j: job_id) (ji: Job_info) : bool * bool :=
  PF (J_job ji) (J_time ji) (job_task T j) (J_cluster ji).

Definition compute_job_suspend_policy (T: Tasks) (PF: SuspendPolicy)
           (j: job_id) (ji: Job_info) : bool :=
  PF (J_job ji) (J_time ji) (job_task T j) (J_cluster ji).

Definition compute_job_affinity (T: Tasks) (PF: JobAffinity)
           (j: job_id) (ji: Job_info) : aff_id :=
  PF (J_job ji) (job_task T j) (J_cluster ji) (Some (J_affinity ji)).

Definition compute_job_cluster (T: Tasks) (PF: JobCluster)
           (lenv: Clus_envs) (j: job_id) (ji: Job_info) : clus_id :=
  PF lenv (J_job ji) (job_task T j) (J_cluster ji).

 
(*
map (fun x => (fst x, option_Bind (Job_info_map env (fst x))
                            (fun w => job_priority JP tm w)))
      (JE_job env).
*)

Definition SJ_update_task_priority IM (PF: TaskPriority)  
           (lenv: Clus_envs) (env: Task_envs) :
  TEnv (clus_id -> nat) :=
  let jf := Task_info_env0 IM env 
  in mapEf2 (compute_task_priority PF lenv) jf.                 

Definition SJ_update_task_full_budget IM (PF: TaskBudget)  
           (lenv: Clus_envs) (env: Task_envs) :
  TEnv (clus_id -> option nat) :=
  let jf := Task_info_env0 IM env 
  in mapEf2 (compute_task_full_budget PF lenv) jf.                 

Definition SJ_update_job_priority IM (PF: JobPriority) (tm: TimeMod) 
           (env: Job_envs) : JEnv nat :=
  let jf := Job_info_env0 env 
  in mapEf2 (compute_job_priority IM PF tm) jf.                 

Definition SJ_update_job_full_budget IM (PF: JobBudget) 
           (env: Job_envs) : JEnv (option nat) :=
  let jf := Job_info_env0 env 
  in mapEf2 (compute_job_full_budget (ITasks IM) PF) jf.                 

Definition SJ_update_job_preempt IM (PF: PreemptPolicy) 
           (env: Job_envs) : JEnv (bool * bool) :=
  let jf := Job_info_env0 env 
  in mapEf2 (compute_job_preempt_policy (ITasks IM) PF) jf.                 

Definition SJ_update_job_suspend IM (PF: SuspendPolicy) 
           (env: Job_envs) : JEnv bool :=
  let jf := Job_info_env0 env 
  in mapEf2 (compute_job_suspend_policy (ITasks IM) PF) jf.                 

Definition SJ_update_job_affinity IM (PF: JobAffinity) 
           (env: Job_envs) : JEnv aff_id :=
  let jf := Job_info_env0 env 
  in mapEf2 (compute_job_affinity (ITasks IM) PF) jf.                 

Definition SJ_update_job_cluster IM (PF: JobCluster) 
            (lenv: Clus_envs) (env: Job_envs) : JEnv clus_id :=
  let jf := Job_info_env0 env 
  in mapEf2 (compute_job_cluster (ITasks IM) PF lenv) jf.                 


(*
  let jf := Task_info_map env
  in let jenvP := TE_priority env                   
  in map_updateE (present_tasks IM)
                 (fun x => match jf x with
                           | Some xi => PF x
                           | _ => fun _ => None end) jenvP.                 

Definition SJ_update_task_full_budget IM (PF: TaskBudget)  
           (env: Task_envs) : TEnv (clus_id -> option nat) :=
  let jf := Task_info_map env
  in let jenvP := TE_budget env                   
  in map_updateE (present_tasks IM)
                 (fun x => match jf x with
                           | Some xi => PF x
                           | _ => fun _ => None end) jenvP.                 
*)

(*
Definition SJ_update_job_priority IM (PF: JobPriority) (tm: TimeMod) 
           (env: Job_envs) : JEnv nat :=
  let jf := Job_info_map env
  in let jenvP := SJE_priority (JE_sched env)                   
  in map_updateE (present_jobs env)
                 (fun x => match jf x with
                           | Some xi =>
                               Some (compute_job_priority IM PF tm x xi)
                           | _ => None end) jenvP.                 

Definition SJ_update_job_full_budget IM (PF: JobBudget)
           (env: Job_envs) : JEnv (option nat) :=
  let jf := Job_info_map env
  in let jenvP := SJE_budget (JE_sched env)                   
  in map_updateE (present_jobs env)
                 (fun x => match jf x with
                           | Some xi =>
                               compute_job_full_budget (ITasks IM) PF x xi
                           | _ => None end) jenvP.                 

Definition SJ_update_task_priority IM (PF: TaskPriority)  
           (env: Task_envs) : TEnv (clus_id -> option nat) :=
  let jf := Task_info_map env
  in let jenvP := TE_priority env                   
  in map_updateE (present_tasks IM)
                 (fun x => match jf x with
                           | Some xi => PF x
                           | _ => fun _ => None end) jenvP.                 

Definition SJ_update_task_full_budget IM (PF: TaskBudget)  
           (env: Task_envs) : TEnv (clus_id -> option nat) :=
  let jf := Task_info_map env
  in let jenvP := TE_budget env                   
  in map_updateE (present_tasks IM)
                 (fun x => match jf x with
                           | Some xi => PF x
                           | _ => fun _ => None end) jenvP.                 

*)

Definition J_update_job_priority IM (PF: JobPriority) (tm: TimeMod) 
           (env: Job_envs) : Job_envs :=
  let ff := SJE_priority_UD (fun _ => SJ_update_job_priority IM PF tm env)
  in JE_sched_UD ff env.                          
  
Definition J_update_job_full_budget IM (PF: JobBudget) 
           (env: Job_envs) : Job_envs :=
  let ff := SJE_budget_UD (fun _ => SJ_update_job_full_budget IM PF env)
  in JE_sched_UD ff env.                          
  
Definition J_update_task_priority IM (PF: TaskPriority)  
            (lenv: Clus_envs) (env: Task_envs) : Task_envs :=
  TE_priority_UD (fun _ => SJ_update_task_priority IM PF lenv env) env.                          
Definition J_update_task_full_budget IM (PF: TaskBudget)  
           (lenv: Clus_envs) (env: Task_envs) : Task_envs :=
  TE_budget_UD (fun _ => SJ_update_task_full_budget IM PF lenv env) env.                          
(*************************************************************************)

(*
Print map_updateE.

Definition map_updateE1 {K V1 V2: Type} {X: BDT K}
            (zs: list K) (f: K -> V2) (g: Env K V1) :
  Env K V2 := fold_right (fun z => updateE z (f z)) g zs.    
*)

Definition update_LPPS0 IM (jenv: Job_envs)
           (renv: Res_envs) (tenv: Task_envs) : JEnv Current_info :=
  PMapToEnv (currentSchedInfoP IM jenv renv tenv) (present_jobs jenv).  

(* use compute_new_sched_info *)
Definition update_LPPS (tm: TimeMod)
           (ls: list LockInfo) (jenv: Job_envs) : JEnv LPPS :=
  map_updateE (present_jobs jenv)
              (compute_new_sched_info tm jenv ls) (JE_csec jenv).

(*
Definition update_LPPS0 (PF: JobPriority) (tm: TimeMod)
            (ls: list LockInfo) (jenv: Job_envs) : JEnv Sched_info :=
  let jenvP := JE_sched jenv                   
  in let jf := Sched_info_env jenvP (present_jobs jenv)
  in mapEf2 (current_sched_info tm jenv ls) jf.                 

(* use compute_new_sched_info *)
Definition update_LPPS (tm: TimeMod)
           (ls: list LockInfo) (jenv: Job_envs) : JEnv LPPS :=
  map_updateE (present_jobs jenv)
              (compute_new_sched_info tm jenv ls) (JE_csec jenv).
*)
(*
  let jenvP := JE_sched jenv                   
  in let jf := Sched_info_env jenvP (present_jobs jenv)
  in mapEf2 (fun x y => Some (current_sched_info tm jenv ls x y)) jf.           *)      
(*
Definition update_LPPS (PF: JobPriority) (tm: TimeMod)
            (ls: list LockInfo) (jenv: Job_envs) : JEnv LPPS :=
  let jenvP := Sched_info_map (JE_sched jenv)                   
  in let jf := map (fun x => (x, jenvP x)) (present_jobs jenv)
  in mapEf2 (current_sched_info tm jenv ls) jf.                 
*)

Definition J_update_LPPS (tm: TimeMod) 
            (ls: list LockInfo) (env: Job_envs) : Job_envs :=
  let ff := update_LPPS tm ls env
  in JE_csec_UD (fun _ => ff) env.                          


(*************************************************************************)

(*
Definition J_update_job_priority (PF: TimeMod -> Job_info -> option nat)
           (tm: TimeMod) 
  (env: Job_envs) : Job_envs := 
  JE_sched_UD (fun _ => SJ_update_job_priority PF tm env) env.

Definition ST_update_job_priority (PF: TimeMod -> Job_info -> option nat)
           (sst: State) : State := 
  ST_jenv_UD (J_update_job_priority PF (ST_tm sst)) sst.


(*************************************************************************)
(***** Task prioriry update ***********************************)
(* not used *)

Definition compute_task_priority (PF: TimeMod -> Task_info ->
                                      (clus_id -> option nat))
           (tm: TimeMod) 
           (env: Task_envs) : TEnv (clus_id -> option nat) :=
  map (fun x => (x, fun l => option_Bind (Task_info_map env x)
                            (fun w => PF tm w l)))
      (map fst (TE_task env)).

Definition T_update_task_priority (PF: TimeMod -> Task_info ->
                                       (clus_id -> option nat))
           (tm: TimeMod) 
  (env: Task_envs) : Task_envs := 
  TE_priority_UD (fun _ => compute_task_priority PF tm env) env.

Definition ST_update_task_priority (PF: TimeMod -> Task_info ->
                                        (clus_id -> option nat))
           (sst: State) : State := 
  ST_tenv_UD (T_update_task_priority PF (ST_tm sst)) sst.


*)

(****** Update service ********************************************)
(*
Definition update_rec_service (t: time) (serv: JEnv time) : JEnv time :=
  mapE (fun x => x + t) serv.
*)

(*
Definition update_job_rec_service (* cenv: CEnv *)
           (ci: Core_info) (env: JEnv time) : JEnv time := 
  let t := C_service ci 
  in let mi := C_job ci 
  in match mi with 
     | None => env 
     | Some j => updateF j (fun x => x + t) env end.

Definition fold_update_job_rec_service (cenv: CEnv Core_info)
           (env: JEnv time) : JEnv time :=
  fold_right update_job_rec_service env (map snd cenv).
*)



(*
Definition fold_update_job_rec_service (env: JEnv) (cenv: CEnv) 
           (cs: list core_id) : JEnv :=
  fold_right (update_job_rec_service cenv) env cs.
*)

(******* Delete resource lockings ***************************************)

(*
(* add service info to a release notification *)
Definition rel_notif_info (serv: JEnv time) (t: time)
           (x: res_id * option (time * NotMs)) :
  option (res_id * (NotMs * duration)) :=
  match (snd x) with
  | Some (t1, RNot j z zs) =>
    match (findE serv j) with
    | Some sr => Some (fst x, (RNot j z zs, sr + (t1 - t)))
    | _ => None end                                               
  | _ => None end.                               

Definition update_reling_hist 
           (w: res_id * (NotMs * duration))
           (renv: REnv (list (NotMs * duration))) :
             REnv (list (NotMs * duration)) :=
  updateF (fst w) (fun xs => (snd w) :: xs) renv.  

Definition delete_reling
           (w: res_id * (NotMs * duration))
           (renv: REnv (option (job_id * time))) :
             REnv (option (job_id * time)) :=
  updateF (fst w) (fun _ => None) renv.  

Definition full_delete_reling 
           (w: res_id * (NotMs * duration))
           (renv: Res_envs) : Res_envs :=
  RE_locked_UD (delete_reling w)
  (RE_hist_UD (update_reling_hist w) renv).             
  
Definition delete_reling_update (serv: JEnv time) (t: time)
           (x: res_id * option (time * NotMs)) (renv: Res_envs) : Res_envs :=   
  let w := rel_notif_info serv t x
  in match w with
     | Some z => full_delete_reling z renv
     | _ => renv end.                          

(*
Definition IQM_delete_reling (te: Time_envs) (tm: TimeMod)
           (x: res_id * option (time * NotMs)) (renv: Res_envs) : Res_envs :=   
   delete_reling_update (TJE_service te) (TM_time tm) x renv.          
*)
(*  
  let f := fun ri => match ri with
                     RFI rs ld hs => RFI rs None (snd w :: hs) end in 
   updateF renv (fst w) f.

(* deletes a resource locking and updates history *) 
Definition delete_reling_update (env: JEnv) (t: time)
           (x: res_id * option (time * NotMs)) (renv: REnv) : REnv :=           
  let w := rel_notif_info env t x
  in match w with
     | Some z => delete_reling z renv
     | _ => renv end.                          
*)

Definition fold_delete_reling_update (* rs: list res_id *)
           (larvs: larvs_type) (tm: TimeMod)
           (env: Time_envs) (renv: Res_envs) : Res_envs :=
  let rs := map fst (RE_res renv)
  in let ws := all_new_rel_notifs larvs rs  
              in fold_right
                   (delete_reling_update (TJE_service env) (TM_time tm))
                   renv ws.
*)

(***** LOCKING PROTOCOL RELATED UPDATES ******************************)

(*

(* updates held locks in Lock_info *)
Definition update_held_lock_info (renv2: REnv (option (job_id * time)))
           (j: job_id) (li: Lock_info) : Lock_info :=
  match li with
 | LJ_info v1 v2 v3 v4 => LJ_info v1 (mk_held_locks renv2 j) v3 v4 end.   

Definition map_update_held_lock_info (renv2: REnv (option (job_id * time)))
           (jenv3: JEnv Lock_info) : JEnv Lock_info :=
  mapEf2 (update_held_lock_info renv2) jenv3.

(* updates concurrently blocked jobs in Lock_info *)
Definition update_concur_info (jenv1: JEnv TJob) (jenv3: JEnv Lock_info)
           (tenv: TEnv Task) (renv2: REnv (option (job_id * time)))
           (j: job_id) (li: Lock_info) : Lock_info :=
  match li with
  | LJ_info v1 v2 v3 v4 => LJ_info v1 v2 v3
                   (mk_concur_jobs jenv1 jenv3 tenv renv2 j) end.   

(*
(* updates Lock_info *)
Definition update_lock_info (jenv1: JEnv TJob) (jenv3: JEnv Lock_info)
           (tenv: TEnv Task) (renv2: REnv (option (job_id * time)))
           (j: job_id) (li1: Lock_info) : Lock_info :=
   let li2 := update_held_lock_info renv2 j li1
   in update_concur_info jenv1 jenv3 tenv renv2 j li2.     
*)

Definition map_update_concur_info (jenv1: JEnv TJob) 
           (tenv: TEnv Task) (renv2: REnv (option (job_id * time)))
           (jenv3: JEnv Lock_info) : JEnv Lock_info :=
  mapEf2 (update_concur_info jenv1 jenv3 tenv renv2) jenv3.

Definition update_lock_info 
           (tenv: TEnv Task) (renv2: REnv (option (job_id * time)))
           (jenv1: JEnv TJob) (jenv3: JEnv Lock_info) : JEnv Lock_info :=
   let jenv3a := map_update_held_lock_info renv2 jenv3
   in map_update_concur_info jenv1 tenv renv2 jenv3a.     

(*
TO REINTEGRATE:

(* updates lock info *)
Definition LMI_update_lock_info (M: Model)
           (sst: SchedState M) : RS JEnv :=
 match sst with
 | SST _ x1 x2 x3 x4 x5 x6 => Ret (map_update_lock_info x2 x4) end.

(* updates critical section priorities *)
Definition LMI_update_csec_prior (LP: LockProtocol) (jenv: JEnv) : JEnv :=
  unoptionE (map (fun x => (fst x, lp_protocol_post LP jenv (fst x))) jenv).
*)


(********************************************************************)
(** WRONG, NOT NEEDED, service update managed together with preemption *)

(* IMPORTANT NOTE: we update job service ONLY when we preempt;
   cumulative service for running jobs should be defined by referring
   to core info *)

Definition update_job_rec_service (* cenv: CEnv *)
           (cenv3: CEnv (option job_id)) (cenv4: CEnv duration)
           (c: core_id) (env: JEnv time) : RS (JEnv time) := 
(*  let t := C_service ci 
  in let mi := C_job ci in *)
  match (findE cenv3 c, findE cenv4 c) with
  | (Some mi, Some serv) =>   
     Ret match mi with 
         | None => env 
         | Some j => updateF j (fun x => x + serv) env end
  | _ => Error _ None end.

Definition fold_update_job_rec_service 
           (cenv3: CEnv (option job_id)) (cenv4: CEnv duration)
           (env: JEnv time) : RS (JEnv time) :=
  fold_rightRS (update_job_rec_service cenv3 cenv4) env (map fst cenv3).

Definition TM_update_job_rec_service 
           (cenv: Core_envs)
           (env: Time_envs) : RS (Time_envs) :=
  let cenv3 := CE_job cenv
  in let cenv4 := CE_service cenv
  in TJE_service_MUD _ (fold_update_job_rec_service cenv3 cenv4) env.

(*************************************************************************)

*)

(*********** Computation of budgets and priorities *****)

(*
(******* update job remaining budget ************************************)

(* the remaining budget is decreased by the last slice duration *)
Definition update_job_rem_budget (d: duration) (mi: option job_id)
           (env: JEnv (option time)) : JEnv (option time) := 
     match mi with 
     | None => env 
     | Some j => updateF j (fun x => Bind x (fun y => Some (y - d))) env end.

(* the update is made only in the executing jobs *)
Definition map_update_job_rem_budget 
           (tm: TimeMod) (cenv: CEnv (option job_id))
           (bdgE: JEnv (option duration)) : JEnv (option duration) :=
  let lastSl := TM_last tm 
  in fold_right (update_job_rem_budget lastSl) bdgE (map snd cenv).

Definition Sched_update_job_rem_budget (tm: TimeMod)
           (cenv: Core_envs) (jenv: Sched_envs) : Sched_envs :=
  SJE_budget_UD (map_update_job_rem_budget tm (CE_job cenv)) jenv.

(*
  let ls := map fst (mk_graph cs cex) 
  in mapEf2 (update_job_rem_budget lastSl ls) bdgE. 

Definition update_job_rem_budget 
           (d: duration) (js: list job_id) 
           (j: job_id) (bdg: option duration) : option duration :=  
   match bdg with
   | Some y => match (InList js j) with
               | true => Some (y - d)
               | _ => Some y end
   | _ => None end.

(* the update is made only in the executing jobs *)
Definition map_update_rem_budget (cs: list core_id)
           (lastSl: duration) (cex: core_id -> option job_id)
           (bdgE: JEnv (option duration)) : JEnv (option duration):=
  let ls := map fst (mk_graph cs cex) 
  in mapEf2 (update_job_rem_budget lastSl ls) bdgE. 
*)

(***** Job priority update *********************************************)


(* defines a generic job policy based on Job_info information *)
(*
Definition compute_job_priority (env: Job_envs)
           (ff: Job_info -> option nat) :
  job_id -> option nat :=
     fun j: job_id => match Job_info_map env j with
                      | Some ji => ff ji
                      | None => None
                      end.                            

Definition Job_policy (JP: JPSpec) (tm: TimeMod) (env: Job_envs) :
  job_id -> option nat :=
  let infoE := Job_info_map env 
  in match JP with
     | FCFS => compute_job_priority env
                        (fun x => Some (sync_arrival x))
     | EDF => compute_job_priority env (fun x => Some (abs_deadline x))
     | LLF => compute_job_priority env (fun x => Some (laxity x t))
     | RR _ => compute_job_priority env last_ready
     end.                             
 *)

Definition compute_job_priority (PF: TimeMod -> Job_info -> option nat)
           (tm: TimeMod) 
           (env: Job_envs) : JEnv (option nat) :=
  map (fun x => (x, option_Bind (Job_info_map env x)
                            (fun w => PF tm w)))
      (map fst (JE_job env)).
(*
map (fun x => (fst x, option_Bind (Job_info_map env (fst x))
                            (fun w => job_priority JP tm w)))
      (JE_job env).
*)

Definition SJ_update_job_priority (PF: TimeMod -> Job_info -> option nat)
           (tm: TimeMod) 
  (env: Job_envs) : Sched_envs := 
  SJE_priority_UD (fun _ => compute_job_priority PF tm env) (JE_sched env).

Definition J_update_job_priority (PF: TimeMod -> Job_info -> option nat)
           (tm: TimeMod) 
  (env: Job_envs) : Job_envs := 
  JE_sched_UD (fun _ => SJ_update_job_priority PF tm env) env.

Definition ST_update_job_priority (PF: TimeMod -> Job_info -> option nat)
           (sst: State) : State := 
  ST_jenv_UD (J_update_job_priority PF (ST_tm sst)) sst.

*)

(*************************************************************************)
(***** Task prioriry update ***********************************)
(* not used *)

(*
Definition compute_task_priority (PF: TimeMod -> Task_info ->
                                      (clus_id -> option nat))
           (tm: TimeMod) 
           (env: Task_envs) : TEnv (clus_id -> option nat) :=
  map (fun x => (x, fun l => option_Bind (Task_info_map env x)
                            (fun w => PF tm w l)))
      (map fst (TE_task env)).

Definition T_update_task_priority (PF: TimeMod -> Task_info ->
                                       (clus_id -> option nat))
           (tm: TimeMod) 
  (env: Task_envs) : Task_envs := 
  TE_priority_UD (fun _ => compute_task_priority PF tm env) env.

Definition ST_update_task_priority (PF: TimeMod -> Task_info ->
                                        (clus_id -> option nat))
           (sst: State) : State := 
  ST_tenv_UD (T_update_task_priority PF (ST_tm sst)) sst.

*)

(*
Definition SJE_priority_UD_X
  (tr: JEnv (option nat) -> JEnv (option nat))
  (rd: Job_envs) : Sched_envs :=
  match rd with
  | SJ_envs x1 x2 x3 x4 => SJ_envs x1 x2 (tr x3) x4 end.  


Definition SJ_update_job_priority (JP: JPSpec) (tm: TimeMod) 
  (env: Sched_envs) : Sched_envs :=
  SJE_priority_UD (mapE (fun x => (Job_policy JP tm) (Job_info_map env x)) env).

Definition J_update_job_priority (JP: JPSpec) (tm: TimeMod) (ji: Job_info) :
  Job_info :=
  SJ_priority_UD (fun _ => Job_policy JP tm ji).

  match ki with
  | J_envs x1 (SJ_envs w1 w2 w3 w4 w5) x4 x5 =>
     J_envs x1 (SJ_envs w1 w2 w3 (Job_policy JP env t k) w5) x4 x5  
  end.


Definition map_update_job_priority (JP: JPSpec) (tm: TimeMod)
           (env: JEnv) : JEnv :=
  mapE2 (update_job_priority JP env t) env. 


Definition update_job_priority (JP: JPSpec) (env: Job_envs) (t: time)
            (k: job_id) (ki: Job_info) : Job_info :=
  match ki with
  | J_envs x1 (SJ_envs w1 w2 w3 w4 w5) x4 x5 =>
     J_envs x1 (SJ_envs w1 w2 w3 (Job_policy JP env t k) w5) x4 x5  
  end.

Definition map_update_job_priority (JP: JPSpec) (env: JEnv) (t: time) :
  JEnv :=
  mapE2 (update_job_priority JP env t) env. 
*)

(******* Designated core update ************************************)
(* not integrated *)

(*
Definition update_des_core (c: core_id) (ji: Job_info) : Job_info :=
  match ji with
  | JFI x1 x2 (SFI _ y2 y3 y4 y5) x4 x5 x6 x7 =>
    JFI x1 x2 (SFI (Some c) y2 y3 y4 y5) x4 x5 x6 x7 end.

Definition env_update_des_core (env: JEnv) (i: job_id) (c: core_id) :
  JEnv := updateF env i (update_des_core c). 
*)

(***** Task prioriry update ***********************************)
(* not used *)
(*
(* update task priority according to the pr parameter *)
Definition update_task_priority
           (pr: task_id -> core_id -> option nat)
           (tid: task_id) (tinf: Task_info) : Task_info := 
  match tinf with 
  TKI x1 x2 _ x4 => TKI x1 x2 (pr tid) x4 end.

Definition map_update_task_priority
           (pr: task_id -> core_id -> option nat)
           (env: TEnv) : TEnv :=
  mapE2 (update_task_priority pr) env.                   

(* updates priorities in the task env *) 
Definition QM_update_task_priorities (M: Model) : SM0 M := fun sst =>
      let f := map_update_task_priority (state_task_priority M sst) in  
      match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               Ret0 M (SST M (f x1) x2 x3 x4 x5 x6) end.    

*)
(*
Definition update_job_rec_serviceA (cenv: CEnv)
           (c: core_id) (ji: Job_info) : Job_info := 
  match (findE cenv c) with
  | Some ci => let t := running_service ci in
               update_rec_service t ji
  | None => ji end.                                
*)

(*
(***** TIME-0 SCHEDULER INITIALISATION **********************************)

(** Initialize the scheduler (at time 0) *)

(* in TDMA initialisation, defines the cluster active tasks as the
   head of the cluster tasks *)
Definition TDMA_init_act_tasks_base (ci: Clus_info) : list task_id :=
  let ts := L_active ci in
  match ts with | x :: xs => [x] | _ => nil end.

Definition TDMA_init_act_tasks (ci: option Clus_info) : list task_id :=
  match ci with
  | None => nil
  | Some x => TDMA_init_act_tasks_base x end.           

(* map each core to its TDMA inititial active task *)
Definition TDMA_map_init_act_tasks (lenv: Clus_envs) (c: clus_id) :
  list task_id := 
  TDMA_init_act_tasks (Clus_info_map lenv c). 
(*  
  findL (mapE TDMA_init_act_tasks lenv) c. *)

(* computes the task scheduling policy at initialisation time *)
Definition comp_init_TaskPolicy (M: Model)
           (sst : State ) (P: TPSpec) :
  TaskPolicy :=
  let P := model_task_pol M
  in let tp := mk_state_task_priority P
  in let fc := fun _ => map fst (model_task_env M) 
  in match P with
     | TDMA bdg =>
         let mcc := TDMA_map_init_act_tasks (ST_lenv sst) 
         in TSP tp bdg mcc 
     | FP prt => TSP tp No2Map fc
     | _ => NoTaskPolicy fc end.                           

Definition init_task_priority (P: TaskPolicy)
  (tenv: TEnv (clus_id -> option nat)) : TEnv (clus_id -> option nat) :=     
  map_updateE (map fst tenv) (task_priority_asgnm P) tenv.
  
Definition init_full_task_budget (P: TaskPolicy) 
  (tenv: TEnv (clus_id -> option nat)) : TEnv (clus_id -> option nat) :=     
  map_updateE (map fst tenv) (task_budget_asgnm P) tenv.

(* for FP, TDMA and RR: sets policy and full budget in Task_info *)
Definition init_task_envs (P: TaskPolicy)
           (tenv: Task_envs) : Task_envs :=
  let tenv' := TE_priority_UD (init_task_priority P) tenv
  in TE_budget_UD (init_full_task_budget P) tenv'.                            

(*
(* for FP, TDMA and RR: sets policy and full budget in Task_info *)
Definition init_task_info (P: TaskPolicy)
           (tid: task_id) (tinf: Task_info) : Task_info := 
  match tinf with TKI x1 x2 _ _ x5 =>
      TKI x1 x2 (task_priority_asgnm P tid)  
                (task_budget_asgnm P) end.
*)

Definition TDMA_init_active (P: TaskPolicy)
  (tenv: LEnv (list task_id)) : LEnv (list task_id) :=     
  map_updateE (map fst tenv) (init_active_tasks P) tenv.
  
Definition TDMA_init_rem_task_budget (P: TaskPolicy) 
  (tenv: LEnv (task_id -> option nat)) : LEnv (task_id -> option nat) :=     
  map_updateE (map fst tenv) (fun x y => task_budget_asgnm P y x) tenv.


(* for TDMA: additionally sets active tasks and task remaining budget
   in Cluster_info *)
Definition TDMA_init_clus_envs (P: TaskPolicy)
           (tenv: Clus_envs) : Clus_envs :=
  let tenv' := LE_active_UD (TDMA_init_active P) tenv
  in LE_budget_UD (TDMA_init_rem_task_budget P) tenv'.                            
(*
(* for TDMA: additionally sets active tasks and task remaining budget
   in Cluster_info *)
Definition init_cluster_info (P: TaskPolicy)
           (cid: cluster_id) (cinf: Cluster_info) : Cluster_info := 
  match cinf with CLS x1 _ _ =>
    CLS x1 (init_active_tasks P cid) (task_budget_asgnm P cid) end.
*)

Definition init_with_None {K T} {X: BDT K}
  (tenv: Env K (option T)) : Env K (option T) :=     
  map_updateE (map fst tenv) (fun _ => None) tenv.

Definition init_with_Zero {K} {X: BDT K}
  (tenv: Env K nat) : Env K nat :=     
  map_updateE (map fst tenv) (fun _ => 0) tenv.

Definition init_with_Nil {K T} {X: BDT K}
  (tenv: Env K (list T)) : Env K (list T) :=     
  map_updateE (map fst tenv) (fun _ => nil) tenv.

Definition init_core_job (tenv: CEnv (option job_id)) :
  CEnv (option job_id) := init_with_None tenv.     

Definition init_core_task (tenv: CEnv (option task_id)) :
  CEnv (option task_id) := init_with_None tenv.     

Definition init_core_service (tenv: CEnv duration) :
  CEnv duration := init_with_Zero tenv.     

Definition init_core_envs 
           (tenv: Core_envs) : Core_envs :=
  let tenv' := CE_task_UD init_core_task tenv
  in let tenv'' := CE_job_UD init_core_job tenv'
  in CE_service_UD init_core_service tenv''.                   

(*
(* initialise Core_info *)
Definition init_core_info (P: TaskPolicy)
           (cid: core_id) (cinf: Core_info) : Core_info := 
  match cinf with CFI x1 x2 _ _ =>
    CFI x1 x2 (TJI None None) 0 end.

Definition map_init_task_info
           (P: TaskPolicy)
           (env: TEnv) : TEnv :=
  mapE2 (init_task_info P) env.

Definition map_init_core_info
           (P: TaskPolicy)
           (env: CEnv) : CEnv :=
  mapE2 (init_core_info P) env.

Definition map_init_cluster_info
           (P: TaskPolicy)
           (env: LEnv) : LEnv :=
  mapE2 (init_cluster_info P) env.
*)

*)
