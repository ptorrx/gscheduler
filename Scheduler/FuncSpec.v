Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Require Import AuxLib.
Require Import DataStruct.

Definition time : Type := nat.
Definition instant : Type := time.
Definition duration : Type := time.

Definition cluster_id := nat.
Definition core_id := nat.
Definition res_id := nat.
Definition task_id := nat.
Definition job_id := nat.
Definition sec_id := nat.

Import ListNotations.

(*********************************************************************)

(*** STATE DATASTRUCTURES *)

(** SCHEDULER STATE *)
(* scheduler state type; updated at scheduler activation time *)
Record SchedState : Type := SST {
(* 1: task environment *)                                
  task_env : TEnv ; 

(* 2: job environment *)  
  job_env : JEnv ;
  
(* 3: core environment *)                                
  core_env : CEnv ; 

(* 4: resource environment *)  
  res_env : REnv ;

(* 5: cluster environment *)  
  cluster_env : LEnv ;

(* 6: clock *)
  SchedTime : instant ;

(* 7: preceeding slice duration *)
  LastSlice : duration ;
  
(* 8: model *)
  model : Model ;   

(* DERIVED *)  

  exec_tasks : core_id -> option task_id := mk_exec_tasks core_env ;
  
  currently_executing : cex_type := mk_cur_executing core_env ;

  locking_map : lckm_type := mk_locking_map res_env ;
    
  task_pspec : TPSpec := model_task_pol model ;   
  job_pspec : JPSpec := model_job_pol model ;   
  
  mcores : list core_id := model_cores model ;
  mclusters : list cluster_id := model_clusters model ;
  mtasks : list task_id := model_tasks model ;
  mresources : list res_id := model_resources model ;

  mcore2affinity : core_id -> affinity_id := model_core2affinity model ;
  maffinity2cluster : affinity_id -> cluster_id :=
    model_affinity2cluster model ;
  mcore2cluster : core_id -> cluster_id :=
    model_core2cluster model ;
  
(* full environment *)  
  full_env : FEnv := mkFEnv task_env job_env ;

(* TDMA or FP task priority *)  
  state_task_priority : task_id -> core_id -> option nat :=
    mk_state_task_priority task_pspec ;

(* lock requests *)  
(*  lock_req_queue : lrqq_type := mk_lock_req_queue full_env ; *)

(* job id list *)
  job_ids : list job_id := nodupN (map fst job_env) ;

  prev_time : time := SchedTime - LastSlice ;
}.


(** ABSTRACT SYSTEM STATE *)
(* updated at each time unit *)
Record ModelFrame : Type := MF {
  (* 1: system time *)                                         
  ModelTime : instant ;

  (* 2: arriving jobs *)
  job_arrivals : arvs_type ;

  (* 3: arriving lock events *)
  res_int_arrivals : larvs_type ;

  (* 4: scheduler state *)
  sched_state : SchedState ;
  }.

(*********************************************************************)

Definition RS0 := RS SchedState unit.
Definition OK0 (s: SchedState) := OK SchedState unit tt s. 
Definition Ret0 : SM SchedState unit := fun x => OK SchedState unit tt x.
Definition Error0 : RS SchedState unit := Error SchedState unit None.
Definition Lift0 (f: SchedState -> SchedState) :
  SM SchedState unit := fun x => OK SchedState unit tt (f x).

Definition SM0 := SchedState -> RS SchedState unit.

Notation "A >>> B" := (Seq (Lift0 A) B)
                        (at level 42, left associativity).

Definition SST_tenv_update (ff: SchedState -> RS1 TEnv) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               let menv := ff sst 
               in match menv with
                  | OK _ _ _ tenv => Ret0 (SST tenv x2 x3 x4 x5 x6 x7 x8)
                  | Error1 => Error0 end end. 

Definition SST_jenv_update (ff: SchedState -> RS1 JEnv) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               let menv := ff sst 
               in match menv with
                  | OK _ _ _ jenv => Ret0 (SST x1 jenv x3 x4 x5 x6 x7 x8)
                  | Error1 => Error0 end end. 

Definition SST_cenv_update (ff: SchedState -> RS1 CEnv) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               let menv := ff sst 
               in match menv with
                  | OK _ _ _ cenv => Ret0 (SST x1 x2 cenv x4 x5 x6 x7 x8)
                  | Error1 => Error0 end end. 

Definition SST_renv_update (ff: SchedState -> RS1 REnv) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               let menv := ff sst 
               in match menv with
                  | OK _ _ _ renv => Ret0 (SST x1 x2 x3 renv x5 x6 x7 x8)
                  | Error1 => Error0 end end. 

Definition SST_lenv_update (ff: SchedState -> RS1 LEnv) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               let menv := ff sst 
               in match menv with
                  | OK _ _ _ lenv => Ret0 (SST x1 x2 x3 x4 lenv x6 x7 x8)
                  | Error1 => Error0 end end. 

Definition SST_jenv_cenv_update
           (ff: SchedState -> RS1 (JEnv * CEnv)) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               let menv := ff sst 
               in match menv with
                  | OK _ _ _ (jenv, cenv) =>
                      Ret0 (SST x1 jenv cenv x4 x5 x6 x7 x8)
                  | Error1 => Error0 end end. 


(*********************************************************************)

(*** GENERIC SCHEDULING OPERATIONS *)

(* preempts job, not task *)
Definition preempt_job (c: Core_info) : Core_info :=
  match c with
  | CFI x1 x2 mj _ =>
    match mj with
    | (TJI (Some i) _) => CFI x1 x2 (TJI None None) 0 
    | _ => c end end.

Definition preempt_jobE (c: core_id) (cenv: CEnv) : CEnv :=
  updateF cenv c preempt_job.

Definition preempt_jobs (cenv: CEnv) (cs: list core_id) : CEnv := 
  fold_right preempt_jobE cenv cs.

 
(***** Scheduler INITIALISATION phase **********************************)

(* used to set the active tasks in TDMA initialisation, 
   to the head of the task cluster *)
Definition init_tasks_on_core (ci: Cluster_info) : list task_id :=
  let ts := cls_tasks ci in
  match ts with | x :: xs => [x] | _ => nil end.

(* map each core to its TDMA inititial active task; use nil also for
   error *)
Definition map_init_tasks_on_core (lenv: LEnv) (c: cluster_id) :
  list task_id := findL (mapE init_tasks_on_core lenv) c. 

(* check: the resulting list < cluster in task info *)
Definition init_current_cores (cenv: LEnv) (i: task_id) :
  (list core_id) :=
  map fst (filter (fun x => inList (init_tasks_on_core (snd x)) i) cenv). 

(* computes the task policy at initialisation time *)
Definition comp_init_TaskPolicy (sst : SchedState) (P: TPSpec) :
  TaskPolicy :=
  let tp := state_task_priority sst in
  let mcc := map_init_tasks_on_core (cluster_env sst) in
  let fc := fun _ => mcores sst in
  match P with
  | TDMA bdg => TSP tp bdg mcc 
  | FP prt => TSP tp NoMap fc
  | _ => NoTaskPolicy fc               
  end.                           

(* for FP, TDMA and RR: sets policy, budget and remaining budget
   (using comp_init_...)  *)
Definition init_task_info_policy
           (P: TaskPolicy)
           (tid: task_id) (tinf: Task_info) : Task_info := 
  match tinf with TKI x1 x2 _ _ x5 =>
      TKI x1 x2 (task_priority_asgnm P tid)  
                (task_budget_asgnm P) end.

Definition init_cluster_info_policy
           (P: TaskPolicy)
           (cid: cluster_id) (cinf: Cluster_info) : Cluster_info := 
  match cinf with
    CLS x1 _ _ =>
    (* need to check that cure_current_task < task_cluster,
       otherwise error *)
    CLS x1 (init_active_tasks P cid) (task_budget_asgnm P cid) end.

Definition init_core_info_policy
           (P: TaskPolicy)
           (cid: core_id) (cinf: Core_info) : Core_info := 
  match cinf with
    CFI x1 x2 _ _ =>
    (* need to check that cure_current_task < task_cluster,
       otherwise error *)
    CFI x1 x2 (TJI None None) 0 end.

Definition IMODEL_init_task_policy
           (P: TaskPolicy)
           (env: TEnv) : TEnv :=
  mapE2 (init_task_info_policy P) env.

Definition IMODEL_init_task_policy_core
           (P: TaskPolicy)
           (env: CEnv) : CEnv :=
  mapE2 (init_core_info_policy P) env.

Definition IMODEL_init_task_policy_cluster
           (P: TaskPolicy)
           (env: LEnv) : LEnv :=
  mapE2 (init_cluster_info_policy P) env.


(* MODEL: initialize the model with a task scheduling policy, by
  updating the task environment. Only needed for the initialisation
  of the scheduler with task policies *) 
Definition MODEL_init_task_policy : SchedState -> SchedState :=
  fun sst =>
      let tp := comp_init_TaskPolicy sst in
      let f := fun P => IMODEL_init_task_policy (tp P) in         
      let g := fun P => IMODEL_init_task_policy_core (tp P) in         
      let h := fun P => IMODEL_init_task_policy_cluster (tp P) in         
      match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               SST (f (task_pspec sst) x1) x2 (g (task_pspec sst) x3)
                   x4 (h (task_pspec sst) x5) x6 x7 x8 end.    


(****** POST-INITIALISATION, arrival phase ****************************)

(******* Time manager *********************************************)

(* updates the scheduler clock, by the system given one, and computes
   the duration of the last slice *)
Definition TM_update_time (t: time) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 _ x8 =>
               Ret0 (SST x1 x2 x3 x4 x5 t (t - x6) x8) end. 


(******** Job arrival manager ***************************************)

(* 1. add new arrivals to the job environment (the active job queues
   is treated as an implicit structure) *)

(* TKI is the task constructor, JFI is the job constructor.
   Job values prevail, if defined. *)
Definition fill_in_td_info' (ti: Task_info) (ji: Job_info) : Job_info :=
  match (ti, ji) with
  | (TKI y1 y2 y3 y4 y5, JFI x1 x2 x3 x4 x5 tdi x7) =>
    match (y1, x1) with
    | (TK w1 w2 w3 w4 w5 w6, J3 z1 z2 (BJ v1 v2 v3 v4 v5 v6)) => 
        let tdi' := TDI (ifdefelse v2 w2)
                        (ifdefelse v3 w3)
                        (ifdefelse v4 w4)
                        (ifdefelse v5 w5) in
        JFI x1 x2 x3 x4 x5 tdi' x7 end end.

(* resolves the ambiguity between task and job settings (bias toward
   jobs). *)
Definition fill_in_td_info (tsk: Task) (j: BaseJob) : Task_dep_info :=
    match (tsk, j) with
    | (TK w1 w2 w3 w4 w5 w6, BJ v1 v2 v3 v4 v5 v6) => 
      TDI (ifdefelse v2 w2) (ifdefelse v3 w3)
          (ifdefelse v4 w4) (ifdefelse v5 w5) end.

(** Initial job environment update (add new arrivals) *)
(* Job_info initialisation for each job: arrival time is t (the
   activation time); SInfo: designated core is the arrival core, no
   priority, budget set to full if RR else none; TInfo: enqueing time
   is t, 0 received service, current time is t; TDInfo: filled in from
   the task. None: error *)
Definition init_job_entry (P: JPSpec)
           (f: core_id -> affinity_id)
           (g: affinity_id -> cluster_id)           
           (tenv: TEnv) (t: time) 
           (x: job_id * Job) : option (job_id * Job_info) :=
  let tj := snd x in
  let tid := j_task_id tj in
  let c := arrival_core tj in
  let mt := findE tenv tid in
  let li := LFI None nil in
  let fbf := match P with
             | RR bdg => bdg
             | _ => fun _ _ => None end in              
  match mt with
  | Some tsk => let tdi := fill_in_td_info (tk_task tsk) (base_job tj) in
                let fb := fbf tid c in  
                Some (fst x,
                      JFI tj t (SFI c (f c) (g (f c)) None fb)
                          li (TMI (Some t) fb 0) tdi PSNil)
  | _ => None end.

(* updates the job environment with the new arrivals;
   NOTE: needs to be checked that there are no id conflicts *)
Definition jenv_add_news (P: JPSpec)
           (f: core_id -> affinity_id)
           (g: affinity_id -> cluster_id)           
           (t: time)
           (tenv: TEnv) (env: JEnv)
           (arvs: arvs_type) : RS1 JEnv :=
  let arvs1 := concat (map snd arvs) 
  in let arvs2 := map (init_job_entry P f g tenv t) arvs1 
  in let arvs3 := unoptionL arvs2 
  in let arvs4 := arvs3 ++ env
     in if andb (Nat.eqb (length arvs2) (length arvs3)) (env_OK arvs4)
        then OK1 arvs4 else Error1.

(* Initial update of the job environment, by adding the freshly
   initialised new arrivals *)
Definition IAM_jenv_add_news (P: JPSpec) (arvs: arvs_type) :
                                    SchedState -> RS1 JEnv :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               jenv_add_news P (mcore2affinity sst)
                               (maffinity2cluster sst) x6 x1 x2 arvs end.

(* Initial update of the job environment, by adding the freshly
   initialised new arrivals *)
Definition AM_add_new_jobs (P: JPSpec) (arvs: arvs_type) : SM0 :=
  let ff := IAM_jenv_add_news P arvs 
  in SST_jenv_update ff. 


(***** Preempt jobs out of budget (for RR) ****************************)

Definition update_et (JP: JPSpec) 
           (et0 et: option time) : option time :=
  match JP with
  | RR _ => et
  | _ => et0 end.                                                      
                                                                 
(* when needed, updates enqueing time and resets remaining budget (for
 RR). The idea is to update the enqueing time and reset the budget
 (whenever the remaining budget hits zero) before recomputing the
 priorities. For the freshly preempted job, the enqueing time will
 then be the highest one, and thus the priority will be the lowest
 anyway. *)                   
Definition update_info_enq_time (JP: JPSpec) (t: time)
           (ji: Job_info) : Job_info :=
  match ji with
  | JFI x1 x2 (SFI w1 w2 w3 w4 fb) x4 (TMI et z1 z2) x6 x7 =>
    let n_et := update_et JP et (Some t) in
    JFI x1 x2 (SFI w1 w2 w3 w4 fb) x4 (TMI n_et fb z2) x6 x7 end.

Definition update_enq (JP: JPSpec) (t: time)
            (j: job_id) (env: JEnv) : JEnv :=
  updateF env j (update_info_enq_time JP t). 

(* generic function, to preempt a job from the core environment 
  and update the job environment (according to g), when the condition f
  holds *)
Definition preempt_and_update_enq_one (t: time) 
           (f: Job_info -> bool)
           (g: JEnv -> job_id -> JEnv)
           (c: core_id) (env: JEnv) (cenv: CEnv) : RS1 (JEnv * CEnv) :=
  match (findE cenv c) with
  | None => Ret1 (env, cenv)  
  | Some ci => let mi := ci_job ci in
               match mi with
               | None => Ret1 (env, cenv)
               | Some j => match (findE env j) with  
                           | None => Error1 (* (nil, nil) *) (* error *)  
                           | Some ji => if (f ji)
                                        then Ret1 (g env j,
                                                 preempt_jobE c cenv)
                                        else Ret1 (env, cenv)       
                           end end end.

Definition preempt_and_update_enq_all (t: time)
           (f: Job_info -> bool)
           (g: JEnv -> job_id -> JEnv)           
           (env: JEnv) (cenv: CEnv) (cs: list core_id) : RS1 (JEnv * CEnv) :=
  let h := (fun y x => preempt_and_update_enq_one t f g y (fst x) (snd x)) in
  fold_rightRS h (env, cenv) cs.

(* instantiation of the abstract function to match Round Robin *)
Definition preempt_and_update_enq (JP: JPSpec) (t: time) 
           (env: JEnv) (cenv: CEnv) (cs: list core_id) : RS1 (JEnv * CEnv) :=
  preempt_and_update_enq_all t
                           (fun x => lift_eqb (rem_budget x) (Some 0))
                           (fun env j => update_enq JP t j env)
                           env cenv cs.

Definition IQM_preempt_and_update_enq (JP: JPSpec) (cs: list core_id) :
  SchedState -> RS1 (JEnv * CEnv) :=
  fun sst => match sst with
              SST x1 env0 cenv0 x4 x5 x6 x7 x8 =>
                 preempt_and_update_enq JP x6 env0 cenv0 cs end. 

Definition QM_preempt_out_of_budget (JP: JPSpec) (cs: list core_id) 
                    : SM0 :=
  SST_jenv_cenv_update (IQM_preempt_and_update_enq JP cs).


(******** TDMA budget manager ***************************************)
(*
  updares the TDMA task budgets. 
  This involves three sequential actions.
  1. update remaining task budgets
  2. switch active tasks, if needed (for empty budgets)
  3. reset empty budgets
*)

(* update the remaining budget for running tasks in Cluster_info (the
   full budget is determined by the head of the active task list *)
Definition update_task_rem_budget 
           (d: duration) (c: Cluster_info) : Cluster_info :=
  match c with
  | CLS x1 x2 y2rb =>
    let w := match y2rb with
             | Some z => Some (z - d)
             | _ => None end in                  
    CLS x1 x2 w end.

Definition map_update_task_rem_budget
           (d: duration) (cenv: LEnv) : LEnv :=
  mapE (update_task_rem_budget d) cenv.

(* 1: TDMA-related: updates remaining task budgets, by subtracting the
  last slice duration.
*)
Definition AM_update_task_rem_budget : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               Ret0 (SST x1 x2 x3 x4
                         (map_update_task_rem_budget x7 x5) x6 x7 x8) end. 

(** Shift active task, for TDMA *)
Definition TDMA_shift (cl: Cluster_info) : list task_id :=
  match cl with CLS cl acts _ =>
    match acts with          
    | k :: ks => (nextL (cluster_tasks cl) k) ++ ks 
    | _ => nil end end.

Definition default_full_active_task_budget (tenv: TEnv)
           (acts: list task_id) : cluster_id -> option time := fun c => 
   match (findH tenv acts) with
   | Some v => task_budget v c
   | _ => None end.

Definition cluster_switch_update_abs (tenv: TEnv) 
           (newacts: Cluster_info -> list task_id)
           (flbdg: TEnv -> list task_id -> cluster_id -> option time)
           (ci: cluster_id) (l: Cluster_info) : Cluster_info :=
    let acts1 := newacts l in
    let tbg1 := flbdg tenv acts1 ci in
    match l with
    | CLS x1 _ _ => CLS x1 acts1 tbg1 end.

Definition cluster_switch_update (tenv: TEnv) 
            (ci: cluster_id) (l: Cluster_info) : Cluster_info :=
  cluster_switch_update_abs tenv TDMA_shift
                            default_full_active_task_budget ci l.

           
(* switch task to the next in the cluster list, if the remaining
   budget is zero; then reset the remaining budget to the full one for
   the new task, and prepares the job for preemption *)
Definition shift_act_task (tenv: TEnv) 
           (clup: TEnv -> cluster_id -> Cluster_info -> Cluster_info)
           (ci: cluster_id) 
           (lenv: LEnv) (cenv: CEnv) : LEnv * CEnv :=
  match (findE lenv ci) with
  | None => (lenv, cenv)
  | Some l =>             
    match (task_rem_budget l) with
    | None => (lenv, cenv)
    | Some rb =>
      if eqb rb 0 
      then let l1 := cluster_switch_update tenv ci l 
           in let lenv1 := updateE lenv ci l1 
           in let cs := cluster2cores lenv ci 
           in let cenv1 := preempt_jobs cenv cs 
           in (lenv1, cenv1)          
      else (lenv, cenv) end end.                        

Definition TDMA_shift_act_task (tenv: TEnv) (ci: cluster_id) 
           (lenv: LEnv) (cenv: CEnv) : LEnv * CEnv :=
  shift_act_task tenv cluster_switch_update ci lenv cenv.

Definition TI_switch_act_tasks (tenv: TEnv) (lenv: LEnv) (cenv: CEnv)
  (ls: list cluster_id) : LEnv * CEnv :=
  let f := fun x y => TDMA_shift_act_task tenv x (fst y) (snd y) 
  in fold_right f (lenv, cenv) ls.
(*  mapE2 (TDMA_shift_act_task tenv) cenv. *)

Definition AM_switch_act_tasks : SM0 :=
  fun sst => let ls := mclusters sst 
    in match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               let pp := TI_switch_act_tasks x1 x5 x3 ls
               in Ret0 (SST x1 x2 (snd pp) x4 (fst pp) x6 x7 x8) end. 


(**** Delete completed jobs ****************************************)

(* needs to be applied *after* received service update. 
   1. remove the completed jobs from the environment
   2. preempt them from the executing jobs 
*)
   
Definition preempt_completed_job (env: JEnv)
           (c: Core_info) : Core_info :=
    match (findP env (ci_job c)) with
    | Some ji => if pending ji then c else preempt_job c 
    | None => c end.              

Definition map_preempt_complete (env: JEnv) (cenv: CEnv) : CEnv :=
  mapE (preempt_completed_job env) cenv.

Definition delete_completed_jobs (env: JEnv) : JEnv :=
  filter (fun x => completed (snd x)) env.  

(* preempt from cenv0 and delete from env0 *)
Definition QM_delete_completed : SM0 :=
  fun sst => match sst with
             | SST x1 env0 cenv0 x4 x5 x6 x7 x8 =>
               let cenv := map_preempt_complete env0 cenv0 
               in let jenv := delete_completed_jobs env0  
         in Ret0 (SST x1 jenv cenv x4 x5 x6 x7 x8) end. 


(****** Update service ********************************************)

Definition update_rec_service (t: time) (ji: Job_info) : Job_info :=
  match ji with
  | JFI x1 x2 x3 x4 (TMI w1 w2 rs0) x6 x7 =>   
    let rs1 := rs0 + t in  
    JFI x1 x2 x3 x4 (TMI w1 w2 rs1) x6 x7 end.

Definition update_job_rec_serviceA (cenv: CEnv)
           (c: core_id) (ji: Job_info) : Job_info := 
  match (findE cenv c) with
  | Some ci => let t := running_service ci in
               update_rec_service t ji
  | None => ji end.                                

Definition update_job_rec_service (cenv: CEnv)
           (c: core_id) (env: JEnv) : JEnv := 
  match (findE cenv c) with
  | Some ci => let t := running_service ci in
               let mi := ci_job ci in
               match mi with 
               | None => env 
               | Some j => updateF env j (update_rec_service t) end 
  | None => env end.                                

Definition IQM_update_job_rec_service (env: JEnv) (cenv: CEnv) 
           (cs: list core_id) : JEnv :=
  fold_right (update_job_rec_service cenv) env cs.

(* 2. update received service in Job_info, following the update in
   Core_info *)
Definition QM_update_service (cs: list core_id) : SM0 :=
  fun sst => match sst with
             | SST x1 env0 cenv x4 x5 x6 x7 x8 =>
               let env := (IQM_update_job_rec_service env0 cenv cs) in 
               Ret0 (SST x1 env cenv x4 x5 x6 x7 x8) end. 


(*** adding lock requests *********************************************)

Definition instr_lock_reqs (x: option (time * list ReqMs))
           (prev_t: time) (serv: duration) :
  option ReqInfo := (* (list ReqMs * (time * duration)) := *)
  match x with
  | Some w => let t0 := fst w
              in let d1 := t0 - prev_t
              in let d2 := serv + d1                                
                 in Some (snd w, (t0, d2)) 
  | _ => None end.                       

Definition add_to_history (h: list ReqInfo)
           (x: option (list ReqMs * (time * duration))) : list ReqInfo := 
  match (x, h) with
  | (Some w, a1) => w :: a1     
  | _ => h end.  

(* FIXED: needs to update the access history *)
Definition add_lock_reqs (larvs: larvs_type)
           (prev_t: time) (j: job_id) (ji: Job_info) : Job_info :=
  let nlrs := new_lock_reqs larvs j
  in let nlrs1 := instr_lock_reqs nlrs prev_t (service ji)       
  in match ji with 
     | JFI x1 x2 x3 (LFI _ w3) x5 x6 x7 =>
          JFI x1 x2 x3 (LFI nlrs1 (add_to_history w3 nlrs1)) x5 x6 x7 end. 

(* updates the job env by adding all the new lock requests *)
Definition ILM_add_lock_reqs (env: JEnv) (larvs: larvs_type)
    (prev_t: time) : JEnv :=
  map (fun x => (fst x, add_lock_reqs larvs prev_t (fst x) (snd x))) env.

(* computes the service received during the last slice; if the job has
   queued a request, we assume it has not been receiving service since
   then
 *)
Definition compute_rec_service1 {T} (pt: option (time * T))
           (prev_t sl_dur: time) : time :=
  match pt with
  | None => sl_dur
  | Some x => (fst x) - prev_t 
  end.            

Definition compute_core_rec_service (larvs: larvs_type)
           (prev_t sl_dur: time) (ci: Core_info): Core_info :=
  match ci with
  | CFI x1 x2 (TJI j t) _ =>
    match j with
    | None => ci
    | Some i => let pt := new_lock_reqs larvs i in 
                let nb := compute_rec_service1 pt prev_t sl_dur in
                CFI x1 x2 (TJI j t) nb end end.

Definition ILM_compute_core_rec_service (larvs: larvs_type)
           (prev_t sl_dur: time) (cenv: CEnv) : CEnv :=
  map (fun x => (fst x, compute_core_rec_service larvs prev_t sl_dur
                                                            (snd x))) cenv.

(* 1. adding new lock requests to the job environment and updating
      core received service *)
Definition LM_add_lock_reqs (larvs: larvs_type) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               let t := prev_time sst 
           in Ret0 (SST x1 (ILM_add_lock_reqs x2 larvs t)
                   (ILM_compute_core_rec_service larvs t x7 x3)
                                                 x4 x5 x6 x7 x8) end. 

(*
Definition add_lock_reqs (larvs: larvs_type) (t: time)
           (j: job_id) (ji: Job_info) : Job_info :=
  let nlrs := new_lock_reqs larvs j
  in let t0 := fst (snd nlrs)                          
  in let nlrs1 := match t0 with
                  | Some t1 =>
                    let d1 := service ji + t1
                    in (Some d1, nlrs)
                  | _ => (None, nlrs)
                  end          
                  in match ji with 
                     | JFI x1 x2 x3 (LFI _ w2 w3) x5 x6 x7 =>
                       let (fst nlrs1) with
                       | Some _ =>         
                           JFI x1 x2 x3 (LFI nlrs w2 w3) x5 x6 x7 end. 
*)

(******* Delete resource lockings ***************************************)

(* add service info to a realease notification *)
Definition rel_notif_info (env: JEnv) (t: time)
           (x: res_id * option (time * NotMs)) :
  option (res_id * (NotMs * duration)) :=
  match (snd x) with
  | Some (t1, RNot j z zs) =>
    match (findE env j) with
    | Some ji => Some (fst x, (RNot j z zs, (service ji) + (t1 - t)))
    | _ => None end                                               
  | _ => None end.                               

(* deletes a resource locking and updates history *) 
Definition delete_reling 
           (w: res_id * (NotMs * duration))
           (renv: REnv) : REnv :=
  let f := fun ri => match ri with
                     RFI rs ld hs => RFI rs None (snd w :: hs) end in 
   updateF renv (fst w) f.

Definition delete_reling_update (env: JEnv) (t: time)
           (x: res_id * option (time * NotMs)) (renv: REnv) : REnv :=           
  let w := rel_notif_info env t x
  in match w with
     | Some z => delete_reling z renv
     | _ => renv end.                          

Definition ILM_delete_relings (rs: list res_id) 
           (larvs: larvs_type) (env: JEnv) (renv: REnv) (t: time) :
  REnv := let ws := all_new_rel_notifs larvs rs  
          in fold_right (delete_reling_update env t) renv ws.

(* 3. delete resource lockings *)
Definition LM_release_locks (larvs: larvs_type) : SM0 :=
  fun sst => let rs := mresources sst 
   in match sst with
         | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
           let renv1 := ILM_delete_relings rs larvs x2 x4 (prev_time sst) in 
           Ret0 (SST x1 x2 x3 renv1 x5 x6 x7 x8) end. 


(*
Definition NotifHist (env: JEnv) (t: time)
           (x: res_id * option (time * NotMs)) : JEnv :=
  match (snd x) with
  | Some (t1, RNot j z zs) =>
    match (findE env j) with
    | Some ji => let y := (fst x, (z :: zs, (service ji) + (t1 - t)))
                 in match ji with
                    | JFI k1 k2 k3 (LFI h1 h2 h3) k5 k6 k7 =>
                      JFI k1 k2 k3 (LFI h1   (y :: h3)) k5 k6 k7
    | _ => env end                                               
  | _ => env end.                               
*)
(*
Definition map_NotifHist (env: JEnv) (prec_t: time)
           (xs: list (res_id * option (time * NotMs))) :
  list (res_id * (list sec_id * duration)) :=
  unoptionL (map (NotifHist env prec_t) xs).   
*)
 
(*********** Queueing phase (computation of budgets and priorities) *****)

(******* update job remaining budget ************************************)

(* the remaining budget is decreased by the last slice duration *)
Definition update_job_rem_budget 
           (d: duration) (js: list job_id) 
           (j: job_id) (ji: Job_info) :
  Job_info := match ji with
               | JFI x1 x2 x3 x4 (TMI w1 w2 w3) x6 x7 =>
                 JFI x1 x2 x3 x4 (TMI w1  
                     (match w2 with
                                | Some y => match (inList js j) with
                                            | true => Some (y - d)
                                            | _ => Some y end
                                | _ => None end) w3) x6 x7 end.

(* the update is made only in the executing jobs *)
Definition IQM_update_rem_budget (cs: list core_id)
           (lastSl: duration) (env: JEnv)
           (cex: core_id -> option job_id) : JEnv :=
  let ls := map fst (mk_graph cs cex) in
  mapE2 (update_job_rem_budget lastSl ls) env. 

(* updates the job remaining budget in the currently executing jobs)*)
Definition QM_update_rem_budget (cs: list core_id) : SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               Ret0 (SST x1 (IQM_update_rem_budget cs x7 x2
                                (currently_executing sst))
                    x3 x4 x5 x6 x7 x8) end. 


(***** preempt completed ******************************************)

Definition filter_completed (env: JEnv) : JEnv :=
  filter (fun x => negb (pending (snd x))) env.

Definition preempt_comp (env: JEnv) (c: core_id) (cenv: CEnv) : CEnv :=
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

(* preempt completed jobs *)
Definition QM_preempt_completed (cs: list core_id) : SM0 :=
  fun sst => match sst with
       | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
         Ret0 (SST x1 x2 (IQM_preempt_comp x2 x3 cs) x4 x5 x6 x7 x8) end. 


(***** preempt blocked *******************************************)

Definition filter_blocked (env: JEnv) : JEnv :=
  filter (fun x => orb (blocked (snd x)) (negb (pending (snd x)))) env.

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

(* preempt blocked jobs *)
Definition QM_preempt_blocked (cs: list core_id) : SM0 :=
  fun sst => match sst with
       | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
         Ret0 (SST x1 x2 (IQM_preempt_blocked x2 x3 cs) x4 x5 x6 x7 x8) end. 


(***** Job priority update *********************************************)

(* defines a generic job policy based on Job_info information *)
Definition generic_job_policy (env: JEnv) (ff: Job_info -> option nat) :
  job_id -> option nat :=
     fun j: job_id => match findE env j with
                      | Some ji => ff ji
                      | None => None
                      end.                            

(* specializes the job policy to each sort *)
Definition Job_policy (JP: JPSpec) (env: JEnv) (t: time) :
     job_id -> option nat :=
  match JP with
  | FCFS => generic_job_policy env (fun x => Some (sync_arrival x))
  | EDF => generic_job_policy env (fun x => Some (abs_deadline x))
  | LLF => generic_job_policy env (fun x => Some (laxity x t))
  | RR _ => generic_job_policy env last_ready
  end.                             

Definition update_job_priority (JP: JPSpec) (env: JEnv) (t: time)
            (k: job_id) (ki: Job_info) : Job_info :=
  match ki with
  | JFI x1 x2 (SFI w1 w2 w3 w4 w5) x4 x5 x6 x7 =>
     JFI x1 x2 (SFI w1 w2 w3 (Job_policy JP env t k) w5) x4 x5 x6 x7 
  end.

Definition map_update_job_priority (JP: JPSpec) (env: JEnv) (t: time) :
  JEnv :=
  mapE2 (update_job_priority JP env t) env. 

(* updates job priorities in the job env *)
Definition QM_update_job_priorities (JP: JPSpec) : SM0 :=
  fun sst => match sst with
       | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
         Ret0 (SST x1 (map_update_job_priority JP x2 x6)
                   x3 x4 x5 x6 x7 x8) end. 


(***** Priority comparison ***********************************************)

(* comparison function on full job infos.
   total lexicographic order defined on 
        1. optional task priority, 
        2. job priority, 
        3. arrival order, 
        4. job id order *)
Definition DPriorRel (TP: TPSpec) (c: cluster_id) 
           (j1 j2: (job_id * FInfo)) : comparison :=
  AbsP4Rel (match TP with
            | NoTP => None  
            | _ => Some (fun x => task_priority (TInf (snd x )) c) end) 
           (fun x => job_priority (JInf (snd x)))
           (fun x => arrival_time (job (JInf (snd x))))
           (fun x => fst x) j1 j2.

(* j1 has higher priority than j2 (higher priority = lower value) *)
Definition DHEqPrior (TP: TPSpec) (c: cluster_id)     
           (j1 j2: (job_id * FInfo)) : bool :=
  match (DPriorRel TP c j1 j2) with
  | Gt => false
  | _ => true               
  end.          

(* select job with highest proprity from list js; None in case js is
   empty or of error *)
Fixpoint max_prior (TP: TPSpec) (c: cluster_id)   
         (tenv: TEnv) (env: JEnv) (js: list job_id) :
  option (job_id * FInfo) := match js with
              | nil => None  
              | x :: xs => let q := Full_info tenv env x in
                           match (max_prior TP c tenv env xs,
                                  q) with
                           | (None, Some y) => Some y
                            (* error, on q *)                        
                           | (Some p, None) => Some p
                            (* error, on q *)                        
                           | (None, None) => None                         
                           | (Some p, Some z) =>
                             match (DHEqPrior TP c p z) with
                             | true => Some p
                             | false => Some z end
                           end
             end.                
(* j1 has higher priority than j2 (higher priority = lower value);
   false in case j1 gives an error *)
Definition HEqPrior (TP: TPSpec) (tenv: TEnv) (env: JEnv) (c: cluster_id)   
           (j1 j2: job_id) : RS1 bool :=
  let fenv := mkFEnvC tenv env c in
  match (findE fenv j1, findE fenv j2) with
   (* OK *) 
  | (Some fi1, Some fi2) => Ret1 (DHEqPrior TP c (j1, fi1) (j2, fi2))
   (* error, irrelevant *)                                   
  | (Some fi, None) => Error1 (* true *)
   (* error *)                      
  | (None, _) => Error1 (* false *)
  end.                 

(* cluster priority *)
Definition ClusterPRel (P: ClusterPol) (c1 c2: cluster_id) : comparison :=
  compareF P c1 c2 (compare c1 c2).

Definition ClstPrior (P: ClusterPol) (c1 c2: cluster_id) : bool :=
  match (ClusterPRel P c1 c2) with
  | Gt => false
  | _ => true
  end.         


(**** Sorting jobs ***************************************************)

(* sorted full environment *)
Definition SortedFEnv (TP: TPSpec) (tenv: TEnv) (env: JEnv)
           (c: cluster_id) : FEnv :=
  qsort (DHEqPrior TP c) (mkFEnvC tenv env c).

(* maximum priority job in the environment *)
Definition max_priority (TP: TPSpec) (tenv: TEnv) (env: JEnv)
           (c: cluster_id) : option (job_id * FInfo) :=
  max_prior TP c tenv env (map fst (mkJEnvC env c)).

(* sorted cluster environment *)
Definition SortedClusters (P: ClusterPol) (lenv: LEnv) : list cluster_id :=
  qsort (ClstPrior P) (map fst lenv).


(******** Generalised scheduling *************************************)

(* TO BE REVISED.
   updates the resource environment with a locking by i for r at t;
   returns None if r is already locked by another job *)
Definition update_res_env1 (i: job_id) (t: time) (r: res_id) (renv: REnv) :
  RS1 (option REnv) :=
  match (findE renv r) with
   (* OK: r is in environment *) 
  | Some (RFI x1 x2 x3) => match x2 with
                (* r is already locked *)          
               | Some (j, _) =>   
                 if Nat.eqb i j
                   (* r is already locked by i *)
                 then Ret1 (Some renv)
                   (* r is locked by another job; it implies that i is
                      strongly blocked *)
                 else Ret1 None
                  (* r is available, and gets locked by i *)      
               | None => Ret1 (Some (updateE renv r (RFI x1 (Some (i, t)) x3)))
               end
   (* error (ambiguous FIXED): r is not in environment *)                       
  | None => Error1                         
  end.

(* updates the resource environment with a list of lockings by i for
   resources rs at t; returns None if any of the resources is already
   locked by another job (or if there is an error) *)
Definition update_res_env (renv: REnv) (i: job_id) (t: time)
           (rs: list res_id) : RS1 (option REnv) :=
  fold_rightRSP (update_res_env1 i t) renv rs.  

(* tries to satisfy the lock requests for the job (i, ji). If it
   succeds, return the updated environments (resources and jobs); if
   it fails, returns None (this means that the job is blocked, in the
   strong sense, i.e. some other job is locking a resource it needs -
   unless there has been an error) *)
Definition locks_assign (TP: TPSpec) (tenv: TEnv) (env: JEnv)
           (renv: REnv) 
           (i: job_id) (ji: Job_info) (t: time) :
  RS1 (option REnv) :=
   (* extracts the lock requests from the job info *)
  let rs := resource_reqs ji 
   (* try to update the resource environment *)
  in let gg := update_res_env renv i t rs  
(*  in let hh := update_lockingM renv i t rs *)
  in match gg with
  | (OK _ _ _ None) => OK1 None
  | (OK _ _ _ (Some renv2)) =>
     (* update the job environment *) 
        OK1 (Some renv2)
  | _ => Error1
  end.

(* provides the truth condition for x to preempt the optional
   executing job j (assuming x can run on the same core); returns None
   only in case of error *)
Definition preempt_condition (TP: TPSpec) (tenv: TEnv) (env: JEnv)
           (l: cluster_id)
           (j: option job_id) (rs: time) (x: job_id) : RS1 bool := 
    (* notice that if j is task-blocked, it has already been preempted *)    
   match j with
    (* core is currently idle *)
   | None => OK1 true
    (* x0 currently running on core *)           
   | Some x0 => match (findE env x0) with
                 (* error: x0 is not in the environment *) 
                | None => Error1 
                 (* OK: x0 is in the environment *)  
                | Some yi => let w := HEqPrior TP tenv env l x x0
                             in match w with
                             | OK _ _ _ z =>      
                                 OK1 (andb (orb (preemptible yi)
                                                (eqb rs 0)) z)
                             | _ => Error1 end        
   end end.

(* tries to assign a core to job i, recursing through the core list;
   returns an updated core environment if the scheduling is possible;
   return None in case the scheduling is not possible, or of error *)
Fixpoint core_assignR (TP: TPSpec)   
         (tenv: TEnv) (env: JEnv) (lenv: LEnv) (cenv: CEnv)
         (l: cluster_id)
         (i: job_id) (ti: Task_info) (ji: Job_info)
         (cs: list core_id) : RS1 (option CEnv) :=
  let tsk := ji_task_id ji in
  match cs with
   (* there are no more cores to try with: the job i cannot be
      scheduled *) 
  | nil => OK1 None
   (* try to schedule job i on core x *)          
  | x :: xs => (* recursive call, if i cannot be scheduled in x *) 
    let RR := core_assignR TP tenv env lenv cenv l i ti ji xs in
               (* checks that (i,ji) is good for core x; it also
                  checks that (i,ji) is not blocked (though this is
                  redundant, because of buildSchedule). *)
               if (negb (schedulable_on_core tenv env lenv cenv x i)) then
               RR else   
               match findE cenv x with
                 (* error (ambiguous): the core is not in the
                    environment *)    
               | None => Error1 
                 (* OK: the core is in the environment *)          
               | Some (CFI v1 v2 v3 v4) =>
                 if (preempt_condition TP tenv env l (tj_job v3) v4 i) 
   (* either the core is idle, or it is occupied by a preemptible,
      lower-priority job; then job i can be scheduled on core x *)
                 then OK1 (Some (updateE cenv x
                               (CFI v1 v2 (TJI (Some i) (Some tsk)) 0)))
   (* the core is occupied by a job that is either non-preemptible or
      higher-priority; then we can only try to schedule job i on
      another core. Notice that task_rem_budget does not need to be
      updated; in the case of TDMA, it has already been at
      pre-preemption; in other cases it is None anyway. Also notice
      that last_ready does not need to be updated here: together with
      rem_budget and rec_service, it has been already. *)               
                 else RR 
   end end.                     

(* tries to assign a core to job i, top level; None means i cannot be
   scheduled, or an error *)
Definition core_assign (TP: TPSpec)   
           (tenv: TEnv) (env: JEnv) (lenv: LEnv)
           (cenv: CEnv) (renv: REnv) (l: cluster_id) 
           (i: job_id) : RS1 (option CEnv) :=
  let fenv := mkFEnv tenv env in
  match (findE fenv i) with
   (* error: i not in the environment *) 
  | None => Error1 
   (* OK: i in the environment *)           
  | Some fi => 
    core_assignR TP tenv env lenv cenv l i
                 (TInf fi) (JInf fi) (map fst cenv) end.

(* builds a schedule for the highest priority jobs in the list ls *)
Fixpoint buildSchedule (TP: TPSpec)  
         (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id)
         (ls: list job_id)
     (env: JEnv) (cenv: CEnv) (renv: REnv) :
  RS1 (JEnv * CEnv * REnv) :=
  (* assumption: ls is ordered by priority *)
  match ls with
    (* no more jobs to try to schedule *)
  | nil => OK1 (env, cenv, renv)
    (* next trying to schedule i *)         
  | i :: ws =>
    let fenv := mkFEnv tenv env in 
    match (findE fenv i) with
      (* this means there is an error: the job i is not in the
      environment *)
    | None => Error1 (* (nil, nil, nil) *)
      (* OK: the job is in the environment *)          
    | Some fi =>
      let ti := TInf fi in
      let ji := JInf fi in 
      (* the continuation of the scheduling, in case either i cannot
         be scheduled or it is already running and can keep doing so
         without migrating, and there is no error *)
      let FF := buildSchedule TP tenv lenv t l ws env cenv renv in
      (* try to satisfy the (i,ji) lock requests *)
      let qq := locks_assign TP tenv env renv i ji t in
      (* qq is None iff (i,ji) is blocked - save for errors *)
      match qq with
      | Error _ _ _ => Error1   
        (* (i,ji) is blocked, and so it cannot be scheduled *)
      | OK _ _ _ None => FF
        (* the lock requests of (i,ji) have been satisfied; job and
           resource environments are updated *)          
      | OK _ _ _ (Some renv2) =>             
       (* let env2 := fst pp in
        let renv2 := snd pp in *)
        (* conservative meta-policy: the job is already executing and
           it is not task-blocked - then it keeps executing *)
(*        if (andb (is_executing lenv cenv i) (negb (blocked_task ti l)))  *)
        if (executing lenv cenv i) 
        then FF 
        (* the job i is not already executing on a core on which it
           can keep running: then we try to assign a core to i *)
        else let cc := core_assign TP tenv env lenv cenv renv2 l i in
            (* cc is None iff i cannot be scheduled on any available core,
               given the current scheduling of the higher-priority jobs
               (no backtracking!) - save for errors *)
             match cc with
               (* i cannot be scheduled *)
             | OK _ _ _ None => FF
               (* i has been scheduled; the core environment is updated *) 
             | OK _ _ _ (Some cenv2) => buildSchedule TP tenv lenv t l ws
                                                      env cenv2 renv2
             | _ => Error1                                         
      end end end end.                

(* build the generic schedule: order the jobs by priority, then build
   the schedule and update the environments (jobs, cores and
   resources) *)
Definition BuildScheduleC (TP: TPSpec)
           (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id) 
           (env: JEnv)
           (cenv: CEnv) (renv: REnv) :
  RS1 (JEnv * CEnv * REnv) :=
  (* order jobs by priority *)
  let fenv := SortedFEnv TP tenv env l 
  in let pp := destFEnv fenv 
  in let env := fst pp 
  in let ls := map fst env
  (* build the schedule *)
  in buildSchedule TP tenv lenv t l ls env cenv renv.
  
Definition BuildSchedule (TP: TPSpec) (P: ClusterPol) 
           (tenv: TEnv) (lenv: LEnv) (t: time) 
           (env: JEnv)
           (cenv: CEnv) (renv: REnv) :
  RS1 (JEnv * CEnv * REnv) :=
  let ls := SortedClusters P lenv
  in fold_leftRS (fun x y => BuildScheduleC TP tenv lenv t y
                                          (fst (fst x)) (snd (fst x)) (snd x))
               ls (env, cenv, renv).                         

(* apply generic scheduling to the scheduler state *)
Definition SM_gen_schedule (TP: TPSpec) (P: ClusterPol) :
  SM0 :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               let pp := BuildSchedule TP P x1 x5 x6 x2 x3 x4 in
               match pp with
               | OK _ _ _ (jenv1, cenv1, renv1) =>  
                 Ret0 (SST x1 jenv1 cenv1 renv1 x5 x6 x7 x8)
               | _ => Error1
               end end. 

(***********************************************************************)

Definition Arrival_Manager (P: JPSpec) (arvs: arvs_type)
           (t: time) : SM0 :=
  (TM_update_time t)
  >> (AM_add_new_jobs P arvs).

Definition Lock_Manager (larvs: larvs_type) : SM0 :=
  (LM_add_lock_reqs larvs)
  >> (LM_release_locks larvs).

Definition TDMA_Manager : SM0 :=  
  AM_update_task_rem_budget
  >> AM_switch_act_tasks.

Definition RR_Manager (JP: JPSpec) (cs: list core_id) : SM0 :=  
  (QM_update_rem_budget cs)
  >> (QM_preempt_out_of_budget JP cs).

Definition SchedStateUpdate
           (P: TPSpec) (JP: JPSpec) (C: ClusterPol)
           (cs: list core_id) (rs: list res_id) (t: time) 
           (arvs: arvs_type) (larvs: larvs_type) : SM0 :=
  (Arrival_Manager JP arvs t)
  >> (Lock_Manager larvs)
  >> TDMA_Manager
  >> (RR_Manager JP cs)
  >> (QM_update_service cs)
  >> (QM_preempt_completed cs)
  >> QM_delete_completed
  >> (QM_update_job_priorities JP)
  >> (SM_gen_schedule P C).
(*  >> (QM_preempt_blocked cs). *)


(*******************************************************************)
(* NOT INTEGRATED *)

(** Migration manager **********************************************)

(* concrete application of the balancing policiy P *)
Definition CM_cluster_migrate (P: ClusterMigrPol) :
  SchedState -> SchedState :=
  fun sst => match sst with
             | SST x1 je0 x3 x4 x5 x6 x7 x8 =>
               let je1 := ClusterMigrate P x1 je0
                                         (mclusters sst) (mtasks sst)  
               in SST x1 je1 x3 x4 x5 x6 x7 x8 end. 

Definition CM_core_migrate (P: CoreMigrPol) :
  SchedState -> SchedState :=
  fun sst => match sst with
             | SST x1 je0 x3 x4 x5 x6 x7 x8 =>
               let je1 := CoreMigrate P x5 x1 je0
                                         (mcores sst) (mtasks sst)  
               in SST x1 je1 x3 x4 x5 x6 x7 x8 end. 

(******* Designated core update ************************************)

Definition update_des_core (c: core_id) (ji: Job_info) : Job_info :=
  match ji with
  | JFI x1 x2 (SFI _ y2 y3 y4 y5) x4 x5 x6 x7 =>
    JFI x1 x2 (SFI c y2 y3 y4 y5) x4 x5 x6 x7 end.

Definition env_update_des_core (env: JEnv) (i: job_id) (c: core_id) :
  JEnv := updateF env i (update_des_core c). 


(***** Task prioriry update ***********************************)

(* NOT USED :
   update task priority according to the pr parameter *)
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
Definition QM_update_task_priorities : SM0 := fun sst =>
      let f := map_update_task_priority (state_task_priority sst) in  
      match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               Ret0 (SST (f x1) x2 x3 x4 x5 x6 x7 x8) end.    


(******************************************************************)
(**** REDUNDANT *****************************************************)

(* TDMA active task queue type *)
Definition taqs_type : Type := core_id -> list task_id.

(* active job queue type *)
Definition jaqs_type : Type := core_id -> task_id -> list job_id.

(*********************************************************************)

Definition executing_job_infos (cs: list core_id)
           (cex: core_id -> option job_id) (env: JEnv) :
  list (core_id * Job_info) := mk_graph2 cs cex env.

Definition executing_task_ids (cs: list core_id)
           (cex: core_id -> option job_id) (env: JEnv) :
  list (core_id * task_id) :=
 mapE ji_task_id (executing_job_infos cs cex env).  

Definition select_C (ls: list (res_id * ((time * job_id) * core_id))) :
  list (res_id * job_id) :=
  map (fun x => (fst x, fst (fst (snd x)))) ls.  

Definition select_D (ls: list (res_id * ((time * job_id) * core_id))) :
  list (res_id * (time * job_id)) :=
  map (fun x => (fst x, fst (snd x))) ls.  

(* job j is waiting for resource res (the lock request is enqueued) *)
Definition waiting (lqs: lrqq_type) (j: job_id) (res: res_id) : bool :=
  isInE (lqs res) j.

Definition next_task (ls: list task_id) (x: task_id) : option task_id :=
   next ls x.

(*********************************************************************)

Definition executing_on_core (cex: cex_type) (ji: job_id) (c: core_id) :
  bool := match (cex c) with
                    | Some x => if (Nat.eqb x ji) then true else false
                    | _ => false end.

Definition constant_priority (k: task_id) (c: core_id) : option nat :=
  Some 1.

Definition blocked_cond (ji: Job_info) : bool :=
    blocked ji.

Definition task_blocked_cond (ti: Task_info) (c: cluster_id) : bool :=
    blocked_task ti c.

(**** Auxiliary job partitioning functions  *************************)


Definition part_idle_cores (cenv: CEnv)  : CEnv * CEnv :=
  partition (fun x => match (ci_job (snd x)) with
                      | Some _ => false | None => true end) cenv.

(* partition any environment into blocked and not *)
Definition Part_blocked (fenv: FEnv) : FEnv * FEnv :=
  partition (fun x => blocked (JInf (snd x))) fenv.


(**********************************************************************)

(* reorder the cores, by putting the idle ones first (these includes those
   that are preempted by task-blocking) *)
Definition reorder_cores (cenv: CEnv) : CEnv :=
  let pcs := part_idle_cores cenv in
  fst pcs ++ snd pcs.     

(**********************************************************************)
(*******************************************************************)
(*
(* TO BE REVISED.
   updates the job environment, by updating Lock_info for job j,
   implicitly assuming the lock requests for rs at time t can be
   satisfied *)
Definition update_locking1 (i: job_id) (t: time)
  (r: res_id) (renv: REnv) : RS1 REnv :=
  match (findE renv r) with
    (* OK; updates the Lock_info associated with i *)
  | Some (RFI x1 x2 x3) =>
    match x2 with
    | Some y => if eqb i (fst y) then Ret1 renv else Error1
    | None => let ri := RFI x1 (Some (i, t)) x3
              in Ret1 (updateE renv r ri) end              
  | None => Error1 (* env *) end.

Definition update_lockingM (env: JEnv) (renv: REnv) (i: job_id) (t: time)
           (rs: list res_id) : RS1 REnv :=
  fold_rightRS (update_locking1 i t) renv rs.
*)  

(*
Definition update_blocking (env: JEnv) (i: job_id) (t: time)
  (rs: list res_id) : RS1 JEnv :=
  let ls := map (fun x => (x, t)) rs in
  match (findE env i) with
    (* OK; updates the Lock_info associated with i *)
  | Some (JFI x1 x2 x3 (LFI y1 zs y3) x5 x6 x7) =>
      let ji := (JFI x1 x2 x3 (LFI None (zs ++ ls) y3) x5 x6 x7) in
      Ret1 (updateE env i ji)
    (* error (silent! FIXED): i not in environment *)           
  | None => Error1 (* env *) end.
*)

(*
Definition Part_can_run_on_core (A: ArchPol) (lenv: LEnv)
           (fenv: FEnv) (ci: core_id) :
  FEnv * FEnv :=
  partition (fun x => can_run_on_aux A lenv fenv (fst x) ci) fenv. 


Definition Part_good_on_core (A: ArchPol) (lenv: LEnv)
           (fenv: FEnv) (cenv: CEnv) (ci: core_id) :
  FEnv * FEnv :=
  partition (fun x =>
               andb (can_run_on_aux A lenv fenv (fst x) ci)
                    (task_is_not_blocked_on_coreE cenv lenv ci
                                   (ji_task_id (JInf (snd x))))) fenv. 
*)

(*
Definition AM_main_seq (P: JPSpec)
           (arvs: arvs_type) (larvs: larvs_type) (t: time) : SM0 :=
        (TM_update_time t)
         >> (AM_add_new_jobs P arvs)
         >> (LM_add_lock_reqs larvs)
         >> (LM_release_locks larvs).
*)
(********* Lock manager phase *********************************************)

(*
1. ok add lock requests
2. ok update service
3. ok unblock resources (cancel blockings)
4. ok select lock request
5. ok delete selected requests from queue
6. ok update block info (add blockings)
*)

(*
Definition PSM (S T A: Type) (f: S -> T) := S -> RS T A.

Definition PRet {S T A: Type} {f: S -> T} (a: A) : PSM S T A f :=
  fun (x: S) => OK T A a (f x).

Definition PBind {S1 S2 S3 A B: Type} {h1: S1 -> S2} {h2: S2 -> S3} :
  PSM S1 S2 A h1 -> (A -> PSM S2 S3 B h2) ->
  PSM S1 S3 B (fun x => h2 (h1 x)) :=
  fun x f s => match (x s) with
             | OK _ _ a s' => f a s'
             | Error _ _ z => Error S3 B z end.                     

Definition PSeq {S1 S2 S3 A B: Type} {h1: S1 -> S2} {h2: S2 -> S3} :
  PSM S1 S2 A h1 -> PSM S2 S3 B h2 -> PSM S1 S3 B (fun x => h2 (h1 x)) :=
  fun x y s => match (x s) with
             | OK _ _ _ s' => y s'
             | Error _ _ z => Error S3 B z end.                     

Definition QSM (S T A: Type) := S -> RS T A.

Definition QRet {S T A: Type} (f: S -> T) (a: A) : QSM S T A :=
  fun (x: S) => OK T A a (f x).

Definition QBind {S1 S2 S3 A B: Type} :
  QSM S1 S2 A -> (A -> QSM S2 S3 B) -> QSM S1 S3 B :=
  fun x f s => match (x s) with
             | OK _ _ a s' => f a s'
             | Error _ _ z => Error S3 B z end.                     

Definition QSeq {S1 S2 S3 A B: Type} :
  QSM S1 S2 A -> QSM S2 S3 B -> QSM S1 S3 B :=
  fun x y s => match (x s) with
             | OK _ _ _ s' => y s'
             | Error _ _ z => Error S3 B z end.                     
*)


(*
(* computes the service received during the last slice; if the job has
   queued a request, we assume it has not been receiving service since
   then *)
Definition compute_rec_service 
           (ji: Job_info)
           (cur_t sl_dur: time) : time :=
  let pt := fst (lock_reqs ji) in
  match pt with
  | None => sl_dur
  | Some x => sl_dur - (cur_t - x) 
  end.            


(* updates the received service of an executing job *)
Definition update_rec_service (cenv: CEnv) (cur_t sl_dur: time)
           (j: job_id) (ji: Job_info) : Job_info :=
  match (is_executing cenv j) with
  | false => ji 
  | true => match ji with
            | JFI x1 x2 x3 x4 (TMI w1 w2 rs0) x6 =>   
              let rs := compute_rec_service ji cur_t sl_dur in  
              JFI x1 x2 x3 x4 (TMI w1 w2 rs) x6 end end.
              
Definition IQM_update_service (env: JEnv) (cenv: CEnv) 
           (cur_t sl_dur: time) : JEnv :=
  map (fun x => (fst x, update_rec_service
                          cenv cur_t sl_dur (fst x) (snd x))) env.

(* 2. update received service *)
Definition QM_update_service (cs: list core_id) (rs: list res_id) 
                    : SchedState -> SchedState :=
  fun sst => match sst with
             | SST x1 env0 cenv x4 x5 x6 x7 =>
               let env := (IQM_update_service env0 cenv 
                                x5 x6) in 
               SST x1 env cenv x4 x5 x6 x7 end. 
*)

(*
  let acts1 := newacts k in
  let tbg1 := flbdg tenv acts1 c in
  match (k,l) with (CFI g s _ _, CLS x1 x2 x3 rb) =>
    match rb with
    | Some y => if eqb y 0 then
                  (CFI g s (TJI None None) 0, CLS x1 x2 x3 tbg1) else k
    | _ => k end end.
*)

(*
Definition update_cluster (tenv: TEnv)
           (newacts: Cluster -> list task_id)
           (flbdg: TEnv -> list task_id -> cluster_id -> option time)
           (x: Cluster) : Cluster :=
  if eqb y 0 then 
*)

(*
Definition preempt_and_update_enq (JP: JPSpec) (t: time) (c: core_id)
           (cenv: CEnv) (env: JEnv) : CEnv * JEnv :=
  preempt_and_update_enq_abs t (fun x => lift_eqb (rem_budget x) (Some 0))
                               (fun env j => update_enq JP t j env)
                               c cenv env.
*)
(*  
  let f := (fun y x => preempt_and_update_enq JP t y (fst x) (snd x)) in
  fold_right f (cenv, env) cs.
*)
(*
(* partition any environment into task-blocked and not *)
Definition Part_task_blocked_on_core
           (fenv: FEnv) (cenv: CEnv) (lenv: LEnv) (ci: core_id) :
  FEnv * FEnv :=
  partition (fun x => task_is_not_blocked cenv ci
                                   (ji_task_id (JInf (snd x)))) fenv. 

Definition is_task_blocked (sst: SchedState) (j: job_id) : Prop := 
  forall x: FInfo, findE (full_env sst) j = Some x ->
    task_blocked_cond (TInf x) (JInf x) = true.              

Definition job_is_task_blocked (ci: Core_info) : option job_id :=
  match (core_is_task_blocked ci) with
  | true => ci_job ci 
  | _ => None                                                  
  end.                                                    
(*
Definition job_is_task_blocked (ci: Core_info) : option job_id :=
  match ci with
  | CFI _ _ (TJI (Some j) (Some t)) (CTI ts _ _) _ => if (inList ts t)
                                               then None else (Some j) 
  | _ => None                                                  
  end.                                                    
*)

Definition collect_task_blocked (cenv: CEnv) : list job_id :=
  mapP job_is_task_blocked (map snd cenv).
(*
Fixpoint collect_task_blocked (cenv: CEnv) : list job_id :=
  match cenv with
  | nil => nil
  | x :: xs => let ys := collect_task_blocked xs in
    match x with
    | (_, ci) => match (job_is_task_blocked ci) with
                 | Some j => j :: ys
                 | _ => ys end end end.              
*)

(* partition any environment into executing and not *)
Definition Part_exec (fenv: FEnv) (cenv: CEnv) : FEnv * FEnv :=
  partition (fun x => is_executing cenv (fst x)) fenv.

Definition Part_nom_exec (fenv: FEnv) (cenv: CEnv) : FEnv * FEnv :=
  partition (fun x => is_nom_executing cenv (fst x)) fenv.

(* partition any environment into blocked and not *)
(*Definition Part_blocked (fenv: FEnv) : FEnv * FEnv :=
  partition (fun x => blocked (JInf (snd x))) fenv.
*)
(* partition any environment into task-blocked and not *)
Definition Part_task_blocked
           (fenv: FEnv) (cenv: CEnv) :
  FEnv * FEnv :=
  partition (fun x => inList (collect_task_blocked cenv) (fst x)) fenv.

(* partition the executing jobs into preemptible and not; 
   notice that a job that has a non-zero budget is not preemptible *)
Definition Part_preempt (fenv: FEnv) (cenv: CEnv) : FEnv * FEnv :=
  let xs := fst (Part_exec fenv cenv) in 
  partition (fun x => preemptible_cond (JInf (snd x))) xs.

Definition part_cores (xs: list job_id) (cenv: CEnv)  : CEnv * CEnv :=
  partition (fun x => inListP xs (ci_job (snd x))) cenv.

(* partition any environment into blocked and not *)
Definition Part_blockedJ (env: JEnv) : JEnv * JEnv :=
  partition (fun x => blocked (snd x)) env.

(* blocked executing jobs that should be preempted; we assume
   task_blocked have already been removed from executing but are still
   nominally executing, and that completed jobs have already been
   deleted from env; in the case of RR, it's not must preempt, because
   they may be rescheduled *)
Definition must_preempt (fenv: FEnv) (cenv: CEnv) : FEnv :=
  let fv := Part_nom_exec fenv cenv in 
  let fv1 := fst (Part_blocked (fst fv)) in
  let fv2 := fst (Part_task_blocked (fst fv) cenv) in
  fv1 ++ fv2.

(* should be applied to unblocked jobs: 
   jobs on the ready queue, not task blocked *)
Definition ready_to_exec (fenv: FEnv) (cenv: CEnv) : FEnv :=
  snd (Part_nom_exec fenv cenv).

Definition strict_asgnm (M: Model) (T: Type) (f: nat -> nat -> T) :
  core_id -> task_id -> option T :=
  fun c t => match (cores M c, tasks M t) with
             | (Some _, Some _) => Some (f c t)
             | _ => None
             end.         

Definition strict_global_asgnm (M: Model) (T: Type) (f: nat -> T) :
  core_id -> task_id -> option T :=
  fun c t => match (cores M c, tasks M t) with
             | (Some _, Some _) => Some (f t)
             | _ => None
             end.         

Definition strict_core_asgnm (M: Model) (T: Type) (f: nat -> T) :
  core_id -> task_id -> option T :=
  fun c t => match (cores M c, tasks M t) with
             | (Some _, Some _) => Some (f c)
             | _ => None
             end.         

Definition just_scheduled_cond (cenv: CEnv) (i: job_id)
           (ji: Job_info) : bool :=
  match (findE cenv (designated_core ji)) with
  | Some x => match ci_job x with
              | Some n => if (andb (Nat.eqb i n)
                                   (Nat.eqb 0 (ci_rec_service x)))
                          then true else false
              | _ => false end                              
  | _ => false end.                             

Definition is_not_just_scheduled (sst: SchedState) (j: job_id) : Prop := 
  forall x: Job_info, findE (job_env sst) j = Some x ->
    just_scheduled_cond (core_env sst) j x = false.

Fixpoint executing (cex: cex_type) (cs: list core_id) (ji: job_id) :
  option core_id := match cs with
                    | nil => None
                    | x :: xs => if (executing_on_core cex ji x) then (Some x)
                                 else executing cex xs ji end.

Definition executing_on_core_opt (cex: cex_type)
           (ji: job_id) (c: core_id) :
  option core_id := match (cex c) with
                    | Some x => if (Nat.eqb x ji) then (Some c) else None
                    | _ => None end.

(* associates jobs to the critical sections they want to access, 
  given the list tls of lock requests *)
Definition map_lrs_by_job (tls: list (time * lrs_type))
           (js: list job_id) : list (job_id * (option time * list sec_id)) :=
  map (simpl_lrs_by_job tls) js.

(* all the new access requests, for all the jobs *)
Definition all_new_lock_reqs (env: JEnv) (larvs: larvs_type) :
  list (job_id * (option time * list sec_id)) :=
  let js := job_id_list env in
  map_lrs_by_job (LRs larvs) js.

Fixpoint is_executingX (cex: cex_type) (cs: list core_id) (ji: job_id) :
  bool := match cs with
          | nil => false
          | x :: xs => if (executing_on_core cex ji x) then true
                       else is_executingX cex xs ji end.


Definition executing_cond (cex: cex_type) (cs: list core_id)
           (j: job_id) : bool := is_executingX cex cs j.

*)
(**********************************************************************)

(******* update job remaining budget ************************************)
(*
Definition update_job_rem_budget_C 
           (d: duration) (c: Core_info) : Core_info :=
  match c with
  | CFI z1 z2 z3 (CTI x4 x5 jrb0 x7) z5 =>
    let jrb1 := match jrb0 with
             | Some y => Some (y - d)
             | _ => None end in                  
    CFI z1 z2 z3 (CTI x4 x5 jrb1 x7) z5 end.

Definition map_update_job_rem_budget_C 
           (d: duration) (cenv: CEnv) : CEnv :=
  mapE (update_job_rem_budget_C d) cenv.

(* RR-related: updates remaining job budgets, by subtracting the
  last slice duration.
*)
Definition AM_update_job_rem_budget_C :
  SchedState -> SchedState :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 =>
               SST x1 x2 (map_update_job_rem_budget_C x6 x3) x4 x5 x6 x7 end. 

*)

(*
(* potentially reschedulable jobs: unblocked jobs, not task-blocked, 
  which are either on the ready queue, or still executing but possibly
  due to be preempted *) 
Definition reschedulable_jobs (fenv: FEnv) (cenv: CEnv) : FEnv :=
  let fv := snd (Part_blocked fenv) in
  let ls1 := ready_to_exec fv cenv in
  let ls2 := only_may_continue fv cenv in
  ls1 ++ ls2.
*)

(*
Definition no_job_budget (fenv: FEnv) (cenv: CEnv) : FEnv :=
  let ls := collect_no_job_budget cenv in 
  filter (fun x => inList ls (fst x)) fenv.  

Definition some_job_budget (fenv: FEnv) (cenv: CEnv) : FEnv :=
  let ls := collect_no_job_budget cenv in 
  filter (fun x => negb (inList ls (fst x))) fenv.  

(* should be applied to unblocked jobs:
   executing jobs that may be preempted (excluding task-blocked), 
   and that have no job budget (either none or zero); they *may* continue,
   but can be preempted *)
Definition only_may_continue (fenv: FEnv) (cenv: CEnv) : FEnv :=  
  let fv := fst (Part_exec fenv cenv) in
  no_job_budget (fst (Part_preempt fv cenv)) cenv.

(* should be applied to unblocked jobs: 
   executing jobs that cannot be preempted, either because they 
   are running in a non-preemptible section, or because they have
   non-zero job budget *)
Definition must_continue (fenv: FEnv) (cenv: CEnv) : FEnv :=  
  let fv := fst (Part_exec fenv cenv) in
  let fv1 := Part_preempt fv cenv in 
  snd fv1 ++ some_job_budget (fst fv1) cenv.
*)

(*
Fixpoint collect_zero_job_budget (cenv: CEnv) : list job_id :=
  match cenv with
  | nil => nil
  | x :: xs => let ys := collect_zero_job_budget xs in
    match x with
    | (_, CFI _ _ (TJI (Some j) _) (CTI _ _ (Some 0) _) _) => j :: ys
    | _ => ys end end.                                      

Fixpoint collect_no_job_budget (cenv: CEnv) : list job_id :=
  match cenv with
  | nil => nil
  | x :: xs => let ys := collect_no_job_budget xs in
    match x with
    | (_, CFI _ _ (TJI (Some j) _) (CTI _ _ None _) _) => j :: ys
    | _ => ys end end.                                      

Definition collect_no_rem_job_budget (cenv: CEnv) : list job_id :=
  collect_zero_job_budget cenv ++ collect_no_job_budget cenv.
*)

(*********** RR budget manager ************************************)
(*
Definition update_job_rem_budget 
           (d: duration) (c: Core_info) : Core_info :=
  match c with
  | CFI x1 x2 x3 x4 x5 x6rb x7 x8 x9 =>
    let w := match x6rb with
             | Some y => Some (y - d)
             | _ => None end in                  
    CFI x1 x2 x3 x4 x5 w x7 x8 x9 end.

Definition map_update_job_rem_budget
           (d: duration) (cenv: CEnv) : CEnv :=
  mapE (update_job_rem_budget d) cenv.

(* 1: TDMA-related: updates remaining task budgets, by subtracting the
  last slice duration.
*)
Definition AM_update_job_rem_budget :
  SchedState -> SchedState :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 =>
               SST x1 x2 (map_update_job_rem_budget x6 x3) x4 x5 x6 x7 end. 

*)


(*
(* update of the task remaining budget; only the budgets for the cores 
   in cs are decreased *)
Definition update_task_rem_budget (f: core_id -> option duration)
           (d: duration)
           (cs: list core_id) (c: core_id) : option duration :=
  update_partial_function f (inList cs c) d c. 
  
Definition TI_update_task_rem_budget 
           (d: duration) (ti: Task_info)
           (cs: list core_id) :
  Task_info := match ti with
               | TKI x1 x2 x3 x4 x5 x6 =>
                 TKI x1 x2 x3 x4 x5 
                     (update_task_rem_budget x5 d cs) end.

Lemma dumdum A : @None A = @Some A (@None A).

(* here f, for each task, gives the cores it is executing on 
  BUG!!!!!! this gets the cores from the executing tasks, what if 
  there's no job to execute for a scheduled task...
  Need structural way to know which task are scheduled. 
*)
Definition IAM_update_task_rem_budget (cs: list core_id)
           (lastSl: duration) (env: JEnv)
           (cex: core_id -> option job_id) (tenv: TEnv) : TEnv :=
  let f := v_filter_ks (executing_task_ids cs cex env) in
  mapE2 (fun tid tinf =>   
             TI_update_task_rem_budget lastSl tinf (f tid)) tenv. 


(* 1: TDMA-related: updates remaining task budgets, by subtracting the
  last slice duration.
  NOTE: the update needs to be done only for the currently executing 
  tasks; cs comes from Model 
*)
Definition AM_update_task_rem_budget (cs: list core_id) :
  SchedState -> SchedState :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 =>
               SST (IAM_update_task_rem_budget cs x6 x2
                               (currently_executing sst) x1)
                   x2 x3 x4 x5 x6 x7 end. 
*)

(*
Definition switch_act_task_fun (tenv: TEnv)
           (qs: taqs_type)
           (nts: core_id -> option task_id) :
  core_id -> option task_id := fun c =>
   match (nts c) with
   | Some x => let ls := qs c in next ls x
   | None => None end.                                   

Definition switch_act_task (tenv: TEnv)
           (qs: taqs_type)
           (nts: core_id -> option task_id) (c: core_id) (k: Core_info) :
  Core_info 
  := match k with CFI h1 h2 h3 h4 h5 =>
       match h4 with            
       | Some ti =>   
         match (findE tenv ti) with
         | Some x => let z := switch_act_task_fun tenv qs nts c in
                 match task_rem_budget x c with
                 | Some y => if eqb y 0 then (CFI h1 h2 h3 z h5) else k
                 | _ => k end
         | _ => k end
       | _ => k end end.              

(** 2: TDMA-related: 
  updates the scheduled task, switching when the current one has 0 
  remaining budget *)
Definition AM_switch_act_tasks : SchedState -> SchedState :=
  fun sst =>match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 =>
               SST x1 x2 
                   (map (fun x => (fst x,
                                   switch_act_task x1 (active_task_queues sst)
                           (currently_executing sst) (fst x) (snd x))) x3) 
                   x4 x5 x6 x7 end. 

(*
(** 2: TDMA-related: 
  updates the scheduled task, switching when the current one has 0 
  remaining budget *)
Definition AM_switch_act_tasks : SchedState -> SchedState :=
  fun sst =>match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 x8 =>
               SST x1 x2 x3 x4
                   (IAM_switch_act_tasks x1 (active_task_queues sst) x5)
                   x6 x7 x8 end. 
*)

(** Initial reset of the task remaining budget *)

Definition reset_task_rem_budget (f1 f2: core_id -> option duration) :
  core_id -> option duration := fun c => match f2 c with
                                         | Some 0 => f1 c
                                         | _ => f2 c end.               

Definition IAM_reset_task_rem_budget (ti: Task_info) : Task_info :=
  match ti with TFI x1 x2 x3 x4 x5 x6 =>
                TFI x1 x2 x3 x4 x5 (reset_task_rem_budget x4 x5) end.  

(* 3: TDMA-related: after rotating the task queue, resets the remaining
   budget of the preempted tasks from 0 to full *)
Definition AM_reset_task_budget : SchedState -> SchedState :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 =>
               SST (mapE IAM_reset_task_rem_budget x1)
                   x2 x3 x4 x5 x6 x7 end. 
*)


(*
(* the remaining budget is decreased by the last slice duration *)
Definition update_job_rem_budget 
           (d: duration) (js: list job_id) 
           (j: job_id) (ji: Job_info) :
  Job_info := match ji with
               | JFI x1 x2 x3 x4 (MFI w1 w2 w3 w4) x6 =>
                 JFI x1 x2 x3 x4 (MFI w1  
                     (match w2 with
                                | Some y => match (inList js j) with
                                            | true => Some (y - d)
                                            | _ => Some y end
                                | _ => None end) w3 w4) x6 end.

(* the update is made only in the executing jobs *)
Definition IQM_update_rem_budget (cs: list core_id)
           (lastSl: duration) (env: JEnv)
           (cex: core_id -> option job_id) : JEnv :=
  let ls := map fst (mk_graph cs cex) in
  mapE2 (update_job_rem_budget lastSl ls) env. 

(* updates the job remaining budget in the currently executing jobs)*)
Definition QM_update_rem_budget (cs: list core_id) :
  SchedState -> SchedState :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 =>
               SST x1 (IQM_update_rem_budget cs x6 x2
                                (currently_executing sst))
                    x3 x4 x5 x6 x7 end. 
*)


(*
Definition preempt_complete (c: Core_info) : Core_info :=
  match c with
  | CFI x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
    match x3 with
    | Some j => if (Nat.ltb x7 x8) then c else
                  CFI x1 x2 None x4 x5 x6 0 0 x9 (* (Some (j, x7)) *)
    | _ => c end end. 
                                                        
Definition map_preempt_complete (cenv: CEnv) : CEnv :=
  mapE preempt_complete cenv.
*)


(*
Definition preempt_completed_jobs (env: JEnv)
           (cex: cex_type) : cex_type :=
  fun c => match (cex c) with
           | Some y => match (findE env y) with
                       | Some _ => Some y
                       | None => None end
           | None => None end.              

Definition update_core_info (cex: cex_type) (c: core_id) (k: Core_info) :
  Core_info := match k with
               | CFI h1 h2 h3 h4 h5 =>
                 CFI h1 h2 (cex c) h4 h5 end.

Definition update_core_env (cenv: CEnv) (cex: cex_type) : CEnv :=
  map (fun x => (fst x, update_core_info cex (fst x) (snd x))) cenv. 
*)

(*
(* 2: preempt *)
Definition QM_preempt_completed_jobs :
  SchedState -> SchedState :=
  fun sst => match sst with
       | SST x1 x2 x3 x4 x5 x6 x7 =>
         SST x1 x2 (update_core_env x3
                (preempt_completed_jobs x2 (currently_executing sst))) 
             x4 x5 x6 x7 end. 
*)

(*
(* true of the cores that run jobs in xs 
   (in fact, xs will be used for those that must continue) *)
Definition job_continue_exec 
           (xs: FEnv)
           (cex: cex_type) (c: core_id) : bool :=
  match (cex c) with
  | Some j => match (findE xs j) with
              | Some _ => true
              | _ => false end
  | _ => false end.

(* used with appropriate xs, 
  for the list of the cores that cannot be preempted *)
Definition continue_cores (cs: list core_id)
           (xs: FEnv)
           (cex: cex_type) : list core_id :=
  filter (job_continue_exec xs cex) cs.

(* used with appropriate xs, 
   for the list of the cores that can switch *)
Definition switch_cores (cs: list core_id)
           (xs: FEnv)
           (cex: cex_type) : list core_id :=
  filter (fun x => negb (job_continue_exec xs cex x)) cs.
*)



(********************************************************)
(*
Record trafo : Type := {sched : job_id ;
                         preem : job_id ;
                         dcore : core_id }.
*)
(*
Definition process_trafos (TP: TPSpec) (tenv: TEnv) (env: JEnv)
           (cenv: CEnv) (renv: REnv) (tr: trafo) : JEnv * CEnv * REnv.
Admitted.
*)
(*
Definition blocked_by_locks (env: JEnv) (i: job_id) (rs: list res_id) :
  list job_id.
Admitted.
*)




(************************************************************)
(*
Fixpoint buildSchedule (TP: TPSpec) (tenv: TEnv) (t: time) (ls: list job_id)
     (env: JEnv) (cenv: CEnv) (renv: REnv) (trs: list trafo) :
  JEnv * CEnv * REnv * list trafo :=
  match ls with
  | nil => (env, cenv, renv, trs)
  | i :: ws =>
    match (findE env i) with
    | None => (nil, nil, nil, nil)
    | Some ji =>
      let FF := buildSchedule TP tenv t ws env cenv renv in 
      let qq := locks_assign TP tenv env cenv renv trs i ji t in
      match qq with
      | None => FF trs
      | Some pp =>             
        let env2 := fst pp in
        let renv2 := snd pp in
        let cc := core_assign TP tenv env cenv renv trs i ji in
        match cc with
        | None => FF trs 
        | Some tr1 => FF (tr1 :: trs) 
      end end end end.                

Definition BuildSchedule (TP: TPSpec) (tenv: TEnv) (env: JEnv)
           (cenv: CEnv) (renv: REnv) (t: time) : JEnv * CEnv * REnv :=
  let fenv := SortedFEnv TP tenv env in
  let pp := destFEnv fenv in
  let env := fst pp in
  let ls := map fst env in 
  let qq := buildSchedule TP tenv t ls env cenv renv nil in
  let env1 := fst (fst (fst qq)) in
  let cenv1 := snd (fst (fst qq)) in
  let renv1 := snd (fst qq) in
  let trs := snd qq in
  process_trafos TP tenv env1 cenv1 renv1 trs.

                          
(************************************************************)





Fixpoint buildSchedule (TP: TPSpec) (tenv: TEnv) (env0 env1: JEnv)
           (cenv: CEnv) (renv: REnv) (t: time) (trs: list trafo) :
  JEnv * CEnv * REnv * list trafo :=
  match env0 with
  | nil => (env1, cenv, renv, trs)
  | xx :: xxs =>
    let FF := buildSchedule TP tenv xxs (env1 ++ [xx]) cenv renv t in 
    let i := fst xx in
    let ji := snd xx in 
    let qq := locks_assign TP tenv env0 env1 cenv renv trs i ji t in
    match qq with
    | None => FF trs
    | Some pp =>             
      let env2 := fst pp in
      let renv2 := snd pp in
      let cc := core_assign TP tenv env0 env1 cenv renv trs i ji in
      match cc with
      | None => FF trs 
      | Some tr1 =>
        buildSchedule TP tenv xxs (env1 ++ [xx]) cenv renv t (tr1 :: trs) 
      end end end.                

Definition BuildSchedule (TP: TPSpec) (tenv: TEnv) (env: JEnv)
           (cenv: CEnv) (renv: REnv) (t: time) : JEnv * CEnv * REnv :=
  let fenv := SortedFEnv TP tenv env in
  let pp := destFEnv fenv in
  let env0 := fst pp in
  let qq := buildSchedule TP tenv env0 nil cenv renv t nil in
  let env1 := fst (fst (fst qq)) in
  let cenv1 := snd (fst (fst qq)) in
  let renv1 := snd (fst qq) in
  let trs := snd qq in
  process_trafos TP tenv env1 cenv1 renv1 trs.

                          
(************************************************************)
         
             
  (* select the highest priority unblocked job *)
  let envB := fst (Part_blockedJ env) in
  let envA := snd (Part_blockedJ env) in 
  let pfi := max_priority TP tenv envA in
  let i := fst pfi in
  let fi := snd pfi in
  (* assigns the locks *)
  let rs := resource_reqs (JInf fi) in
  let js := blocked_by_locks env i rs in
  let env1 := update_blocking env js in
  let renv1 := update_res_env renv rs i in 
  (* find the core *)
  let cenv1 := reorder_cores cenv in
  let qq := assign_core cenv1 pfi in
  match qq with
  | None => buildSchedule TP tenv ()  


Fixpoint buildSchedule (TP: TPSpec) (tenv: TEnv) (env: JEnv)
           (cenv: CEnv) (renv: REnv) :
  JEnv * CEnv * REnv :=
  (* select the highest priority unblocked job *)
  let envB := fst (Part_blockedJ env) in
  let envA := snd (Part_blockedJ env) in 
  let pfi := max_priority TP tenv envA in
  let i := fst pfi in
  let fi := snd pfi in
  (* assigns the locks *)
  let rs := resource_reqs (JInf fi) in
  let js := blocked_by_locks env i rs in
  let env1 := update_blocking env js in
  let renv1 := update_res_env renv rs i in 
  (* find the core *)
  let cenv1 := reorder_cores cenv in
  let qq := assign_core cenv1 pfi in
  match qq with
  | None => buildSchedule TP tenv ()  

  
  let env1B := fst (Part_blockedJ env1) in
  let env1A := snd (Part_blockedJ env1) in 
  
  
Admitted.



Definition buildSchedule (tenv: TEnv) (env: JEnv)
           (cenv: CEnv) (renv: REnv) :
      JEnv * CEnv * REnv. 
Admitted.

(* Global partitioning, each job can run on any core.  takes the
   sorted full environment and the currently executing, returns the
   updated executing and the list of the preempted jobs.  
NOTE: possible problem with zip, when the second list is too short *)
Definition genScheduling (tenv: TEnv) (env: JEnv)
           (cenv: CEnv) (renv: REnv) : JEnv * CEnv * REnv :=
  let fenv := mkFEnv tenv env in 
(*  let xs := must_continue fenv cenv in *)
  let ws := reschedulable_jobs fenv cenv in
  let fcs1 := part_cores (map fst xs) cenv in
  let pcs := part_idle_cores (snd fcs1) in
  let fcs2 := fst pcs ++ snd pcs in
  let pp := buildSchedule ws fcs2 in
  ((fst fcs1) ++ (fst pp), snd pp).




(* Global partitioning, each job can run on any core.  takes the
   sorted full environment and the currently executing, returns the
   updated executing and the list of the preempted jobs.  
NOTE: possible problem with zip, when the second list is too short *)
Definition genScheduling (tenv: TEnv) (env: JEnv)
           (cenv: CEnv) (renv: REnv) : JEnv * CEnv * REnv :=
  let fenv := mkFEnv tenv env in 
  let xs := must_continue fenv cenv in
  let ws := reschedulable_jobs fenv cenv in
  let fcs1 := part_cores (map fst xs) cenv in
  let pcs := part_idle_cores (snd fcs1) in
  let fcs2 := fst pcs ++ snd pcs in
  let pp := buildSchedule ws fcs2 in
  ((fst fcs1) ++ (fst pp), snd pp).




Definition buildSchedule (fenv: FEnv) (cenv: CEnv) :
      CEnv * (list job_id). 
Admitted.

(* Global partitioning, each job can run on any core.  takes the
   sorted full environment and the currently executing, returns the
   updated executing and the list of the preempted jobs.  
NOTE: possible problem with zip, when the second list is too short *)
Definition genScheduling  (fenv: FEnv) (cenv: CEnv) :
       CEnv * (list job_id) := 
  let xs := must_continue fenv cenv in
  let ws := reschedulable_jobs fenv cenv in
  let fcs1 := part_cores (map fst xs) cenv in
  let pcs := part_idle_cores (snd fcs1) in
  let fcs2 := fst pcs ++ snd pcs in
  let pp := buildSchedule ws fcs2 in
  ((fst fcs1) ++ (fst pp), snd pp).





  let ys := map fst (only_may_continue fenv cenv) in
   
  
  let pcs1 := part_idle_cores ys cenv in
  let pcs2 := part_cores ys cenv in
  let fcs := (fst pcs1) ++ (fst 
  
  let ss := map snd (zip (switch_cores cs xs cex)
     (map (fun x => fst x) ws)) in
  let pp := partition (fun x => inList ys x) ss in
  let pp1 := fst pp in
  let pp2 := snd pp in
  let ccex := PMapToEnv cex cs in
  let xx1 := filter (fun x => inList pp1 (snd x)) ccex in
  let xx2 := filter (fun x => inList pp2 (snd x)) ccex in
  let yy := zip (map fst xx2) (snd pp) in
  (fun c => findE (xx1 ++ yy) c, pp1).




(* Global partitioning, each job can run on any core.  takes the
   sorted full environment and the currently executing, returns the
   updated executing and the list of the preempted jobs.  
NOTE: possible problem with zip, when the second list is too short *)
Definition globalScheduling (cs: list core_id)
           (fenv: FEnv)
           (cex: cex_type) : cex_type * (list job_id) := 
  let xs := must_continue fenv cex cs in
  let ys := map fst (may_continue fenv cex cs) in
  let ws := reschedulable_jobs fenv cex cs in
  let ss := map snd (zip (switch_cores cs xs cex)
     (map (fun x => fst x) ws)) in
  let pp := partition (fun x => inList ys x) ss in
  let pp1 := fst pp in
  let pp2 := snd pp in
  let ccex := PMapToEnv cex cs in
  let xx1 := filter (fun x => inList pp1 (snd x)) ccex in
  let xx2 := filter (fun x => inList pp2 (snd x)) ccex in
  let yy := zip (map fst xx2) (snd pp) in
  (fun c => findE (xx1 ++ yy) c, pp1).


(* applies global scheduling to the sorted environment *)
Definition ISM_global_ScheduleAndPreempt (TP: TPSpec) (cs: list core_id)
           (tenv: TEnv) (env: JEnv)
           (cex: cex_type) : cex_type * list job_id :=
  let fenv := SortedFEnv TP tenv env in
   globalScheduling cs fenv cex.


(****** time manager info update (for RR) *****************************)

(* updates enqueing time and remaining budget (for RR) *)                   
Definition update_et (JP: JPSpec) 
           (et0 et: option time) : option time :=
  match JP with
  | RR _ => et
  | _ => et0 end.                                                      
                                                                 
Definition update_info_enq_time (JP: JPSpec) (t: time)
           (ji: Job_info) : Job_info :=
  match ji with
  | JFI x1 x2 (SFI w1 w2 fb) x4 (TMI et z1 z2) x6 =>
    let n_et := update_et JP et (Some t) in
    JFI x1 x2 (SFI w1 w2 fb) x4 (TMI n_et z1 z2) x6 end.


Definition update_enq_time (JP: JPSpec) (t: time)
            (j: job_id) (env: JEnv) : JEnv :=
  updateF env j (update_info_enq_time JP t). 

Definition map_update_enq_time (JP: JPSpec) (t: time)
           (cenv: CEnv) (env: JEnv) (ls: list job_id) : JEnv :=
  let xs := collect_zero_job_budget cenv in
  fold_right (update_enq_time JP t) env ls. 

Definition map_update_enq_time_RR (JP: JPSpec) (t: time)
           (cenv: CEnv) (env: JEnv) : JEnv :=
   map_update_enq_time JP t cenv env (collect_zero_job_budget cenv). 

(*
(* updates enqueing time and remaining budget (for RR) *)                   
Definition update_et_and_rb (JP: JPSpec) (rb fb: option nat)
           (et0 et: option time) :
  option nat * option time :=
  match (JP, rb) with
  | (RR _, Some x) => if (Nat.eqb x 0) then (fb, et) else (rb, et0)
  | _ => (rb, et0) end.                                                      
                                                                 

Definition update_enq_time_and_rem_budg (JP: JPSpec) (t: time)
           (ji: Job_info) : Job_info :=
  match ji with
  | JFI x1 x2 (SFI w1 w2 fb) x4 (TMI et rb z1 z2) x6 =>
    let p := update_et_and_rb JP rb fb et (Some t) in
    let n_rb := fst p in
    let n_et := snd p in 
    JFI x1 x2 (SFI w1 w2 fb) x4 (MFI n_et n_rb z1 z2) x6 end.

Definition update_enq_time_and_rem_budg_A (JP: JPSpec) (t: time)
           (env: JEnv) (j: job_id) : option Job_info :=
  match (findE env j) with
  | Some x => Some (update_enq_time_and_rem_budg JP t x)
  | _ => None end.                                  

Definition ISM_update_info_preempted (JP: JPSpec) (t: time)
           (env: JEnv) (ls: list job_id) : JEnv :=
  map_updateEO env ls (update_enq_time_and_rem_budg_A JP t env). 
*)

(****** Global scheduling top level *******************************)

(* applies global scheduling and updates RR-related time info *)
Definition ISM_global_schedule (TP: TPSpec) (JP: JPSpec)
           (t: time)
           (tenv: TEnv) (env: JEnv)
           (cenv: CEnv) : (cex_type * JEnv) :=
  let pp :=  ISM_global_ScheduleAndPreempt TP (map fst cenv) tenv env
                                           (cur_executing cenv) in
  let env1 := map_update_enq_time JP t cenv env (snd pp) in
  (fst pp, env1).

Definition SM_global_schedule (TP: TPSpec) (JP: JPSpec) (cs: list core_id) :
  SchedState -> SchedState :=
  fun sst => match sst with
             | SST x1 x2 x3 x4 x5 x6 x7 =>
               let pp := ISM_global_schedule TP JP x6 x1 x2 x3 in
               SST x1 (snd pp) (update_core_env x3 (fst pp)) x4 x5 x6 x7 end. 

*)

(*
(* flatten lock requests to a list *)
Definition flatten_lock_reqs (lqs: lrqq_type) (rs: list res_id) :
  list (job_id * time) :=
  LMap_flatten lqs rs. 
*)

(*
Definition update_res_info (rqs: lrss_type) (r: res_id) (k: Res_info) :
  Res_info := match k with
               | RFI h1 h2 =>
                 RFI h1 (rqs r) end.

Definition update_res_env (renv: REnv) (rqs: lrss_type) : REnv :=
  map (fun x => (fst x, update_res_info rqs (fst x) (snd x))) renv. 
*)


(********** 88888888888888888888888888888888888888888 *****************)
(**********************************************************************)
(*********************************************************************)

(*
(***** select lock requests *****************************************)

(* given a list of requests (ls), select the first one from an
   executing job *)
Fixpoint selec_lock_req (cs: list core_id)
           (cex: cex_type) (ls: list (time * job_id)) :
  option ((time * job_id) * core_id) := match ls with
                   | nil => None  
                   | x :: xs => match (executing cex cs (snd x)) with
                                      | Some c => Some (x, c)
                                      | _ => selec_lock_req cs cex xs end end.

(* selects the lock request for res, checking that the resource is not
   locked *)
Definition selec_lock_reqs (cs: list core_id)
         (lqs: lqs_type) (rqs: rqs_type) (cex: cex_type) (res: res_id) :
  option ((time * job_id) * core_id) :=
  match (rqs res) with
  | Some _ => None
  | None => selec_lock_req cs cex (lqs res) end. 

Definition ILM_selec_lock_reqs (cs: list core_id)
           (lqs: lqs_type) (rqs: rqs_type) (cex: cex_type) (rs: list res_id) :
  list (res_id * ((time * job_id) * core_id)) :=
  PMapToEnv (selec_lock_reqs cs lqs rqs cex) rs. 

(* 4. select lock requests with highest FIFO priority *)
Definition LM_selec_lock_reqs (cs: list core_id) (rs: list res_id) :
  SchedState -> list (res_id * ((time * job_id) * core_id)) :=
  fun sst => match sst with
       | SST x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
           ILM_selec_lock_reqs cs x8 x9 x7 rs end.


(***** delete lock request *********************************************)

(* delates all the requests by job j from the list. we can assume
   there is at most a request by j for each resource *)
Definition delete_lr_entry (ls: list (time * job_id)) (j: job_id) :
  list (time * job_id) := v_delete_entry ls j.

(* deletes the lock request for res by j in the lock req queue *)
Definition delete_lock_req (res: res_id) (j: job_id) (lqs: lqs_type) :
  lqs_type := fun res' => match (Nat.eqb res res') with
                          | false => lqs res
                          | true => match (lqs res) with
                                    | ls => delete_lr_entry ls j end end.  

(* ls is given by LMI_selec_lock_reqs_C *)
Definition ILM_delete_lock_reqs (lqs: lqs_type)
           (ls: list (res_id * job_id))
           : lqs_type :=
  fold_right (uncurry2 delete_lock_req) lqs ls.   

(* 5. delete selected requests from the waiting queue *)
Definition LM_delete_lock_reqs
           (cs: list core_id) (rs: list res_id)
           (ls: list (res_id * ((time * job_id) * core_id)))
  : SchedState -> SchedState :=
  fun sst => match sst with
         | SST x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
           SST x1 x2 x3 x4 x5 x6 x7
               (ILM_delete_lock_reqs x8 (select_C ls)) x9 end. 


(******** Add resource lockings *************************************)

Definition add_reling (w: res_id * (time * job_id)) 
           (rqs: rqs_type) : rqs_type :=
  fun res => match (Nat.eqb res (fst w)) with
             | true => Some (snd w)
             | false => rqs res end.            

(* ls is given by LMI_selec_lock_reqs_D *)
Definition ILM_add_relings (rqs: rqs_type) 
           (ls: list (res_id * (time * job_id))) : rqs_type :=
  fold_right add_reling rqs ls.

(* 6. add reling (resource locking) *)
Definition LM_add_relings
           (cs: list core_id) (rs: list res_id)
           (ls: list (res_id * ((time * job_id) * core_id)))
  : SchedState -> SchedState :=
  fun sst => match sst with
         | SST x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
           SST x1 x2 x3 x4 x5 x6 x7 x8 
               (ILM_add_relings x9 (select_D ls)) end. 


(***** Lock manager main *****************************************)

Definition LM_main (cs: list core_id) (rs: list res_id) :
  SchedState -> SchedState := fun sst =>
    let xs := LM_selec_lock_reqs cs rs sst in
    (Seq (LM_delete_lock_reqs cs rs xs)
         (LM_add_relings cs rs xs)) sst.

*)

