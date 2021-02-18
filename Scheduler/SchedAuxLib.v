Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Require Import AuxLib.
Require Import ArrivalData.
Require Import DataStruct.
Require Import State.

Import ListNotations.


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


(****** POST-INITIALISATION, arrival phase ****************************)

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
                        (ifdefelse v5 w5)
                        nil 
        in JFI x1 x2 x3 x4 x5 tdi' x7 end end.

(* resolves the ambiguity between task and job settings (bias toward
   jobs). *)
Definition fill_in_td_info (tsk: Task) (j: BaseJob) : Task_dep_info :=
    match (tsk, j) with
    | (TK w1 w2 w3 w4 w5 w6, BJ v1 v2 v3 v4 v5 v6) => 
      TDI (ifdefelse v2 w2) (ifdefelse v3 w3)
          (ifdefelse v4 w4) (ifdefelse v5 w5) nil end.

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
  let li := LFI None nil nil nil in
  let fbf := match P with
             | RR bdg => bdg
             | _ => fun _ _ => None end in              
  match mt with
  | Some tsk => let tdi := fill_in_td_info (tk_task tsk) (base_job tj) in
                let fb := fbf tid c in  
                Some (fst x,
                      JFI tj t (SFI (Some c) (f c) (g (f c)) None fb)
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


(***** adding preemptive sections *************************************)

Definition leq_list (ls: list (nat * nat)) (t: nat) : list (nat * nat) :=
  filter (fun x => let y := snd x in eqb y (min y t)) ls.

Definition IAM_add_preempt_secs (acts: acts_type) (t: time)
           (j: job_id) (ji: Job_info) : Job_info :=
  let ws1 := mk_preempt_sections acts j 
  in match ji with
     | JFI x1 x2 x3 x4 x5 (TDI v1 v2 v3 v4 v5) x7 =>
        let ws2 := leq_list v5 t      
        in JFI x1 x2 x3 x4 x5 (TDI v1 v2 v3 v4 (ws1 ++ ws2)) x7 end.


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

(* instantiation of the abstract function to match Round Robin:
   preemption is forced, and the enqueing time is updated
   correspondingly *)
Definition preempt_and_update_enq (JP: JPSpec) (t: time) 
           (env: JEnv) (cenv: CEnv) (cs: list core_id) : RS1 (JEnv * CEnv) :=
  preempt_and_update_enq_all t
                           (fun x => lift_eqb (rem_budget x) (Some 0))
                           (fun env j => update_enq JP t j env)
                           env cenv cs.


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

(********************************)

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
     | JFI x1 x2 x3 (LFI _ w2 w3 w4) x5 x6 x7 =>
       JFI x1 x2 x3 (LFI nlrs1 (add_to_history w2 nlrs1) w3 w4)
           x5 x6 x7 end. 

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


(* LOCKING PROTOCOL RELATED UPDATES *)

Definition LMI_update_lock_info3 (renv: REnv) (j: job_id)
           (li: Lock_info) : Lock_info :=
  match li with
 | LFI v1 v2 v3 v4 => LFI v1 v2 (mk_held_locks renv j) v4 end.   

Definition LMI_update_lock_info4 (jenv: JEnv) (renv: REnv) (j: job_id)
           (li: Lock_info) : Lock_info :=
  match li with
 | LFI v1 v2 v3 v4 => LFI v1 v2 v3 (mk_concur_jobs jenv renv j) end.   

Definition LMI_update_job_info (jenv: JEnv) (renv: REnv)
           (j: job_id) (ji: Job_info) : Job_info :=
 match ji with
 | JFI v1 v2 v3 li1 v5 v6 v7 =>
   let li2 := LMI_update_lock_info3 renv j li1
   in let li3 := LMI_update_lock_info4 jenv renv j li2    
   in JFI v1 v2 v3 li3 v5 v6 v7 end.     
 
Definition LMI_map_update_job_info (jenv: JEnv) (renv: REnv) : JEnv :=
  map (fun x => (fst x, LMI_update_job_info jenv renv (fst x ) (snd x))) jenv.

Definition LMI_lock_info (sst: SchedState) : RS1 JEnv :=
 match sst with
 | SST x1 x2 x3 x4 x5 x6 x7 x8 => Ret1 (LMI_map_update_job_info x2 x4) end.

(*************************)

Definition LMI_map_lock_protocol (LP: LockProtocol) (jenv: JEnv) : JEnv :=
  unoptionE (map (fun x => (fst x, lp_protocol_post LP jenv (fst x))) jenv).

