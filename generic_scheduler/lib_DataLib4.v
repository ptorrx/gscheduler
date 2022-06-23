Require Import Nat.
Require Import List.
Require Import ListSet. 

Require Import utils_BaseAux4.
Require Import utils_EnvAux4.
Require Import input_ArrivalData4.
Require Import model_DataStruct4.
Require Import model_Policies4.

Import ListNotations.


(** TYPE ABBREVIATIONS for environments *)

(* job environment *)
Definition JIEnv : Type := JEnv Job_info.

(* cluster environment *)
Definition LIEnv : Type := LEnv Clus_info.

(* pairing of job and task info *)
Record FInfo : Type := FI {
                            TInf : Task_info ;
                            JInf : Job_info ;
                         }.

Record PInfo : Type := PI {
                           LInf : Clus_info ;
                           CIng : Core_info ;
                           }.

(* full job environment, combining job and task info *)
Definition FEnv : Type := JEnv FInfo.

(* processor state environment, combining core and cluster info *)
Definition PEnv : Type := CEnv PInfo.

(* executing full info *)
Definition XFEnv : Type :=
  CEnv (Core_info * option (job_id * FInfo)).



(***********************************************************************)

Definition Full_info_map IM (tr: Task_env) (jr: Job_envs) (i: job_id) :
  option FInfo :=
  let jenv := Job_info_map jr
  in let ti := job_task IM i    (* (ITasks IM) i *)                             
  in option_Bind (jenv i) (fun x =>
     option_Bind (findE tr ti) (fun w =>
     Ret (FI w x))).      
  
Definition Proc_info_map IM (tr: Clus_envs) (jr: Core_env) (i: core_id) :
  option PInfo :=
  let lenv := Clus_info_map tr
  in let li := A_core2cluster IM i   (* (IArch IM) i *)    
  in option_Bind (findE jr i) (fun x =>
     option_Bind (lenv li) (fun w =>
     Ret (PI w x))).      

(* for each core id, combines core info and full info *)
Definition XF_info_map IM (tenv: Task_env) (jenv: Job_envs) 
                        (cenv: Core_env) (c: core_id) :
  option (Core_info * option (job_id * FInfo)) :=
  let fimp := Full_info_map IM tenv jenv
  in match (findE cenv c) with
     | Some ci => Some (ci, mk_prt_graph fimp (fst ci))         
     | _ => None (* no executing job *)                       
     end.

Definition mk_FEnv IM (tr: Task_env) (jr: Job_envs) : FEnv := 
  PMapToEnv (Full_info_map IM tr jr) (map fst (JE_job jr)). 

Definition mk_PEnv IM (tr: Clus_envs) (jr: Core_env) : PEnv := 
  PMapToEnv (Proc_info_map IM tr jr) (present_cores IM). 

Definition mk_XFEnv IM (tenv: Task_env) (jenv: Job_envs) 
                    (cenv: Core_env) : XFEnv := 
  PMapToEnv (XF_info_map (ITasks IM) tenv jenv cenv) (present_cores IM). 

Definition job_task_priority (fi: FInfo) : nat :=
  let ji := JInf fi
  in let l := J_cluster ji  
  in (TInf fi) l.                   


(************************************************************************)

Definition is_job_request (j: job_id) (r: ReqInfo) : bool :=
  match r with
  | (j0, _, _, _, _) => T_eqb j j0 end.

Definition job_requests (jrenv: list ReqInfo) (j: job_id) : list ReqInfo :=
  filter (is_job_request j) jrenv.


Definition is_job_lock (j: job_id) (r: LockInfo) : bool :=
  match r with
  | (j0, _, _, _) => T_eqb j j0 end.

Definition job_locks (jrenv: list LockInfo) (j: job_id) : list LockInfo :=
  filter (is_job_lock j) jrenv.


(******* sched info ******************************************************)

Definition LPPS_none : LPPS := CS_info (None, None) None.

Fixpoint compute_new_sched_info_R 
         (tm: TimeMod) (env: Job_envs) (vs: list LockInfo) (j: job_id) :
  LPPS :=
  match vs with
  | nil => LPPS_none
  | w :: ws => match w  with
               | (_, _, (_, (_, _, P))) => 
                 match P with
                 | Some F => F tm env
                 | _ => compute_new_sched_info_R tm env ws j end end end.

(* notice the restriction from lks to vs.  used for LPPS
   update. computes the lock-induced LPPS info. to be used with
   unconditional reqs. *)
Definition compute_new_sched_info 
         (tm: TimeMod) (env: Job_envs) (lks: list LockInfo) (j: job_id) :
  LPPS :=
  let vs := job_locks lks j
  in compute_new_sched_info_R tm env vs j.


(*********************************************************************)

(* retrieve current sched info (used after LPPS update); not used for
  update of stored data. to covers unconditional reqs. Does
  not deal with budget info. *)
Definition extract_RCSched_info (fi: FInfo) (v: LPPS) : RCSched_info :=
  let u := J_sched (JInf fi) 
  in let tp := job_task_priority fi
  in match (u, v) with
     | (SJ_info p0 _ n0, CS_info (p1, p2) n) =>    
         (RCS_info (option_default tp p1) (option_default p0 p2) 
                   (option_default n0 n)) end.

(* to get the current sced info, computing the lock-induced
   one. to cover unconditional reqs. no budget info. *)
Definition recompute_RCSched_info 
           (tm: TimeMod) (env: Job_envs) (lks: list LockInfo) (j: job_id)
           (fi: FInfo) : RCSched_info :=
  extract_RCSched_info fi (compute_new_sched_info tm env lks j).


(********* budget shift *************************************************)

Definition budget_change_list (vs: list LockInfo) (j: job_id) :
  list (option time) :=
  map (fun w => match w with (_, _, (_, (_, b, _, _))) => b end) vs.

Fixpoint compute_budget_sum_R (vs: list (option time)) : option time := 
  match vs with
  | nil => Some 0
  | w :: ws => match w with
               | Some x => option_Bind (compute_budget_sum_R ws)
                                       (fun y => Some (y + x)%nat)
               | None => Some 0 end end.

Definition compute_budget_sum (vs: list (option time)) : option time := 
  match vs with
  | nil => Some 0
  | w :: ws => match w with
               | Some x => compute_budget_sum_R vs
               | None => None end end.                                  

(* computes lock_induced budget change (not the new full
   budget!). to cover unconditional reqs.  *)
Definition compute_extra_budget (renv: list LockInfo) (j: job_id) :
  option nat :=
  let jls := job_locks renv j
  in let vs := budget_change_list jls j                     
  in compute_budget_sum vs.                                  


(* applies budget transformation *)
Definition transform_budget (base_b ntr_b: option nat) : option nat :=
  match (base_b, ntr_b) with
  | (Some x, Some y) => Some ((x + y)%nat)
  | (None, Some y) => Some y
  | _ => None end.    

(* computes budget transformation and applies it *)
Definition compute_current_budget
           (renv: list LockInfo) (j: job_id)
           (ji: Job_info) : option nat :=
  transform_budget (SJ_budget ji) (compute_extra_budget renv j).    


(**** current affinity ***********************************************)

(* affinity is the target affinity: 
   needs to be computed from all the reqs. *)

Fixpoint retrieve_new_affinity_R 
    (vs: list LockInfo) (j: job_id) : option aff_id :=
  match vs with
  | nil => None
  | w :: ws => match w  with
               | (_, _, (_, (x, _, _, _))) => match x with
                                      | Some a => Some a
                                      | _ =>
                                        retrieve_new_affinity_R ws j

                                              end end end.

(* computes lock-induced affinity *)
Definition retrieve_new_affinity 
           (lks: list LockInfo) (j: job_id) : option aff_id :=
  let vs := job_locks lks j
  in retrieve_new_affinity_R vs j.

Definition current_affinityP (ls: list LockInfo)
           (j: job_id) (a: aff_id) : aff_id :=
  option_default a (retrieve_new_affinity ls j).

(* computes the current affinity, from the job info one and the
   lock-induced one. to cover all reqs. *)
Definition current_affinity (ls: list LockInfo)
           (j: job_id) (ji: Job_info) : aff_id :=
  current_affinityP ls j (J_affinity ji).


(**** blocktag *******************************************************)

Fixpoint retrieve_new_blocktag_from_locks_R 
    (vs: list LockInfo) (j: job_id) : bool :=
  match vs with
  | nil => true
  | w :: ws => match w  with
               | (_, _, (_, (_, _, b, _))) => match b with
                      | false => false
                      | _ => retrieve_new_blocktag_from_locks_R ws j
                      end end end.

Fixpoint retrieve_new_blocktag_from_reqs_R 
    (vs: list ReqInfo) (j: job_id) : bool :=
  match vs with
  | nil => true
  | w :: ws => match w  with
               | (_, (b, _)) => match b with
                      | false => false
                      | _ => retrieve_new_blocktag_from_reqs_R ws j
                      end end end.


(* computes new blocktag from the locks. to cover all reqs. *)
Definition new_blocktag_from_locks 
           (lks: list LockInfo) (j: job_id) : bool :=
  let vs := job_locks lks j
  in retrieve_new_blocktag_from_locks_R vs j.

(* computes new blocktag from the reqs. to cover all reqs. *)
Definition new_blocktag_from_reqs 
           (lks: list ReqInfo) (j: job_id) : bool :=
  let vs := job_requests lks j
  in retrieve_new_blocktag_from_reqs_R vs j.


(*
Definition current_blocktagP (ls: list LockInfo)
           (j: job_id) (a: bool) : bool :=
  andb a (retrieve_new_blocktag ls j).
*)

Definition current_blocktag (ls: list ReqInfo)
           (j: job_id) : bool :=
  new_blocktag_from_reqs ls j.


(*********************************************************************)

(* Current info: covers sched info + task priority, as well as LPPS +
   budget. Depends on locks coming from uncondional reqs *)

(* retrieves current info (after LPPS update, so basically keeping
  unconditional requests into account); not used for update. tp - task
  priority; bdg - applies budget changes (bdg) to compute new budget
  *)
Definition current_sched_info_A 
           (u: Sched_info) (v: LPPS) (tp: nat) (bdg: option time) :
  Current_info :=
  match (u, v) with
  | (SJ_info p0 b0 n0, CS_info (p1, p2) n) =>
    let nb := transform_budget b0 bdg                            
    in (CR_info (option_default tp p1) (option_default p0 p2) nb
                (option_default n0 n)) end.

Definition current_sched_info_B 
         (u: Job_info) (tp: nat) (t: option time) : Current_info := 
  current_sched_info_A (J_sched u) (J_csec u) tp t. 

(*
Definition current_sched_info_A (* (senv: Sched_envs) (renv: Res_envs) *)
         (u: Sched_info) (vs: LPPS) : Sched_info :=
  match vs with
  | (_, Some s) => s
  | _ => u end.
*)

(* computes current info, indcluding computation of budget changes. 
   renv includes unconditional reqs. *)
Definition current_sched_info_C (IT: Tasks) (senv: Sched_envs)
           (cls: JEnv clus_id) (penv: JEnv LPPS) (renv: list LockInfo)
           (tprior: TEnv (clus_id -> nat))
           (j: job_id) : option Current_info :=
  let sf := Sched_info_map senv
  in let tsk := job_task IT j
  in let cb := compute_extra_budget renv j                       
  in match (sf j, findE penv j, findE cls j, findE tprior tsk) with
     | (Some x, Some y, Some c, Some f) =>
       Some (current_sched_info_A x y (f c) cb)
     | _ => None end.                              

Definition currentSchedInfoP IT (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (j: job_id) : option Current_info :=
  current_sched_info_C IT (JE_sched jenv) (JE_cluster jenv)
                     (JE_csec jenv) (RE_locks renv) tenv j.

Definition currentSchedInfo (renv: list LockInfo)
           (j: job_id) (fi: FInfo) : Current_info :=
  let ji := JInf fi 
  in current_sched_info_A (J_sched ji) (J_csec ji)
                          (job_task_priority fi)
                          (compute_extra_budget renv j).

(******************************************************************)

(* Ephemeral priority *)
Definition EphPriority : Type := (nat * nat) -> (nat * nat).

(* computed from all the reqs *)
Definition computeEphPriority (P: IntegratedPriority)
           (renv: list ReqInfo) (b: bool) (j: job_id) : EphPriority :=
  let rs0 := job_requests renv j 
  in let rs1 := filter CondReq rs0 
  in P rs1 b.                     

(* renv need to include all reqs and the locks updated with
   unconditional ones *)
Definition currentESchedInfoP IT (P: IntegratedPriority)
           (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (j: job_id) : option ECurrent_info :=
  option_Bind (currentSchedInfoP IT jenv renv tenv j)
              (fun x =>
                 let pp := (CR_task_priority x, CR_job_priority x)
                 in let epr := computeEphPriority P
                               (RE_reqs renv) (CR_nptag x) j pp   
                 in Some (ECR_info x epr)).    
  
(* renv need to include all reqs and the locks updated with
   unconditional ones *)
Definition currentESchedInfo (P: IntegratedPriority)
           (renv: Res_envs)
           (j: job_id) (fi: FInfo) : ECurrent_info :=
  let ji := JInf fi
  in let csi := current_sched_info_A
                     (J_sched ji) (J_csec ji)
                     (job_task_priority fi)
                     (compute_extra_budget (RE_locks renv) j)               
  in let pp := (CR_task_priority csi, CR_job_priority csi)
  in let epr := computeEphPriority P (RE_reqs renv) (CR_nptag csi) j pp   
  in ECR_info csi epr.


(*********************************************************************)

(* renv includes those coming unconditional reqs *)
Definition current_T_priority (renv: list LockInfo)
           (j: job_id) (fi: FInfo) : nat :=
  CR_task_priority (currentSchedInfo renv j fi).

Definition current_J_priority (renv: list LockInfo)
           (j: job_id) (fi: FInfo) : nat :=
  CR_job_priority (currentSchedInfo renv j fi).

Definition current_TJ_priority (renv: list LockInfo)
           (j: job_id) (fi: FInfo) : nat * nat :=
  (current_T_priority renv j fi, current_J_priority renv j fi).

Definition current_budget (renv: list LockInfo)
           (j: job_id) (fi: FInfo) : option duration :=
  CR_budget (currentSchedInfo renv j fi).

Definition current_nptag (renv: list LockInfo)
           (j: job_id) (fi: FInfo) : bool :=
  CR_nptag (currentSchedInfo renv j fi).

(*
Definition current_blocktag (renv: list LockInfo)
           (j: job_id) (fi: FInfo) : bool :=
  CR_blocktag (currentSchedInfo renv j fi).

Definition current_blocktagP IM (renv: list LockInfo)
           (tenv: Task_envs) (jenv: Job_envs) (j: job_id) : option bool :=
  let x := Full_info_map IM tenv jenv j
  in match x with
     | Some y => Some (current_blocktag renv j y) | _ => None end.  
*)  

Definition current_int_priority (P: IntegratedPriority)
           (renv: Res_envs)
           (j: job_id) (fi: FInfo) : nat * nat :=
  ECR_integrated_priority (currentESchedInfo P renv j fi).


(** LOCKING PROTOCOL RELATED auxiliary functions ************************)

(* maps resources to requesting jobs *)
Definition mk_lock_req_queue (jrenv: list ReqInfo) (r: res_id) :
  list job_id :=
  let ls1 := EEnv1 (EEnv1 jrenv) 
  in findEE2to1 ls1 (Some r).


(* maps jobs to locked resources, with granting time *)
Definition mk_held_locks (jrenv: list LockInfo)
           (j: job_id) : list (res_id * list (sec_id * time)) :=
  let ls1 := map fst jrenv
  in unoptKeyE (findEE1L ls1 j).

Definition job_requires_res (renv: list ReqInfo) (j: job_id) (r: res_id) :
  bool :=
  let ls := map fst (job_requests renv j)
  in let rs :=
         unoptL (map (fun x => match x with (_, pr, _, _) => pr end) ls)
  in InList rs r.              

Definition job_holds_res (renv: list LockInfo) (j: job_id) (r: res_id) :
  bool :=
  let ls := map fst (mk_held_locks renv j)
  in InList ls r.              

Definition job_holds_res_since (renv: list LockInfo) (j: job_id)
           (r: res_id) : option time :=
  let ls := mk_held_locks renv j
  in match (findE ls r) with
     | Some xs => Some (list_min (map snd xs))
     | _ => None end.                     


(* maps jobs to the list of other jobs they are blocking *)
Definition mk_concur_jobs (jrenv1: list ReqInfo) (jrenv2: list LockInfo)
           (j: job_id) : list job_id :=
  let hldlcks := map fst (mk_held_locks jrenv2 j)
  in let ls1 := map fst jrenv1
  in let ls2 := map fst ls1                                 
  in let rqs := unoptE (EEnvK1 ls2)
  in nodupL _ (concat (map (v_filter_ks rqs) hldlcks)).
                
(** strongly blocked ********************************************)

Definition locked_resources (jrenv: list LockInfo) : list res_id :=
  let ls1 := map fst jrenv
  in let ls2 := map fst ls1                                   
  in nodupL _ (unoptL (map snd ls2)).

(*
Definition Locked_resources (renv: REnv (option (job_id * time))) :
  list res_id :=
  map fst (filter (fun x => is_some (snd x)) renv).
*)

(***********************************************************************)

Definition none_or_zero (x: option nat) : bool :=
  match x with
  | Some 0 => true
  | None => true
  | _ => false end.            

Definition just_rescheduled (curr_t: time) (bdg_t: option time) : bool :=
  match bdg_t with
  | Some t1 => T_eqb t1 curr_t
  | _ => false end.                   

(* non-preemptible. when this is check is used, the rescheduling time
   used to compute the remaining budget has already been updated. so,
   if the job has just run out of budget, the used rescheduling time
   will equal the current time. This is equally the case, if the job
   has just been rescheduled. If the reschedulimg time is undefined,
   it means the job is not on any core (so the question about NP is
   void) *)
Definition non_preemptible IM (tm: TimeMod) (res: Res_envs)   
           (tenv: Task_env) (jenv: Job_envs)
           (j: job_id) : option bool :=                           
  match (currentSchedInfoP IM jenv res tenv j,
         findE (TJE_budget jenv) j) with         
  | (Some x, Some y) =>
      Some (andb (CR_nptag x)
                 (negb (just_rescheduled (TM_time tm) (snd y)))) 
  | _ => None end.     (* error *)         

(* NOT COVERED: 
   can be preempted by higher-priority jobs, won't be preempted just
   for being blocked. Notice that the blocktag is set so that it is
   true iff all the unsatisfied reqs are spinning reqs. *)
Definition non_B_preemptible (tm: TimeMod) (res: Res_envs)  
           (jenv: Job_envs)
           (j: job_id) : option bool :=                           
  match (findE (TJE_budget jenv) j) with         
  | Some y => Some (andb (current_blocktag (RE_reqs res) j)
                         (negb (just_rescheduled (TM_time tm) (snd y)))) 
  | _ => None end.     (* error *)         

(*
Definition non_preemptible IM (tm: TimeMod) (res: Res_envs)  
           (tenv: Task_env) (jenv: Job_envs)
           (j: job_id) : option bool :=
  Bind2 _ andb (non_P_preemptible IM tm res tenv jenv j)
             (non_B_preemptible tm res jenv j).

Definition preemptible IM (tm: TimeMod) (res: Res_envs)  
           (tenv: Task_env) (jenv: Job_envs)
           (j: job_id) : option bool :=
  Lift negb (non_preemptible IM tm res tenv jenv j).
*)

(* TRIVIALLY COVERED (we only allow for B-preemptible jobs): 
   strongly preemptible: will be preempted as soon as gets blocked *)
Definition B_preemptible (tm: TimeMod) (res: Res_envs)  
           (jenv: Job_envs)
           (j: job_id) : option bool :=
  Lift negb (non_B_preemptible tm res jenv j).

(* can be preempted by higher-priority jobs *)
Definition preemptible IM (tm: TimeMod) (res: Res_envs)  
           (tenv: Task_env) (jenv: Job_envs)
           (j: job_id) : option bool :=
  Lift negb (non_preemptible IM tm res tenv jenv j).

(* BNP_job NOT COVERED *)
Variant PSort : Type := NP_job | BNP_job | P_job. 

Definition compute_PSort IM (tm: TimeMod) (res: Res_envs)  
           (tenv: Task_env) (jenv: Job_envs)
           (j: job_id) : PSort :=
  match non_preemptible IM tm res tenv jenv j with
  | Some true => NP_job
  | _ => match non_B_preemptible tm res jenv j with
         | Some true => BNP_job
         | _ => P_job end end.                 

(* was: blocked *)
Definition requesting (jrenv: list ReqInfo) (j: job_id) : bool :=
  match (job_requests jrenv j) with nil => false | _ => true end.   
          
(*  let ls1 := map fst jrenv
  in let ls2 := map snd ls1                                   
  in let xs := unoptL (findEE1to2 ls2 j)   
  in match xs with nil => false | _ => true end.                 
*)

(* these jobs are actualy blocked, but may not be preempted *)
Definition weakly_blocked (jrenv1: list ReqInfo)
           (jrenv2: list LockInfo) (j: job_id) : bool :=
  let ls := locked_resources jrenv2
  in let ls1 := map fst jrenv1
  in let ls2 := map fst ls1                                   
  in let xs := unoptL (findEE1to2 ls2 j)   
  in let ks := filter (InList ls) xs                        
  in match ks with nil => false | _ => true end.                 

(* blocked, spinning, preemptible by higher-priority jobs *)
Definition spinning_blocked (tm: TimeMod) (res: Res_envs) 
           (jenv: Job_envs)
           (j: job_id) : option bool :=
  let jrenv1 := RE_reqs res
  in let jrenv2 := RE_locks res                           
  in let bb := Some (weakly_blocked jrenv1 jrenv2 j)
  in Bind2 _ andb (non_B_preemptible tm res jenv j) bb.

(* blocked, non-preemptible *)
Definition stuck_blocked IM (tm: TimeMod) (res: Res_envs) 
           (tenv: Task_env) (jenv: Job_envs)
           (j: job_id) : option bool :=
  let jrenv1 := RE_reqs res
  in let jrenv2 := RE_locks res                           
  in let bb := Some (weakly_blocked jrenv1 jrenv2 j)
  in Bind2 _ andb (non_preemptible IM tm res tenv jenv j) bb.

(*
Definition spinning_blocked IM (tm: TimeMod) (res: Res_envs) 
           (tenv: Task_env) (jenv: Job_envs)
           (j: job_id) : option bool :=
  let jrenv1 := RE_reqs res
  in let jrenv2 := RE_locks res                           
  in let bb := Some (weakly_blocked jrenv1 jrenv2 j)
  in Bind2 _ andb (P_preemptible IM tm res tenv jenv j)
        (Bind2 _ andb (non_B_preemptible tm res jenv j) bb).
*)

(* XXX blocked and can be preempted: TO THE BLOCK QUEUE
  NOTE: last -> active *)
Definition strongly_blocked IM (tm: TimeMod) (res: Res_envs) 
           (tenv: Task_env) (jenv: Job_envs)
           (j: job_id) : option bool :=
  let jrenv1 := RE_reqs res
  in let jrenv2 := RE_locks res                           
  in let bb := Some (weakly_blocked jrenv1 jrenv2 j)
  in Bind2 _ andb (preemptible IM tm res tenv jenv j) bb.
                               

(* the given task is not task-blocked in the given cluster *)
Definition task_not_blocked_on_core (lenv: Clus_envs)
           (l: clus_id) (t: task_id) (c: core_id) : bool :=
  let cs := task2cores (LE_active lenv) t l
  in InList cs c.                     
  
Definition task_blocked_on_core (lenv: Clus_envs)
           (l: clus_id) (t: task_id) (c: core_id) : bool :=
  negb (task_not_blocked_on_core lenv l t c).

(* the given task is not task-blocked in the given cluster *)
Definition aff_task_not_blocked_on_core IM (lenv: Clus_envs)
           (l: clus_id) (a: aff_id) (t: task_id) (c: core_id) : bool :=
  let cs := task2affinity_cores IM (LE_active lenv) t l a
  in InList cs c.                     
  
Definition aff_task_blocked_on_core IM (lenv: Clus_envs)
           (l: clus_id) (a: aff_id) (t: task_id) (c: core_id) : bool :=
  negb (aff_task_not_blocked_on_core IM lenv l a t c).


(* OK: returns the cores in the affinity ONLY IF the affinity is not
blocked *)
Definition abs2_runnable_in_location_cores IM
           (jaff: Job_info -> aff_id)
           (jclus: Job_info -> clus_id)
           (lenv: Clus_envs)
           (j: job_id) (ji: Job_info) : list core_id :=
  let l := J_cluster ji
  in let a := J_affinity ji
  in let t := job_task (ITasks IM) j
  in task2affinity_cores IM (LE_active lenv) t l a.

(*
Definition abs2_runnable_in_location IM
           (jaff: Job_info -> aff_id)
           (jclus: Job_info -> clus_id)
           (lenv: Clus_envs)
           (j: job_id) (ji: Job_info) : option bool :=
  let cf := Clus_info_map lenv
  in let l := J_cluster ji
  in let a := J_affinity ji
  in let t := job_task (ITasks IM) j                            
  in option_Bind (cf l) (fun x =>                             
          Ret (task_not_blocked_in_location IM l x t a)).
*)

Definition abs2_runnable_on_core IM
           (jaff: Job_info -> aff_id)
           (jclus: Job_info -> clus_id)
           (lenv: Clus_envs)
           (j: job_id) (ji: Job_info) (c: core_id) : bool :=
  InList (abs2_runnable_in_location_cores IM jaff jclus lenv j ji) c. 

Definition JEnv_abs_runnable_on_core IM
           (jaff: Job_info -> aff_id)
           (jclus: Job_info -> clus_id)
           (lenv: Clus_envs)
           (jenv: Job_envs)
           (c: core_id) (j: job_id) : option bool :=
  option_Bind (Job_info_map jenv j)
              (fun ji => Ret (abs2_runnable_on_core IM jaff jclus lenv j ji c)).     
  
Definition runnable_on_core IM 
           (jaff: Job_info -> aff_id)
           (lenv: Clus_envs)
           (jenv: Job_envs)
           (c: core_id) (j: job_id) : option bool :=
  JEnv_abs_runnable_on_core IM jaff J_cluster lenv jenv c j.

(* XXX: task-blocked, back to the READY QUEUE *)
Definition not_runnable_on_core IM 
           (jaff: Job_info -> aff_id)
           (lenv: Clus_envs)
           (jenv: Job_envs)
           (c: core_id) (j: job_id) : option bool :=
  option_Bind (runnable_on_core IM jaff lenv jenv c j) (fun x => Ret x).



(***********************************************************************)

(*  let ls := interfK1 jrenv j in nodupL _ (remove T_eq_dec j ls). *)

(*
           (jenv1: JEnv TJob) (jenv3: JEnv Lock_info)
           (tenv: TEnv Task) (renv2: REnv (option (job_id * time)))
           (j: job_id) : list job_id :=
  let rs := map fst (mk_held_locks renv2 j)
  in filter (fun x => negb (T_eqb x j))
            (nodupL _ (concat (map (mk_lock_req_queue jenv1 jenv3 tenv) rs))).
*)

(*
(* maps resources to requesting jobs, with request time *)
Definition mk_timed_lock_req_queue (jenv: JEnv) : lrqq_type :=
  fun res =>
    let ls := mapE timed_lock_request_list jenv
    in let ws := filter
                   (fun x => let ls := snd x in inList (map fst ls) res) ls
    in map (fun x => (fst x, hd 0 (map snd (snd x)))) ws.               
*)


(*
Definition comp_CSched_info (P: LocalPol)
           (senv: Sched_envs) (renv: Res_envs) : option Sched_info :=
  P senv renv. 
*)

(*
Definition current_affinity_A (* (senv: Sched_envs) (renv: Res_envs) *)
         (x: aff_id) (vs: LPPS) : aff_id :=
  match vs with
  | (Some a, _) => a
  | _ => x end.

Definition current_affinity_B (u: Job_info) : aff_id := 
  current_affinity_A (J_affinity u) (J_csec u). 

Definition current_affinity (env: JEnv aff_id) (penv: JEnv LPPS)
                  (j: job_id) : option aff_id :=
     match (findE env j, findE penv j) with
     | (Some x, Some y) => Some (current_affinity_A x y)
     | _ => None end.

Definition currentAffinity (jenv: Job_envs)
                  (j: job_id) : option aff_id :=
   current_affinity (JE_affinity jenv) (JE_csec jenv) j.        
*)


(*

Fixpoint active_sched_info_A (* (senv: Sched_envs) (renv: Res_envs) *)
         (t: time)
         (u: Sched_info) (vs: LKEnv LPPS) : Sched_info :=
  match vs with
  | nil => u
  | w :: ws => let F := fun s1 t1 => if eqb t1 t then
                                       active_sched_info_A t u ws
                                     else s1                       
    in match w with
               | (_, TMR _ s0 _ t0) => F s0 t0
               | (_, SCT _ _ s0 t0) => F s0 t0 end end.

Fixpoint current_affinity_A (a: aff_id) (vs: LKEnv LPPS) : aff_id :=
  match vs with
  | nil => a
  | w :: ws => let F := current_affinity_A a ws                   
    in match w with
               | (_, TMR _ s0 _ t0) => F 
               | (_, SCT _ x s0 t0) => match x with
                                       | Some y => y
                                       | _ => F end end end.

Definition current_affinity_B (u: Job_info) : aff_id := 
  current_affinity_A (J_affinity u) (J_csec u). 

Definition last_sched_info_B 
         (u: Job_info) : Sched_info := 
  last_sched_info_A (J_sched u) (J_csec u). 

Definition active_sched_info_B (tm: TimeMod)
           (u: Job_info) : Sched_info :=
  active_sched_info_A (TM_time tm) (J_sched u) (J_csec u). 



(*
Fixpoint last_sched_info_A (* (senv: Sched_envs) (renv: Res_envs) *)
         (u: Sched_info) (vs: LKEnv LPPS) : Sched_info :=
  match vs with
  | nil => u
  | w :: ws => let F := fun P =>
                          match P senv renv with
                          | Some x => x
                          | _ => last_sched_info_A senv renv u ws end
               in match w with
                  | (_, TMR P S _ _) => F P
                  | (_, SCT P S _) => F P end end.

Definition prec_sched_info_A (senv: Sched_envs) (renv: Res_envs)
         (u: Sched_info) (vs: LKEnv LPPS) : Sched_info :=
  match vs with
  | nil => u
  | _ :: ws => last_sched_info_A senv renv u ws end. 

Fixpoint base_sched_info_A (senv: Sched_envs) (renv: Res_envs)
         (tm: TimeMod) (u: Sched_info) (vs: LKEnv LPPS) :
  Sched_info := let t := TM_time tm in 
  match vs with
  | nil => u
  | w :: ws => let F := fun P t0 =>
                          let y := last_sched_info_A senv renv u ws
                          in match P senv renv with
                             | Some x => if T_eqb t t0 then y else x 
                             | _ => y end
               in match w with
                  | (_, TMR P _ t0) => F P t0
                  | (_, SCT P t0) => F P t0 end end.


Definition last_sched_info_B (senv: Sched_envs) (renv: Res_envs)
         (u: Job_info) : Sched_info := 
  last_sched_info_A senv renv (J_sched u) (J_csec u). 

Definition prec_sched_info_B (senv: Sched_envs) (renv: Res_envs)
         (u: Job_info) : Sched_info := 
  prec_sched_info_A senv renv (J_sched u) (J_csec u). 

Definition base_sched_info_B (senv: Sched_envs) (renv: Res_envs) 
        (tm: TimeMod) (u: Job_info) : Sched_info := 
  base_sched_info_A senv renv tm (J_sched u) (J_csec u). 
*)


(*
Definition suspend_like IM (res: Res_envs)  
           (tenv: Task_envs) (jenv: Job_envs)
           (j: job_id) : option bool :=                           
     match (currentSchedInfoP IM jenv res tenv j) with         
     | Some x => Some (CR_suspend x) 
     | _ => None end.     (* error *)         

Definition reenqueue_like IM (res: Res_envs)  
           (tenv: Task_envs) (jenv: Job_envs)
           (j: job_id) : option bool :=                           
     match (currentSchedInfoP IM jenv res tenv j) with         
     | Some x => Some (negb (CR_suspend x)) 
     | _ => None end.     (* error *)         
*)
(*
Definition PS_preemptible IM (res: Res_envs)  
           (tenv: Task_envs) (jenv: Job_envs)
           (j: job_id) : option bool :=
  Bind2 _ andb
        (P_preemptible IM res tenv jenv j) (suspend_like IM res tenv jenv j).
 
Definition PY_preemptible IM (res: Res_envs)  
           (tenv: Task_envs) (jenv: Job_envs)
           (j: job_id) : option bool :=
  Bind2 _ andb
        (P_preemptible IM res tenv jenv j) (reenqueue_like IM res tenv jenv j).
 
Definition BS_preemptible IM (res: Res_envs)  
           (tenv: Task_envs) (jenv: Job_envs)
           (j: job_id) : option bool :=
  Bind2 _ andb
        (B_preemptible IM res tenv jenv j) (suspend_like IM res tenv jenv j).
 
Definition BR_preemptible IM (res: Res_envs)  
           (tenv: Task_envs) (jenv: Job_envs)
           (j: job_id) : option bool :=
  Bind2 _ andb
        (B_preemptible IM res tenv jenv j) (reenqueue_like IM res tenv jenv j).
*)



(*********************************************************************)

Definition last_sched_info (senv: Sched_envs) (penv: JEnv (LKEnv LPPS))
                  (j: job_id) : option Sched_info :=
  let sf := Sched_info_map senv
  in match (sf j, findE penv j) with
     | (Some x, Some y) => Some (last_sched_info_A x y)
     | _ => None end.                              
  
Definition active_sched_info (tm: TimeMod)
           (senv: Sched_envs) (penv: JEnv (LKEnv LPPS))  
                  (j: job_id) : option Sched_info :=
  let sf := Sched_info_map senv
  in match (sf j, findE penv j) with
     | (Some x, Some y) => Some (active_sched_info_A (TM_time tm) x y)
     | _ => None end.                              

Definition last_sched_info (senv: Sched_envs) (penv: JEnv (LKEnv LPPS))
                  (j: job_id) : option Sched_info :=
  let sf := Sched_info_map senv
  in match (sf j, findE penv j) with
     | (Some x, Some y) => Some (last_sched_info_A x y)
     | _ => None end.                              

Definition current_affinity (env: JEnv aff_id) (penv: JEnv (LKEnv LPPS))
                  (j: job_id) : option aff_id :=
     match (findE env j, findE penv j) with
     | (Some x, Some y) => Some (current_affinity_A x y)
     | _ => None end.                              

Definition activeSchedInfo (tm: TimeMod) (jenv: Job_envs)
                  (j: job_id) : option Sched_info :=
   active_sched_info tm (JE_sched jenv) (JE_csec jenv) j.        

Definition lastSchedInfo (jenv: Job_envs)
                  (j: job_id) : option Sched_info :=
   last_sched_info (JE_sched jenv) (JE_csec jenv) j.        

Definition currentAffinity (jenv: Job_envs)
                  (j: job_id) : option aff_id :=
   current_affinity (JE_affinity jenv) (JE_csec jenv) j.        

*)

(*
Definition currentSchedInfoB (tm: TimeMod) (jenv: Job_envs)
                  (ji: Job_info) : Sched_info :=
   current_sched_info_B tm (JE_sched jenv) ji.        
*)


(*
(* the given task is not task-blocked in the given cluster *)
Definition task_not_blocked_in_location (tenv: Task_envs)
           (l: clus_id) (ci: Clus_info)
           (t: task_id) (a: aff_id) : bool :=
  andb (InList (L_active ci t) a) (task_has_budget tenv t l).

Definition task_blocked_in_location (tenv: Task_envs)
           (l: clus_id) (ci: Clus_info)
           (t: task_id) (a: aff_id) : bool :=
  negb (task_not_blocked_in_location tenv l ci t a).
*)

(*
(* to be used in future *)
Definition task_not_blocked_on_core (ci: Core_info)
           (t: task_id) : bool :=
  match C_task ci with
  | Some tsk => T_eqb tsk t
  | _ => true end.                    
  
Definition task_blocked_on_core (ci: Core_info)
           (t: task_id) : bool :=
  negb (task_not_blocked_on_core ci t).
*)

(*
Definition task_blocked_in_cluster (ci: Clus_info)
           (t: task_id) : bool :=
  negb (task_not_blocked_in_cluster ci t).
*)
(*
Definition affinity_ok_for_task (ti: Task_info) (a: aff_id) : bool :=
  InList (T_affinities ti) a.
*)


(************************************************************************)

(*
Definition base_affinity (t: time) (x: Job_info) : aff_id :=
  SJ_affinity (base_sched_info t x).

Definition base_cluster (t: time) (x: Job_info) : clus_id :=
  SJ_cluster (base_sched_info t x).
  
Definition job_base_priority (t: time) (x: Job_info) : option nat :=
  SJ_priority (base_sched_info t x).

Definition job_base_budget (t: time) (x: Job_info) : option duration :=
  SJ_budget (base_sched_info t x).

*)

(*
Fixpoint prec_sched_info_A (t: time) (u: Sched_info) (vs: LKEnv LPPS) :
  Sched_info :=
  match vs with
  | nil => u
  | w :: ws => let y := base_sched_info_A t u ws  
    in match w with
               | (_, TMR _ _) => y 
               | (_, SCT _ x t0) => if T_eqb t t0 then y else x end end.
*)

(*
Fixpoint has_prior_switched (t: time) (vs: SEnv LPPS) : bool :=
  match vs with
  | nil => false
  | (_, TMR _ _) :: ws => has_prior_switched t ws             
  | (_, SCT _ _ t0) :: ws =>
    if T_eqb t t0 then has_prior_switched t ws else true end.

Fixpoint LPPS_on (vs: SEnv LPPS) : bool :=
  match vs with
  | nil => false
  | w :: ws => match w with            
               | (_, PSNil) => LPPS_on ws  
               | (_, NP _ b) => b
               | (_, PSBoost _ b) => b
               | (_, PSInherit _ b) => b
               | (_, PSMigr _ b) => b end end.                     


(*
Definition base_sched_info_A (u: Sched_info) (vs: SEnv LPPS) :
  Sched_info := if (LPPS_on vs) then (current_sched_info_A u vs) else u.
*)

Definition switch_on_last (vs: SEnv LPPS) : SEnv LPPS :=
  match vs with
  | nil => nil
  | w :: ws => match w with           
               | (_, PSNil) => vs   
               | (a, NP x b) => (a, NP x true) :: ws 
               | (a, PSBoost x b) => (a, PSBoost x true) :: ws 
               | (a, PSInherit x b) => (a, PSInherit x true) :: ws
               | (a, PSMigr x b) => (a, PSMigr x true) :: ws end end.  
                                                     
*)


(*
     match (currentSchedInfoP IM jenv res tenv j) with         
     | Some x => match (CR_blockbeh x) with
                 | SpinT => Some false   (* remove input option? *) 
                 | _ => Some (weakly_blocked jrenv1 jrenv2 j)
                 end
     | _ => None end.     (* error *)         

Definition strongly_blocked_to_preempt IM (res: Res_envs) 
           (tenv: Task_envs) (jenv: Job_envs)
           (j: job_id) : option bool :=
  let jrenv1 := RE_reqs res
  in let jrenv2 := RE_locks res                           
  in match (currentSchedInfoP IM jenv res tenv j) with         
     | Some x => match (CR_blockbeh x) with
                 | PreemptT => Some (weakly_blocked jrenv1 jrenv2 j)
                 | _ => Some false   (* remove input option? *) 
                 end
     | _ => None end.     (* error *)         


Definition strongly_blocked_to_suspend IM (res: Res_envs) 
           (tenv: Task_envs) (jenv: Job_envs)
           (j: job_id) : option bool :=
  let jrenv1 := RE_reqs res
  in let jrenv2 := RE_locks res                           
  in match (currentSchedInfoP IM jenv res tenv j) with         
     | Some x => match (CR_blockbeh x) with
                 | SuspendT => Some (weakly_blocked jrenv1 jrenv2 j)
                 | _ => Some false   (* remove input option? *) 
                 end
     | _ => None end.     (* error *)         
*)
(*
Definition task_has_budget (tenv: Task_env) (t: task_id)
           (l: clus_id) : bool :=
  match (findE (TE_budget tenv) t) with
  | Some x => match x l with
              | Some y => if eqb y 0 then false else true
              | _ => true end                                        
  | _ => false end.                                                
*)


(************************************************************************)

(*
Definition abs_runnable_on_core IM
           (jaff: Job_info -> aff_id)
           (jclus: Job_info -> clus_id)
           (lenv: Clus_envs)
           (tenv: Task_envs) (jenv: Job_envs)
           (j: job_id) (c: core_id) : option bool :=
  let cf := Clus_info_map lenv
  in let A := IArch IM
  in let l := A_core2cluster A c                                  
  in option_Bind (Job_info_map jenv j)
         (fun ji => let t := job_task (ITasks IM) j   (* ji_task_id ji *)
                    in let a := jaff ji
                    in let l1 := jclus ji                        
                    in option_Bind (Task_info_map tenv t)
                          (fun ti => option_Bind (cf l)
                             (fun li => option_Ret       
                           (andb (andb (affinity_ok_for_task ti a)
                                  (task_not_blocked_in_cluster li t))
                            (andb (T_eqb l l1)
                                  (InList (A_core2affinities A c) a)))))). 
                                             

Definition runnable_on_core IM (tm: TimeMod) (res: Res_envs)
           (lenv: Clus_envs)
           (tenv: Task_envs) (jenv: Job_envs)
           (j: job_id) (c: core_id) : option bool :=
  abs_runnable_on_core IM (fun x => SJ_affinity (baseSchedInfoB tm jenv res x))
                       (fun x => J_cluster x)
                       lenv tenv jenv j c.


(*
Definition strongly_blocked_base (renv: REnv (option (job_id * time)))
           (x: Lock_info) (tsk: Task) : bool := 
(*           (renv: Res_envs) (ji: Job_info) : bool :=  *)
  let ls := resource_reqs x tsk
  in let ks := filter (fun x => InList (Locked_resources renv) x) ls
  in match ks with nil => false | _ => true end.                 
*)
(*
Definition strongly_blocked (renv: Res_envs) 
           (x: FInfo) : bool :=
  strongly_blocked_base (RE_locked renv) (J_lock (JInf x)) (T_task (TInf x)).
*)

*)

(******************************************************************)
(***************** REINTEGRATE 
(* Migration-related auxiliary functions *)

(* plain association of jobs to targets, based on designation in
   Job_info *)
Definition TargetMap {T: Type} (ff: Job_info -> T) (env: JEnv) :
  list (T * (task_id * job_id)) :=
  map (fun x => (ff (snd x), (ji_task_id (snd x), fst x))) env.

(* current assignment of targets to job, based on designation in
   Job_info *)
Definition TargetAssgn {T: Type} (ff: Job_info -> T) (env: JEnv) :
  list (job_id * (task_id * T)) :=
  mapE (fun x => (ji_task_id x, ff x)) env.

(* gives the list of jobs of each tasks scheduled on a target (either
   cluster or core) *)
Definition TargetEnv (ff: Job_info -> nat)
           (env: JEnv) (cs: list nat) (ts: list task_id) : 
  list (cluster_id * list (task_id * list job_id)) :=
  collectE2 (collectE cs (TargetMap ff env)) ts.

(* gives the number of jobs of each tasks scheduled on a target *)
Definition TargetCount (ff: Job_info -> nat) (env: JEnv)
           (cs: list nat) (ts: list task_id) :
   list (nat * list (task_id * nat)) := countE2 (TargetEnv ff env cs ts).


(* plain association of jobs to targets, based on designation in
   Job_info *)
Definition TargetMapP {T: Type} (ff: Job_info -> option T) (env: JEnv) :
  list (T * (task_id * job_id)) :=
  unoptionRevE (map (fun x => (ff (snd x), (ji_task_id (snd x), fst x))) env).

(* current assignment of targets to job, based on designation in
   Job_info *)
Definition TargetAssgnP {T: Type} (ff: Job_info -> option T) (env: JEnv) :
  list (job_id * (task_id * T)) :=
  unoptionE2 (mapE (fun x => (ji_task_id x, ff x)) env).

(* gives the list of jobs of each tasks scheduled on a target (either
   cluster or core) *)
Definition TargetEnvP (ff: Job_info -> option nat)
           (env: JEnv) (cs: list nat) (ts: list task_id) : 
  list (cluster_id * list (task_id * list job_id)) :=
  collectE2 (collectE cs (TargetMapP ff env)) ts.

(* gives the number of jobs of each tasks scheduled on a target *)
Definition TargetCountP (ff: Job_info -> option nat) (env: JEnv)
           (cs: list nat) (ts: list task_id) :
   list (nat * list (task_id * nat)) := countE2 (TargetEnvP ff env cs ts).


(* defines the cores on which a job can run - determined by cluster
   and affinity *)
Definition job_target_cores (lenv: LEnv) (fenv: FEnv) 
           (j: job_id) : list core_id :=
  match (findE fenv j) with
  | Some fi => let ji := JInf fi
               in let a := affinity ji                
               in let l := designated_cluster ji                
                  in match (findE lenv l) with
                     | Some x => affinity_cores x a
                     | _ => nil end
  | _ => nil end.                     

*)
(**********************************************************************)
(*************** REINTEGRATE 
(* Auxiliary functions for environments *)

(* for each job id, combines job and task info; defined only if both
   are *)
Definition Full_info (tenv: TEnv) (env: JEnv) (j: job_id) :
  option (job_id * FInfo) :=
  match (findE env j) with
  | None => None
  | Some x => match findE tenv (ji_task_id x) with
              | None => None
              | Some y => Some (j, (FI y x)) end end.            

(* construct the full job environment; also removes duplicates from
   env (though there should be none) *)
Definition mkFEnv (tenv: TEnv) (env: JEnv) : FEnv :=
  unoptionL (map (Full_info tenv env) (job_id_list env)).

(* back from full environment to job and taks envs *)
Definition destFEnv (fenv: FEnv) : JEnv * TEnv :=
  (map (fun x => (fst x, JInf (snd x))) fenv,
  nodupE (map (fun x => (ji_task_id (JInf (snd x)), TInf (snd x))) fenv)).

(* for each core id, combines core and cluster info *)
Definition Proc_info (lenv: LEnv) (cenv: CEnv) (c: core_id) :
  option (core_id * (Cluster_info * Core_info)) :=
  match (findE cenv c) with
  | None => None
  | Some x => match findE lenv (core_cluster x) with
              | None => None
              | Some y => Some (c, (y, x)) end end.            

(* construct the full core environment; also removes duplicates from
   env (though there should be none) *)
Definition mkPEnv (lenv: LEnv) (env: CEnv) : PEnv :=
  unoptionL (map (Proc_info lenv env) (nodupN (map fst env))).

(* restrict core environment to cluster *)
Definition mkCEnvC (cenv: CEnv) (c: cluster_id) : CEnv :=
  filter (fun x => eqb c (core_cluster (snd x))) cenv.

(* restrict job environment to cluster *)
Definition mkJEnvC (env: JEnv) (c: cluster_id) : JEnv :=
  filter (fun x => eqb c (designated_cluster (snd x))) env.

(* restrict full job environment to cluster *)
Definition mkFEnvC (tenv: TEnv) (env: JEnv) (c: cluster_id) : FEnv :=
  unoptionL (map (Full_info tenv env) (job_id_list (mkJEnvC env c))).

(**********************************************************************)

(** TYPE ABBREVIATIONS for state data maps *)

(* executing job map type: optionally maps cores to executing jobs *)
Definition cex_type : Type := core_id -> option job_id.

(* locking map type: optionally maps each resource to locking
   job and granting time. None means the resource is available *)
Definition lckm_type : Type := res_id -> option (job_id * time).

(* lock request queue type: maps each resource to the list of the jobs
   requesting it with the request issue time *)
Definition lrqq_type : Type := res_id -> list (job_id * time).

(********************************************************************)

(* Auxiliary functions for state data maps *)

(* construct the executing job map *)
Definition mk_cur_executing (cenv: CEnv) : cex_type :=
  fun c => match (findE cenv c) with
             | Some x => ci_job x
             | _ => None end.

(* construct the executing task map *)
Definition mk_exec_tasks (cenv: CEnv) : core_id -> option task_id :=
    fun c => match (findE cenv c) with
             | Some x => ci_task x
             | _ => None end.

(* construct the locking map *)
Definition mk_locking_map (renv: REnv) : lckm_type :=
    fun r => match (findE renv r) with
             | Some x => ri_locked x
             | _ => None end.

(********************************************************************)

(* LOCKING PROTOCOL RELATED auxiliary functions *)

(* maps resources to requesting jobs *)
Definition mk_lock_req_queue (jenv: JEnv) : res_id -> list job_id :=
  fun res =>
    let ls := filter (fun x => inList
                 ((*lock_request_list *) resource_reqs (snd x)) res) jenv
    in map fst ls.                 

(* maps resources to requesting jobs, with request time *)
Definition mk_timed_lock_req_queue (jenv: JEnv) : lrqq_type :=
  fun res =>
    let ls := mapE timed_lock_request_list jenv
    in let ws := filter
                   (fun x => let ls := snd x in inList (map fst ls) res) ls
    in map (fun x => (fst x, hd 0 (map snd (snd x)))) ws.               

(* maps jobs to locked resources, with granting time *)
Definition mk_held_locks (renv: REnv) (j: job_id) : list (res_id * time) :=
  let ls := unoptionE (mapE ri_locked renv)
  in let hs := filter (fun x => let y := snd x in eqb j (fst y)) ls
  in map (fun x => (fst x, snd (snd x))) hs.                    

(* maps jobs to the list of other jobs they are blocking *)
Definition mk_concur_jobs (jenv: JEnv) (renv: REnv) (j: job_id) :
  list job_id :=
  let rs := map fst (mk_held_locks renv j)
  in filter (fun x => negb (eqb x j))
            (nodupN (concat (map (mk_lock_req_queue jenv) rs))).             

(* maps jobs to missing resources, with request time *)
Definition comp_missing_locks (renv: REnv) (j: job_id) (ji: Job_info) :
  list (res_id * time) :=
  let rs0 := timed_lock_request_list ji
  in let rs1 := map fst (mk_held_locks renv j)
  in filter (fun x => negb (inList rs1 (fst x))) rs0.                  

(* maps jobs to their earliest missing resource request time *)
Definition comp_first_request_time (renv: REnv) (j: job_id) (ji: Job_info) :
  option time :=
  let ts := map snd (comp_missing_locks renv j ji)
  in min_list ts.              

Definition mk_missing_locks (j: job_id) (ji: Job_info) :
  list (res_id * time) :=
  let rs0 := timed_lock_request_list ji
  in let rs1 := map fst (held_locks ji)
  in filter (fun x => negb (inList rs1 (fst x))) rs0.                  

Definition mk_first_request_time (j: job_id) (ji: Job_info) :
  option time :=
  let ts := map snd (mk_missing_locks j ji)
  in min_list ts.              

*)
(**********************************************************************)

(************* REINTEGRATE 

(*** Boolean predicates on jobs (preemption, blocking, current execution) 
   and related auxiliary functions *)

(** Task-blocked jobs *)

(* the given task is not task-blocked in the given cluster *)
Definition task_not_blocked_in_cluster_info (ci: Cluster_info)
           (t: task_id) : bool :=
  inList (active_tasks ci) t.

Definition task_blocked_in_cluster_info (ci: Cluster_info)
           (t: task_id) : bool :=
  negb (task_not_blocked_in_cluster_info ci t).

(* the given task is not task-blocked in the given cluster, wrt the
   cluster environment*)
Definition task_not_blocked_in_cluster (lenv: LEnv) (i: cluster_id)
           (t: task_id) : bool :=
  match (findE lenv i) with
  | Some x => task_not_blocked_in_cluster_info x t
  | _ => false end.                                        

(* the given job is not task-blocked in the given cluster, wrt the
   cluster environment*)
Definition job_not_task_blocked_in_cluster (lenv: LEnv)
           (env: JEnv) (i: cluster_id) (j: job_id) : bool :=
  match (findE env j) with
  | Some x => task_not_blocked_in_cluster lenv i (ji_task_id x)
  | _ => false end.                                        

(* the given task is not task-blocked in the given core (notice:
   task-blocking still depends on the cluster environment) *)
Definition task_not_blocked_in_core_info (lenv: LEnv) (ci: Core_info)
           (t: task_id) : bool :=
  match (findE lenv (core_cluster ci)) with
  | Some li => inList (active_tasks li) t
  | _ => false end.                    

Definition task_blocked_in_core_info (lenv: LEnv) (ci: Core_info)
           (t: task_id) : bool :=
  negb (task_not_blocked_in_core_info lenv ci t).

(* the given job is not task-blocked in the given core, wrt the core
   environment*)
Definition task_not_blocked_on_core (cenv: CEnv) (lenv: LEnv)
           (i: core_id) (t: task_id) : bool :=
  match (findE cenv i) with
  | Some x => task_not_blocked_in_core_info lenv x t
  | _ => false end.                                        

Definition task_blocked_on_core (cenv: CEnv) (lenv: LEnv)
           (i: core_id) (t: task_id) : bool :=
  match (findE cenv i) with
  | Some x => task_blocked_in_core_info lenv x t
  | _ => false end.                                        

(* the given job is not task-blocked on the given core, wrt the
   core environment*)
Definition job_not_task_blocked_on_core (cenv: CEnv) (lenv: LEnv)
           (env: JEnv) (i: core_id) (j: job_id) : bool :=
  match (findE env j) with
  | Some x => task_not_blocked_on_core cenv lenv i (ji_task_id x)
  | _ => false end.                                        

Definition job_task_blocked_on_core (cenv: CEnv) (lenv: LEnv)
           (env: JEnv) 
           (i: core_id) (j: job_id) : bool :=
  match (findE env j) with
  | Some x => task_blocked_on_core cenv lenv i (ji_task_id x)
  | _ => false end.                                        

(* task-blocked core: the scheduled job task is not included in the
   cluster of the tasks allowed on the core *)
Definition task_blocked_core (lenv: LEnv) (ci: Core_info) : bool :=
  match (ci_task ci, findE lenv (core_cluster ci)) with
  | (Some ti, Some l) => task_blocked_in_cluster_info l ti
  | _ => false end.                  

Definition not_task_blocked_core (lenv: LEnv) (ci: Core_info) : bool :=
  negb (task_blocked_core lenv ci).


(** Preemptible jobs *)

(* strict preemptibility: being outside the non-preemptible
   sections. if executing, the job is currently (at the current point
   in service) outside all the non-preemptible sections *)
Definition not_non_preemptible (ji: Job_info) : bool :=
  let t := service ji 
  in let ls := np_slices ji 
  in let gs := preemptive_secs ji 
  in orb 
  (orb (andb (outside_intvs t ls) (lift_eqb (job_budget ji) None))
       (lift_eqb (rem_budget ji) (Some 0)))
  (orb (negb (is_NP ji)) (within_intvs t gs)).

(* wider preemptibility: if executing, the job is either strictly
   preemptible, or blocked, or completed *)
Definition defacto_preemptible (x: Job_info) : bool :=
         orb (orb (not_non_preemptible x) (blocked x)) (negb (pending x)).

(** Executing jobs *)

(* the job is on the core, nominally executing. It may be either
   receiving service, blocked or task-blocked. In the latter case, it
   is just waiting for preemption. In case it is blocked, it is
   waiting either for resource allocation or preemption. *)
Definition on_core_jobs (cenv: CEnv) : list job_id :=
  mapP ci_job (map snd cenv).

(* the job is on the core, and it is not task-blocked *)
Definition executing_jobs (lenv: LEnv) (cenv: CEnv) : list job_id :=
  mapP ci_job (filter (not_task_blocked_core lenv) (map snd cenv)).

Definition on_core (cenv: CEnv) (j: job_id) : bool :=
  inList (on_core_jobs cenv) j.

Definition executing (lenv: LEnv) (cenv: CEnv) (j: job_id) : bool :=
  inList (executing_jobs lenv cenv) j.

Fixpoint which_core (cenv: CEnv) (j: job_id) : option core_id :=
  match cenv with
  | nil => None
  | c :: cs => let k := which_core cs j
    in match (ci_job (snd c)) with
       | Some x => if (eqb x j) then Some (fst c) else k
       | _ => k
       end end.         
    
(** Core-runnable jobs *)

Definition can_run_on_target (lenv: LEnv) (fenv: FEnv) 
           (j: job_id) (c: core_id) : bool :=
    match findE fenv j with
    | None => false
    | Some fi => inList (job_target_cores lenv fenv j) c end.

Definition can_run_on (lenv: LEnv) (fenv: FEnv) 
           (j: job_id) (c: core_id) : bool :=
  can_run_on_target lenv fenv j c. 

Definition can_carry_on (tenv: TEnv) (env: JEnv) (lenv : LEnv) (cenv: CEnv)
           (l: cluster_id) (j : job_id) : bool :=
 let fenv := mkFEnvC tenv env l in
  match (which_core cenv j) with
  | Some c => can_run_on lenv fenv j c
  | _ => false end.                       
  

(** Schedulable jobs *)

(* the given job can run on the given core, is not task-blocked there,
   and it is not blocked (closely related to Prosa JobReady) *)
Definition finfo_schedulable_on_core (lenv: LEnv)
           (fenv: FEnv) (cenv: CEnv) (ci: core_id) 
           (x: job_id * FInfo) : bool := 
  andb (andb (can_run_on_target lenv fenv (fst x) ci)
             (task_not_blocked_on_core cenv lenv ci
                                         (ji_task_id (JInf (snd x)))))
             (negb (blocked (JInf (snd x)))).                
  
Definition fenv_schedulable_on_core (lenv: LEnv)
           (fenv: FEnv) (cenv: CEnv) (ci: core_id) 
           (i: job_id) : bool :=
  match (findE fenv i) with
  | Some x => finfo_schedulable_on_core lenv fenv cenv ci (i, x)
  | _ => false end.                                     

Definition schedulable_on_core 
           (tenv: TEnv) (env: JEnv) (lenv: LEnv) (cenv: CEnv) (ci: core_id)
           (x: job_id) : bool :=
  fenv_schedulable_on_core lenv (mkFEnv tenv env) cenv ci x.


*)

(***************** REINTEGRATE

(*********************************************************************)
(**** REDUNDANT *****************************************************)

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

(* reorder the cores, by putting the idle ones first (these includes
   those that are preempted by task-blocking) *)
Definition reorder_cores (cenv: CEnv) : CEnv :=
  let pcs := part_idle_cores cenv in
  fst pcs ++ snd pcs.     

*)



(*******************************************************************)
(* SUPERSEDED 
(* TDMA active task queue type *)
Definition taqs_type : Type := core_id -> list task_id.

(* active job queue type *)
Definition jaqs_type : Type := core_id -> task_id -> list job_id.

(*********************************************************************)

(*** ARCHITECTURAL POLICIES ******************************************)

(* CLSTR: clustered - a generalisation of global and partitioned
(global: clusters include all cores; partitioned: clusters are
singletons). DSCAS (partitioned): designated core assignment, the core
is uniquely designed for each job. *)
Variant APol := CLSTR | DSCAS.

(* Architectural policy: ACPL (arrival core policy) determines whether
a job can only start executing on its arrival core (DSCAS) or not
(CLSTR); JMPL (job migration policy) determines whether a job cannot
migrate further in their execution (DSCAS) or else can (CLSTR).  *)
Record ArchPol : Type := AP { ACPL : APol ;
                              JMPL : APol ;
                             }.

(* defines the cores on which a job can run - either those determined 
   by the cluster information associated with the task, or the designated 
   core associated with the job *)
Definition arch_target_cores (A: APol) (lenv: LEnv) (fenv: FEnv) 
           (j: job_id) : list core_id :=
  match (findE fenv j) with
  | Some fi => match A with
               | CLSTR =>
                 concat (map (cluster2cores lenv) (clusters (TInf fi)))
               | DSCAS => [designated_core (JInf fi)] end 
                  (* match (designated_core (JInf fi)) with
                          | Some x => [x] | _ => nil end end *)
  | _ => nil end.               
*)


