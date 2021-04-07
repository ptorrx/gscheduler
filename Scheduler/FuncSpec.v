Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Require Import AuxLib.
Require Import ArrivalData.
Require Import DataStruct.
Require Import DataLib.
Require Import State.
Require Import SchedAuxLib.
Require Import SchedLib.

Import ListNotations.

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

(* j1 has higher priority than j2 (higher priority = lower value).
   Higher or equal reduces to higher with DPriorRel. *)
Definition DPrior_HEqB (TP: TPSpec) (c: cluster_id)     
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
                             match (DPrior_HEqB TP c p z) with
                             | true => Some p
                             | false => Some z end
                           end
             end.                

(* lifted priority relation with error handling *)
Definition Abs_Prior_HEq 
           (tenv: TEnv) (env: JEnv)
           (ff: cluster_id -> (job_id * FInfo) -> (job_id * FInfo) -> bool)   
           (c: cluster_id) (j1 j2: job_id) : RS bool :=
  let fenv := mkFEnvC tenv env c in
  match (findE fenv j1, findE fenv j2) with
   (* OK *) 
  | (Some fi1, Some fi2) => Ret (ff c (j1, fi1) (j2, fi2))
   (* error, irrelevant *)                                   
  | (Some fi, None) => ErrorN (* true *)
   (* error *)                      
  | (None, _) => ErrorN (* false *)
  end.                 


(* j1 has higher priority than j2 (higher priority = lower value);
   false in case j1 gives an error *)
Definition DPrior_HEq (TP: TPSpec)
           (tenv: TEnv) (env: JEnv) (c: cluster_id)   
           (j1 j2: job_id) : RS bool :=
  Abs_Prior_HEq tenv env (DPrior_HEqB TP) c j1 j2.


(* cluster priority *)
Definition ClusterPRel (P: ClusterPol) (c1 c2: cluster_id) : comparison :=
  compareF P c1 c2 (compare c1 c2).

Definition ClstPrior (P: ClusterPol) (c1 c2: cluster_id) : bool :=
  match (ClusterPRel P c1 c2) with
  | Gt => false
  | _ => true
  end.         

(* priority relation corrected with locking protocol *)
Definition LP_Prior_HEqB (TP: TPSpec) (LP: LockProtocol)
           (tenv: TEnv) (env: JEnv) (c: cluster_id)   
           (j1 j2: (job_id * FInfo)) : bool :=
  let v := lp_protocol_pre LP (JInf (snd j1)) (JInf (snd j2)) 
  in let fenv := mkFEnvC tenv env c in
     match v with
     | Some w => w
     | _ => DPrior_HEqB TP c j1 j2 end.            

Definition LP_Prior_HEq (TP: TPSpec) (LP: LockProtocol)
           (tenv: TEnv) (env: JEnv) (c: cluster_id)   
           (j1 j2: job_id) : RS bool :=
  Abs_Prior_HEq tenv env (LP_Prior_HEqB TP LP tenv env) c j1 j2.

(********************************************************************)
(* Ordering of the cores *)

Definition XFEnv : Type :=
  list (core_id * (Core_info * option (job_id * FInfo))).

(* for each core id, combines core info and full info *)
Definition XFull_info (tenv: TEnv) (env: JEnv) (cenv: CEnv) (c: core_id) :
  option (core_id * (Core_info * option (job_id * FInfo))) :=
  let fenv := mkFEnv tenv env 
  in match (findE cenv c) with
     | Some ci => match (tj_job (tjob ci)) with
             | Some j => Some (c, (ci, findE2 fenv j))
             | _ => None end
     | _ => None end.          
  
(* construct the executing full job environment *)
Definition mkXFEnv (tenv: TEnv) (env: JEnv) (cenv: CEnv) : XFEnv :=
  unoptionL (map (XFull_info tenv env cenv) (map fst cenv)).

(* restrict xf env to the cores in a cluster *)
Definition restrict_CEnv (cenv: CEnv) (lenv: LEnv) (c: cluster_id) :
  CEnv := match (findE lenv c) with
          | Some li => filter (fun x => inList (cls_cores li) (fst x)) cenv
          | _ => nil end.                    

(* construct restrict xf environment *)
Definition mkXFEnvC (tenv: TEnv) (env: JEnv) (cenv: CEnv) (lenv: LEnv)
           (c: cluster_id) : XFEnv :=
  let cenv1 := restrict_CEnv cenv lenv c
  in mkXFEnv tenv env cenv1.                           

(* priority relation over cores, defined by the priority relation
   between running jobs. idle cores have lowest priority. *)
Definition XPrior_HEqB (TP: TPSpec) (LP: LockProtocol)
        (tenv: TEnv) (env: JEnv) (l: cluster_id)   
        (c1 c2: (core_id * (Core_info * option (job_id * FInfo)))) : bool :=
  let pj1 := snd (snd c1)
  in let pj2 := snd (snd c2)
     in match (pj1, pj2) with
        | (Some fj1, Some fj2) => LP_Prior_HEqB TP LP tenv env l fj1 fj2
        | (None, Some _) => false
        | _ => true end.                      

(* sorted restricted xf environment: we reverse the order, as we want
   to start from lower priorirty cores *)
Definition SortedXFEnv1 (TP: TPSpec) (tenv: TEnv) (env: JEnv)
           (c: cluster_id) : FEnv :=
  rev (qsort (DPrior_HEqB TP c) (mkFEnvC tenv env c)).

(* sorted xf environment *)
Definition SortedXFEnv (TP: TPSpec) (LP: LockProtocol)
            (tenv: TEnv) (env: JEnv) 
            (renv: REnv) (cenv: CEnv) (lenv: LEnv) 
           (c: cluster_id) : XFEnv :=
  rev (qsort (XPrior_HEqB TP LP tenv env c) (mkXFEnvC tenv env cenv lenv c)).


(**** Sorting jobs ***************************************************)

(* sorted full environment *)
Definition SortedFEnv1 (TP: TPSpec) (tenv: TEnv) (env: JEnv)
           (c: cluster_id) : FEnv :=
  qsort (DPrior_HEqB TP c) (mkFEnvC tenv env c).

(* sorted full environment *)
Definition SortedFEnv (TP: TPSpec) (LP: LockProtocol)
            (tenv: TEnv) (env: JEnv)
            (renv: REnv) (lenv: LEnv)
           (c: cluster_id) : FEnv :=
  qsort (LP_Prior_HEqB TP LP tenv env c) (mkFEnvC tenv env c).

(* maximum priority job in the environment *)
Definition max_priority (TP: TPSpec) (tenv: TEnv) (env: JEnv)
           (c: cluster_id) : option (job_id * FInfo) :=
  max_prior TP c tenv env (map fst (mkJEnvC env c)).

(* sorted cluster environment *)
Definition SortedClusters (P: ClusterPol) (lenv: LEnv) : list cluster_id :=
  qsort (ClstPrior P) (map fst lenv).


(******** Generalised scheduling: basic actions ***********************)

(* auxiliary: updates the resource environment with a locking by i for
   r at t; returns None if r is already locked by another job *)
Definition update_res_env1 (i: job_id) (t: time) (r: res_id) (renv: REnv) :
  RS (option REnv) :=
  match (findE renv r) with
   (* OK: r is in environment *) 
  | Some (RFI x1 x2 x3) => match x2 with
                (* r is already locked *)          
               | Some (j, _) =>   
                 if Nat.eqb i j
                   (* r is already locked by i *)
                 then Ret (Some renv)
                   (* r is locked by another job; it implies that i is
                      strongly blocked *)
                 else Ret None
                  (* r is available, and gets locked by i *)      
               | None => Ret (Some (updateE renv r (RFI x1 (Some (i, t)) x3)))
               end
   (* error: r is not in environment *)                       
  | None => ErrorN                         
  end.

(* auxiliary: updates the resource environment with a list of lockings
   by i for resources rs at t; returns None if any of the resources is
   already locked by another job *)
Definition update_res_envM (renv: REnv) (i: job_id) (t: time)
           (rs: list res_id) : RS (option REnv) :=
  fold_rightRSP (update_res_env1 i t) renv rs.  

(* basic action: tries to satisfy the lock requests of a job *)
Definition locks_assign (TP: TPSpec) (LP: LockProtocol)
           (tenv: TEnv) (env: JEnv) (renv: REnv) 
           (i: job_id) (ji: Job_info) (t: time) :
  RS (option (JEnv * REnv)) :=
   (* extracts the lock requests from the job info *)
  let rs := map fst (missing_locks ji) (* resource_reqs ji *)
  (* try to update the resource environment *)
  in let gg := update_res_envM renv i t rs
     in match gg with
     | Error _ _ => ErrorN     
     | OK _ None => OK _ None
     | OK _ (Some renv1) =>                  
       (* first updates the lock info in every job info *)
       let env1 := map_update_lock_info env renv1
       (* updates the job info of i (in particular, its priority) 
          depending on the locking protocol (e.g. PHP, boosting, etc.) *) 
       in let mji := lp_protocol_post LP env1 i  
       in match mji with
       | None => ErrorN         
       | Some ji1 =>                                
         (* further updates the job environment, with the 'boosting' *) 
         let env2 := updateE env1 i ji1
         in OK _ (Some (env2, renv1)) end end.

(* condition: provides the truth condition for x to preempt the
   optional executing job j (assuming x can run on the same core) *)
Definition preempt_condition (TP: TPSpec) (tenv: TEnv) (env: JEnv)
           (l: cluster_id)
           (j: option job_id) (rs: time) (x: job_id) : RS bool := 
    (* notice that if j is task-blocked, it has already been preempted,
       by TDMA_shift_act_task *)    
   match j with
    (* core is currently idle *)
   | None => OK _ true
    (* x0 currently running on core *)           
   | Some x0 => match (findE env x0) with
                 (* error: x0 is not in the environment *) 
                | None => ErrorN 
                 (* OK: x0 is in the environment *)  
                | Some yi => let w := DPrior_HEq TP tenv env l x x0
                             in match w with
                             | OK _ z =>      
                                 OK _ (andb (orb (defacto_preemptible yi)
                                                (eqb rs 0)) z)
                             | _ => ErrorN end        
   end end.

(* basic action: tries to assign a core to job i, recursing through
   the core list (which we assume to be ordered by lower priority
   first); returns an updated core environment if the scheduling is
   possible; return None in case the scheduling is not possible, or
   Error in case of error *)
Fixpoint core_assignR (TP: TPSpec)   
         (tenv: TEnv) (env: JEnv) (lenv: LEnv) (cenv: CEnv)
         (l: cluster_id)
         (i: job_id) (ti: Task_info) (ji: Job_info)
         (cs: list core_id) : RS (option CEnv) :=
  let tsk := ji_task_id ji in
  match cs with
   (* there are no more cores to try with: the job i cannot be
      scheduled *) 
  | nil => OK _ None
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
               | None => ErrorN 
                 (* OK: the core is in the environment *)          
               | Some (CFI v1 v2 v3 v4) =>
                 if (preempt_condition TP tenv env l (tj_job v3) v4 i) 
   (* either the core is idle, or it is occupied by a preemptible,
      lower-priority job; then job i can be scheduled on core x *)
                 then OK _ (Some (updateE cenv x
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
   scheduled; Error means error *)
Definition core_assign (TP: TPSpec) (LP: LockProtocol)  
           (tenv: TEnv) (env: JEnv) (lenv: LEnv)
           (cenv: CEnv) (renv: REnv) (l: cluster_id) 
           (i: job_id) : RS (option CEnv) :=
  let fenv := mkFEnv tenv env in
  match (findE fenv i) with
   (* error: i not in the environment *) 
  | None => ErrorN 
   (* OK: i in the environment *)           
  | Some fi =>
    (* sorting of the cores *)
    let cs := map fst (SortedXFEnv TP LP tenv env renv cenv lenv l)
    in core_assignR TP tenv env lenv cenv l i
                 (TInf fi) (JInf fi) cs end.

(**********************************************************************)
(* main scheduling algorithms *)

(* ALGO 1: *)
(* main: builds a schedule for the highest priority jobs in the list
   ls, solving locking and scheduling problems in parallel *)
Fixpoint buildSchedule_1 (TP: TPSpec) (LP: LockProtocol)  
         (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id)
         (ls: list job_id)
     (env: JEnv) (cenv: CEnv) (renv: REnv) :
  RS (JEnv * CEnv * REnv) :=
  (* assumption: ls is ordered by priority *)
  match ls with
    (* no more jobs to be scheduled *)
  | nil => OK _ (env, cenv, renv)
    (* next trying to schedule i *)         
  | i :: ws =>
    let fenv := mkFEnv tenv env in 
    match (findE fenv i) with
      (* error: job i is not in the environment *)
    | None => ErrorN 
      (* OK: job i is in the environment *)          
    | Some fi =>
      let ti := TInf fi in
      let ji := JInf fi in 
      (* the continuation of the scheduling, in case either i cannot
         be scheduled or it is already running (and can keep doing so
         without migrating), and there is no error *)
      let FF := buildSchedule_1 TP LP tenv lenv t l ws env cenv renv in
      (* STEP 1: try to satisfy the (i,ji) lock requests *)
      let qq := locks_assign TP LP tenv env renv i ji t in
      (* qq is None iff (i,ji) is blocked - save for errors *)
      match qq with
        (* there is an error *)
      | Error _ _ => ErrorN   
        (* (i,ji) is blocked, so it cannot be scheduled *)
      | OK _ None => FF
        (* the lock requests of (i,ji) have been satisfied; job and
           resource environments have been updated *)          
      | OK _ (Some (env2, renv2)) =>
        (* STEP 2: preempts all the strongly blocked *)
        Bind (preempt_strongly_blocked env2 cenv renv2)  
        (* conservative meta-policy: the job is already executing and
           it is not task-blocked - then it keeps executing *)
        (fun cenv1 => if (executing lenv cenv i) 
         then FF 
        (* STEP 3: the job i is not already executing on a core on which it
           can keep running: then we try to assign a core to i *)
         else let cc := core_assign TP LP tenv env2 lenv cenv1 renv2 l i in
            (* cc is None iff i cannot be scheduled on any available core,
               given the current scheduling of the higher-priority jobs
               (no backtracking!) - save for errors *)
             match cc with
               (* i cannot be scheduled *)
             | OK _ None => FF
               (* i has been scheduled; the core environment is updated *) 
             | OK _ (Some cenv2) => buildSchedule_1 TP LP tenv lenv t l ws
                                                      env2 cenv2 renv2
             | _ => ErrorN                   (* check: env2, not env *)   
             end)
      end end end.                


(* ALGO 2 *)
(* STEP 1: assign locks to the highest priority jobs *)
Fixpoint LockAssign (TP: TPSpec) (LP: LockProtocol)  
         (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id)
         (ls: list job_id)
     (env: JEnv) (cenv: CEnv) (renv: REnv) :
  RS (JEnv * REnv) :=
  (* assumption: ls is ordered by priority *)
  match ls with
    (* no more jobs *)
  | nil => OK _ (env, renv)
    (* next trying i *)         
  | i :: ws =>
    let fenv := mkFEnv tenv env in 
    match (findE fenv i) with
      (* error: job i is not in the environment *)
    | None => ErrorN 
      (* OK: job i is in the environment *)          
    | Some fi =>
      let ti := TInf fi in
      let ji := JInf fi in 
      (* the continuation *)
      let FF := LockAssign TP LP tenv lenv t l ws env cenv renv in
      (* try to satisfy the (i,ji) lock requests *)
      let qq := locks_assign TP LP tenv env renv i ji t in
      (* qq is None iff (i,ji) is blocked - save for errors *)
      match qq with
        (* there is an error *)
      | Error _ _ => ErrorN   
        (* (i,ji) is blocked *)
      | OK _ None => FF
        (* the lock requests of (i,ji) have been satisfied; job and
           resource environments have been updated *)          
      | OK _ (Some (env2, renv2)) => LockAssign TP LP tenv lenv t l ws
                                                env cenv renv2 end end end.

(* STEP 2: builds a schedule for the highest priority jobs in the list
ls *)
Fixpoint CoreAssign (TP: TPSpec) (LP: LockProtocol)  
         (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id)
         (ls: list job_id)
     (env: JEnv) (cenv: CEnv) (renv: REnv) :
  RS (JEnv * CEnv * REnv) :=
  (* assumption: ls is ordered by priority *)
  match ls with
    (* no more jobs to be scheduled *)
  | nil => OK _ (env, cenv, renv)
    (* next trying to schedule i *)         
  | i :: ws =>
    let fenv := mkFEnv tenv env in 
    match (findE fenv i) with 
      (* error: job i is not in the environment *)
    | None => ErrorN 
      (* OK: job i is in the environment *)          
    | Some fi =>
      let ti := TInf fi in 
      let ji := JInf fi in 
      (* the continuation of the scheduling, in case either i cannot
         be scheduled or it is already running (and can keep doing so
         without migrating), and there is no error *)
      let FF := CoreAssign TP LP tenv lenv t l ws env cenv renv in
      (* STEP 1: try to satisfy the (i,ji) lock requests *)
(*
      let qq := locks_assign TP LP tenv env renv i ji t in
      (* qq is None iff (i,ji) is blocked - save for errors *)
      match qq with
        (* there is an error *)
      | Error _ _ => ErrorN   
        (* (i,ji) is blocked, so it cannot be scheduled *)
      | OK _ None => FF
        (* the lock requests of (i,ji) have been satisfied; job and
           resource environments have been updated *)          
      | OK _ (Some (env2, renv2)) =>
        (* STEP 2: preempts all the strongly blocked *)
        Bind (preempt_strongly_blocked env2 cenv renv2)  
*)
        (* conservative meta-policy: the job is already executing and
           it is not task-blocked - then it keeps executing *)
(*        if (andb (is_executing lenv cenv i) (negb (blocked_task ti l)))  *)
        if (executing lenv cenv i) 
        then FF 
        (* STEP 3: the job i is not already executing on a core on which it
           can keep running: then we try to assign a core to i *)
        else let cc := core_assign TP LP tenv env lenv cenv renv l i in
            (* cc is None iff i cannot be scheduled on any available core,
               given the current scheduling of the higher-priority jobs
               (no backtracking!) - save for errors *)
             match cc with
               (* i cannot be scheduled *)
             | OK _ None => FF
               (* i has been scheduled; the core environment is updated *) 
             | OK _ (Some cenv2) => CoreAssign TP LP tenv lenv t l ws
                                                      env cenv2 renv
             | _ => ErrorN                                         
             end end end.                

(* main: sequentialize step 1 and step 2, with blocked preemption
   before 2 *)
Definition buildSchedule_2 (TP: TPSpec) (LP: LockProtocol)  
         (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id)
         (ls: list job_id)
     (env: JEnv) (cenv: CEnv) (renv: REnv) :
  RS (JEnv * CEnv * REnv) :=
  Bind (LockAssign TP LP tenv lenv t l ls env cenv renv)
       (fun jr => let env1 := fst jr
            in let renv1 := snd jr
               in Bind (preempt_strongly_blocked env1 cenv renv1)
                       (fun cenv1 =>
                          CoreAssign TP LP tenv lenv t l ls env1 cenv1 renv1)). 


(**********************************************************************)

(* version 1: build the generic schedule: order the jobs by priority,
   then build the schedule and update the environments (jobs, cores
   and resources) *)
Definition BuildScheduleC1 (TP: TPSpec) (LP: LockProtocol)
           (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id) 
           (env: JEnv)
           (cenv: CEnv) (renv: REnv) :
  RS (JEnv * CEnv * REnv) :=
  (* order jobs by priority *)
  let fenv := SortedFEnv TP LP tenv env renv lenv l 
  in let env := fst (destFEnv fenv)  
  in let ls := map fst env
  (* build the schedule *)
  in buildSchedule_1 TP LP tenv lenv t l ls env cenv renv.
  
Definition BuildSchedule1 (TP: TPSpec) (LP: LockProtocol)  
           (tenv: TEnv) (lenv: LEnv) (t: time) 
           (env: JEnv)
           (cenv: CEnv) (renv: REnv) :
  RS (JEnv * CEnv * REnv) :=
  let ls := SortedClusters (lp_cluster_pol LP) lenv
  in fold_leftRS (fun x y => BuildScheduleC1 TP LP tenv lenv t y
                                          (fst (fst x)) (snd (fst x)) (snd x))
               ls (env, cenv, renv).                         

(* apply generic scheduling to the scheduler state *)
Definition SM_gen_schedule1 (M: Model) (*TP: TPSpec) (LP: LockProtocol*) :
  SM0 M :=
  fun sst => let TP := model_task_pol M
             in let LP := model_lock_protocol M                          
     in match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               let pp := BuildSchedule1 TP LP x1 x5 (tmm_SchedTime x6)
                                       x2 x3 x4 in
               match pp with
               | OK _ (jenv1, cenv1, renv1) =>  
                 Ret0 M (SST M x1 jenv1 cenv1 renv1 x5 x6)
               | _ => ErrorN
               end end. 

(**********************************************************************)

(* version 2: build the generic schedule: order the jobs by priority,
   then build the schedule and update the environments (jobs, cores
   and resources) *)
Definition BuildScheduleC2 (TP: TPSpec) (LP: LockProtocol)
           (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id) 
           (env: JEnv)
           (cenv: CEnv) (renv: REnv) :
  RS (JEnv * CEnv * REnv) :=
  (* order jobs by priority *)
  let fenv := SortedFEnv TP LP tenv env renv lenv l 
  in let env := fst (destFEnv fenv)  
  in let ls := map fst env
  (* build the schedule *)
  in buildSchedule_2 TP LP tenv lenv t l ls env cenv renv.
  
Definition BuildSchedule2 (TP: TPSpec) (LP: LockProtocol)  
           (tenv: TEnv) (lenv: LEnv) (t: time) 
           (env: JEnv)
           (cenv: CEnv) (renv: REnv) :
  RS (JEnv * CEnv * REnv) :=
  let ls := SortedClusters (lp_cluster_pol LP) lenv
  in fold_leftRS (fun x y => BuildScheduleC2 TP LP tenv lenv t y
                                          (fst (fst x)) (snd (fst x)) (snd x))
               ls (env, cenv, renv).                         

(* apply generic scheduling to the scheduler state *)
Definition SM_gen_schedule2 (M: Model) (*TP: TPSpec) (LP: LockProtocol*) :
  SM0 M :=
  fun sst => let TP := model_task_pol M
             in let LP := model_lock_protocol M                          
     in match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               let pp := BuildSchedule2 TP LP x1 x5 (tmm_SchedTime x6)
                                       x2 x3 x4 in
               match pp with
               | OK _ (jenv1, cenv1, renv1) =>  
                 Ret0 M (SST M x1 jenv1 cenv1 renv1 x5 x6)
               | _ => ErrorN
               end end. 


(*
Definition API_gen_schedule (MM: Model) : SM0 MM :=
  let TP := model_task_pol MM
  in let LP := model_lock_protocol MM            
  in SM_gen_schedule TP LP.
*)  
               
(***********************************************************************)

(*******************************************************************)
(*
(* tries to satisfy the lock requests for the job (i, ji). If it
   succeds, return the updated resource environments; if it fails,
   returns None (this means that the job is blocked, in the strong
   sense, i.e. some other job is locking a resource it needs) *)
Definition locks_assign (TP: TPSpec) (tenv: TEnv) 
           (renv: REnv) 
           (i: job_id) (ji: Job_info) (t: time) :
  RS1 (option REnv) :=
   (* extracts the lock requests from the job info *)
  let rs := resource_reqs ji 
   (* try to update the resource environment *)
  in let gg := update_res_envM renv i t rs  
  in match gg with
  | (OK _ _ _ None) => OK1 None
  | (OK _ _ _ (Some renv2)) =>
     (* update the job environment *) 
        OK1 (Some renv2)
  | _ => Error1
  end.
*)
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

