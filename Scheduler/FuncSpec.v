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
            | _ => match (switched_prior (JInf (snd j1)),
                          switched_prior (JInf (snd j2))) with 
                   | (false, false) =>
                     Some (fun x => task_priority (TInf (snd x )) c)
                   | _ => None
                   end end) 
           (fun x => job_priority (JInf (snd x)))
           (fun x => arrival_time (job (JInf (snd x))))
           (fun x => fst x) j1 j2.

Definition base_DPriorRel (TP: TPSpec) (c: cluster_id) 
           (j1 j2: (job_id * FInfo)) : comparison :=
  AbsP4Rel (match TP with
            | NoTP => None  
            | _ => match (switched_prior (JInf (snd j1)),
                          switched_prior (JInf (snd j2))) with 
                   | (false, false) =>
                     Some (fun x => task_priority (TInf (snd x )) c)
                   | _ => None
                   end end) 
(*            | _ => Some (fun x => task_priority (TInf (snd x )) c) end) *)
           (fun x => base_job_priority (JInf (snd x)))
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

Definition base_DPrior_HEqB (TP: TPSpec) (c: cluster_id)     
           (j1 j2: (job_id * FInfo)) : bool :=
  match (base_DPriorRel TP c j1 j2) with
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

Definition base_DPrior_HEq (TP: TPSpec)
           (tenv: TEnv) (env: JEnv) (c: cluster_id)   
           (j1 j2: job_id) : RS bool :=
  Abs_Prior_HEq tenv env (base_DPrior_HEqB TP) c j1 j2.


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
Definition preempt_condition (TP: TPSpec)
           (tenv: TEnv) (env: JEnv)
           (ff: JEnv -> cluster_id -> job_id -> job_id -> RS bool)  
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
                | Some yi => let w := ff env l x x0
                             in match w with
                             | OK _ z =>      
                                 OK _ (andb (orb (defacto_preemptible yi)
                                                (eqb rs 0)) z)
                             | _ => ErrorN end        
   end end.

Definition base_preempt_condition (TP: TPSpec) (tenv: TEnv) (env: JEnv)
           (l: cluster_id)
           (j: option job_id) (rs: time) (x: job_id) : RS bool := 
   preempt_condition TP tenv env (base_DPrior_HEq TP tenv) l j rs x.

Definition full_preempt_condition (TP: TPSpec) (tenv: TEnv) (env: JEnv)
           (l: cluster_id)
           (j: option job_id) (rs: time) (x: job_id) : RS bool := 
   preempt_condition TP tenv env (DPrior_HEq TP tenv) l j rs x.


(* basic action: tries to assign a core to job i, recursing through
   the core list (which we assume to be ordered by lower priority
   first); returns an updated core environment if the scheduling is
   possible; return None in case the scheduling is not possible, or
   Error in case of error *)
Fixpoint core_assignR (TP: TPSpec)   
         (tenv: TEnv) (env: JEnv) (lenv: LEnv) (cenv: CEnv)
         (ff: JEnv -> cluster_id -> job_id -> job_id -> RS bool)  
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
    let RR := core_assignR TP tenv env lenv cenv ff l i ti ji xs in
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
                 if (preempt_condition TP tenv env ff l (tj_job v3) v4 i) 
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

(* does not perform core ordering; tries to assign a core to job i,
   top level; None means i cannot be scheduled *)
Definition core_assign (TP: TPSpec)   
           (tenv: TEnv) (env: JEnv) (lenv: LEnv)
           (cenv: CEnv) (renv: REnv) (l: cluster_id) 
           (i: job_id) : RS (option CEnv) :=
  let fenv := mkFEnv tenv env in
  match (findE fenv i) with
   (* error: i not in the environment *) 
  | None => ErrorN 
   (* OK: i in the environment *)           
  | Some fi => 
    core_assignR TP tenv env lenv cenv (base_DPrior_HEq TP tenv)
                 l i (TInf fi) (JInf fi) (map fst cenv) end.


(* performs core ordering; tries to assign a core to job i, top level;
   None means i cannot be scheduled; Error means error *)
Definition core_assign_CO (TP: TPSpec) (LP: LockProtocol)  
           (tenv: TEnv) (env: JEnv) (lenv: LEnv)
           (cenv: CEnv) (renv: REnv)
           (ff: JEnv -> cluster_id -> job_id -> job_id -> RS bool)  
           (l: cluster_id) 
           (i: job_id) : RS (option CEnv) :=
  let fenv := mkFEnv tenv env in
  match (findE fenv i) with
   (* error: i not in the environment *) 
  | None => ErrorN 
   (* OK: i in the environment *)           
  | Some fi =>
    (* sorting of the cores *)
    let cs := map fst (SortedXFEnv TP LP tenv env renv cenv lenv l)
    in core_assignR TP tenv env lenv cenv ff l i
                 (TInf fi) (JInf fi) cs end.

Definition base_core_assign_CO (TP: TPSpec) (LP: LockProtocol)  
           (tenv: TEnv) (env: JEnv) (lenv: LEnv)
           (cenv: CEnv) (renv: REnv)  
           (l: cluster_id) 
           (i: job_id) : RS (option CEnv) :=
  core_assign_CO TP LP tenv env lenv cenv renv
                 (base_DPrior_HEq TP tenv) l i.
                 
Definition full_core_assign_CO (TP: TPSpec) (LP: LockProtocol)  
           (tenv: TEnv) (env: JEnv) (lenv: LEnv)
           (cenv: CEnv) (renv: REnv)  
           (l: cluster_id) 
           (i: job_id) : RS (option CEnv) :=
  core_assign_CO TP LP tenv env lenv cenv renv
                 (DPrior_HEq TP tenv) l i.
                 

(**********************************************************************)
(* main scheduling algorithms *)

(* ALGO 1: *)
(* main: builds a schedule for the highest priority jobs in the list
   ls, solving locking and scheduling problems in parallel; basic *)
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
    let fenv := mkFEnv tenv env  
    in match (findE fenv i) with
      (* error: job i is not in the environment *)
    | None => ErrorN 
      (* OK: job i is in the environment *)          
    | Some fi =>
      let ti := TInf fi 
      in let ji := JInf fi  
      (* the continuation of the scheduling, in case either i cannot
         be scheduled or it is already running (and can keep doing so
         without migrating), and there is no error *)
      in let FF := buildSchedule_1 TP LP tenv lenv t l ws env cenv renv 
      (* STEP 1: try to satisfy the (i,ji) lock requests *)
      in let qq := locks_assign TP LP tenv env renv i ji t 
      (* qq is None iff (i,ji) is blocked - save for errors *)
      in match qq with
        (* there is an error *)
      | Error _ _ => ErrorN   
        (* (i,ji) is blocked, so it cannot be scheduled *)
      | OK _ None => FF
        (* the lock requests of (i,ji) have been satisfied; job and
           resource environments have been updated *)          
      | OK _ (Some (env2, renv2)) =>
        (* conservative meta-policy: the job is already executing and
           it is not task-blocked - then it keeps executing *)
        if (executing lenv cenv i) then FF 
        (* STEP 2: the job i is not already executing on a core on which it
           can keep running: then we try to assign a core to i *)
         else let cc := core_assign TP tenv env2 lenv cenv renv2 l i in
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
             end
      end end end.                


(* ALGO 2: *)
(* main: builds a schedule for the highest priority jobs in the list
   ls, solving locking and scheduling problems in parallel; performs
   blocked job preemption (to ensure idle cores go first on the next
   round) *)
Fixpoint buildSchedule_2A (TP: TPSpec) (LP: LockProtocol)  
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
    let fenv := mkFEnv tenv env 
    in match (findE fenv i) with
      (* error: job i is not in the environment *)
    | None => ErrorN 
      (* OK: job i is in the environment *)          
    | Some fi =>
      let ti := TInf fi 
      in let ji := JInf fi  
      (* the continuation of the scheduling, in case either i cannot
         be scheduled or it is already running (and can keep doing so
         without migrating), and there is no error *)
      in let FF := buildSchedule_2A TP LP tenv lenv t l ws env cenv renv 
      (* STEP 1: try to satisfy the (i,ji) lock requests *)
      in let qq := locks_assign TP LP tenv env renv i ji t 
      (* qq is None iff (i,ji) is blocked - save for errors *)
      in match qq with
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
        (fun cenv1 => if (executing lenv cenv i) then FF 
        (* STEP 3: the job i is not already executing on a core on which it
           can keep running: then we try to assign a core to i *)
             else let cc := base_core_assign_CO TP LP tenv env2
                                                lenv cenv1 renv2 l i 
            (* cc is None iff i cannot be scheduled on any available core,
               given the current scheduling of the higher-priority jobs
               (no backtracking!) - save for errors *)
             in match cc with
               (* i cannot be scheduled *)
             | OK _ None => FF
               (* i has been scheduled; the core environment is updated *) 
             | OK _ (Some cenv2) => buildSchedule_2A TP LP tenv lenv t l ws
                                                      env2 cenv2 renv2
             | _ => ErrorN                   (* check: env2, not env *)   
             end)
      end end end.                


Definition buildSchedule_one (TP: TPSpec) (LP: LockProtocol)  
         (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id) (i: job_id)
(*         (GG: JEnv -> CEnv -> REnv -> RS (JEnv * CEnv * REnv))  *)
         (penv: (JEnv * CEnv * REnv)) :
  RS (JEnv * CEnv * REnv) :=
    let env := fst (fst penv)
    in let cenv := snd (fst penv)
    in let renv := snd penv
    in let fenv := mkFEnv tenv env 
    in match (findE fenv i) with
      (* error: job i is not in the environment *)
    | None => ErrorN 
      (* OK: job i is in the environment *)          
    | Some fi =>
      let ti := TInf fi 
      in let ji := JInf fi  
      (* the continuation of the scheduling, in case either i cannot
         be scheduled or it is already running (and can keep doing so
         without migrating), and there is no error *)
(*      in let FF :=  GG env cenv renv *)
      (* STEP 1: try to satisfy the (i,ji) lock requests *)
      in let qq := locks_assign TP LP tenv env renv i ji t 
      (* qq is None iff (i,ji) is blocked - save for errors *)
      in match qq with
        (* there is an error *)
      | Error _ _ => ErrorN   
        (* (i,ji) is blocked, so it cannot be scheduled *)
      | OK _ None => Ret penv
        (* the lock requests of (i,ji) have been satisfied; job and
           resource environments have been updated *)          
      | OK _ (Some (env2, renv2)) =>
        (* STEP 2: preempts all the strongly blocked *)
        Bind (preempt_strongly_blocked env2 cenv renv2)  
        (* conservative meta-policy: the job is already executing and
           it is not task-blocked - then it keeps executing *)
        (fun cenv1 => if (executing lenv cenv i) then Ret penv 
        (* STEP 3: the job i is not already executing on a core on which it
           can keep running: then we try to assign a core to i *)
             else let cc := base_core_assign_CO TP LP tenv env2
                                                lenv cenv1 renv2 l i 
            (* cc is None iff i cannot be scheduled on any available core,
               given the current scheduling of the higher-priority jobs
               (no backtracking!) - save for errors *)
             in match cc with
               (* i cannot be scheduled *)
             | OK _ None => Ret penv
               (* i has been scheduled; the core environment is updated *) 
             | OK _ (Some cenv2) => Ret (env2, cenv2, renv2)
             | _ => ErrorN                   (* check: env2, not env *)   
             end)
      end end.                

Fixpoint buildSchedule_2 (TP: TPSpec) (LP: LockProtocol)  
         (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id)
         (ls: list job_id)
     (penv: (JEnv * CEnv * REnv)) :
  RS (JEnv * CEnv * REnv) :=
  let env := fst (fst penv)
  in let cenv := snd (fst penv)
  in let renv := snd penv
  (* assumption: ls is ordered by priority *)
  in match ls with
    (* no more jobs to be scheduled *)
  | nil => Ret (env, cenv, renv)
    (* next trying to schedule i *)         
  | i :: ws => Bind (buildSchedule_one TP LP tenv lenv t l i penv)
                    (buildSchedule_2 TP LP tenv lenv t l ws)
  end.                               


(* ALGO 3 and 4 *)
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
    let fenv := mkFEnv tenv env 
    in match (findE fenv i) with
      (* error: job i is not in the environment *)
    | None => ErrorN 
      (* OK: job i is in the environment *)          
    | Some fi =>
      let ti := TInf fi 
      in let ji := JInf fi  
      (* the continuation *)
      in let FF := LockAssign TP LP tenv lenv t l ws env cenv renv 
      (* try to satisfy the (i,ji) lock requests *)
      in let qq := locks_assign TP LP tenv env renv i ji t 
      (* qq is None iff (i,ji) is blocked - save for errors *)
      in match qq with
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
         (tenv: TEnv) (lenv: LEnv)
         (ff: JEnv -> cluster_id -> job_id -> job_id -> RS bool)  
         (t: time) (l: cluster_id)
         (ls: list job_id)
     (env: JEnv) (cenv: CEnv) (renv: REnv) :
  RS (JEnv * CEnv * REnv) :=
  (* assumption: ls is ordered by priority *)
  match ls with
    (* no more jobs to be scheduled *)
  | nil => OK _ (env, cenv, renv)
    (* next trying to schedule i *)         
  | i :: ws =>
    let fenv := mkFEnv tenv env 
    in match (findE fenv i) with 
      (* error: job i is not in the environment *)
    | None => ErrorN 
      (* OK: job i is in the environment *)          
    | Some fi =>
      let ti := TInf fi  
      in let ji := JInf fi  
      (* the continuation of the scheduling, in case either i cannot
         be scheduled or it is already running (and can keep doing so
         without migrating), and there is no error *)
      in let FF := CoreAssign TP LP tenv lenv ff t l ws env cenv renv 
        (* conservative meta-policy: the job is already executing and
           it is not task-blocked - then it keeps executing *)
(*        if (andb (is_executing lenv cenv i) (negb (blocked_task ti l)))  *)
        in if (executing lenv cenv i) then FF 
        (* STEP 3: the job i is not already executing on a core on which it
           can keep running: then we try to assign a core to i *)
        else let cc := core_assign_CO TP LP tenv env lenv cenv renv ff l i 
            (* cc is None iff i cannot be scheduled on any available core,
               given the current scheduling of the higher-priority jobs
               (no backtracking!) - save for errors *)
             in match cc with
               (* i cannot be scheduled *)
             | OK _ None => FF
               (* i has been scheduled; the core environment is updated *) 
             | OK _ (Some cenv2) => CoreAssign TP LP tenv lenv ff t l ws
                                                      env cenv2 renv
             | _ => ErrorN                                         
             end end end.                


(* main: sequentialize step 1 and step 2, with blocked preemption
   before 2 *)
Definition buildSchedule_3 (TP: TPSpec) (LP: LockProtocol)  
         (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id)
         (ls: list job_id)
     (env: JEnv) (cenv: CEnv) (renv: REnv) :
  RS (JEnv * CEnv * REnv) :=
  Bind (LockAssign TP LP tenv lenv t l ls env cenv renv)
       (fun jr => let env1 := fst jr
            in let renv1 := snd jr
               in Bind (preempt_strongly_blocked env1 cenv renv1)
                       (fun cenv1 =>
                          CoreAssign TP LP tenv lenv
                                     (base_DPrior_HEq TP tenv)
                                     t l ls env1 cenv1 renv1)). 


(* main: sequentialize step 1 and step 2, with blocked preemption
   before 2 and reordering of the jobs *)
Definition buildSchedule_4 (TP: TPSpec) (LP: LockProtocol)  
         (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id)
         (ls: list job_id)
     (env: JEnv) (cenv: CEnv) (renv: REnv) :
  RS (JEnv * CEnv * REnv) :=
  Bind (LockAssign TP LP tenv lenv t l ls env cenv renv)
       (fun jr => let env1 := fst jr
               in let renv1 := snd jr
               in let fenv2 := SortedFEnv TP LP tenv env1 renv1 lenv l 
               in let env2 := fst (destFEnv fenv2)  
               in let ls2 := map fst env2
               in Bind (preempt_strongly_blocked env2 cenv renv1)
                       (fun cenv1 =>
                          CoreAssign TP LP tenv lenv
                                     (DPrior_HEq TP tenv)
                                     t l ls2 env2 cenv1 renv1)). 


(* ALGO 5 *)
(* STEP 1: assign locks to the highest priority jobs *)
Fixpoint LockAssignMem (TP: TPSpec) (LP: LockProtocol)  
         (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id)
         (ls: list job_id)
     (env: JEnv) (cenv: CEnv) (renv: REnv) :
  RS (list (job_id * (JEnv * REnv))) :=
  (* assumption: ls is ordered by priority *)
  match ls with
    (* no more jobs *)
  | nil => OK _ nil
    (* next trying i *)         
  | i :: ws =>
    let fenv := mkFEnv tenv env 
    in match (findE fenv i) with
      (* error: job i is not in the environment *)
    | None => ErrorN 
      (* OK: job i is in the environment *)          
    | Some fi =>
      let ti := TInf fi 
      in let ji := JInf fi  
      (* the continuation *)
      in let FF := Bind 
                     (LockAssignMem TP LP tenv lenv t l ws env cenv renv)
                     (fun xs => OK _ ((i, (env, renv)) :: xs))
      (* try to satisfy the (i,ji) lock requests *)
      in let qq := locks_assign TP LP tenv env renv i ji t 
      (* qq is None iff (i,ji) is blocked - save for errors *)
      in match qq with
        (* there is an error *)
      | Error _ _ => ErrorN   
        (* (i,ji) is blocked *)
      | OK _ None => FF
        (* the lock requests of (i,ji) have been satisfied; job and
           resource environments have been updated *)          
      | OK _ (Some (env2, renv2)) => Bind 
                         (LockAssignMem TP LP tenv lenv t l ws
                                     env cenv renv2)
                         (fun xs => OK _ ((i, (env2, renv2)) :: xs))
         end end end.

(* STEP 2: builds a schedule for the highest priority jobs in the list
   ls *)
Fixpoint CoreAssignMem (TP: TPSpec) (LP: LockProtocol)  
         (tenv: TEnv) (lenv: LEnv)
         (ff: JEnv -> cluster_id -> job_id -> job_id -> RS bool)  
         (t: time) (l: cluster_id)
         (cenv: CEnv) (penv: JEnv * REnv)
         (ls: list (job_id * (JEnv * REnv))) :
  RS (JEnv * CEnv * REnv) :=
  (* assumption: ls is ordered by priority *)
  match ls with
    (* no more jobs to be scheduled *)
  | nil => let env := fst penv
           in let renv := snd penv               
           in OK _ (env, cenv, renv)
    (* next trying to schedule i *)         
  | jp :: ws =>
    let i := fst jp
    in let env := fst (snd jp)
    in let renv := snd (snd jp)                   
    in let fenv := mkFEnv tenv env 
    in match (findE fenv i) with 
      (* error: job i is not in the environment *)
    | None => ErrorN 
      (* OK: job i is in the environment *)          
    | Some fi =>
      let ti := TInf fi  
      in let ji := JInf fi  
      (* the continuation of the scheduling, in case either i cannot
         be scheduled or it is already running (and can keep doing so
         without migrating), and there is no error *)
      in let FF := CoreAssignMem TP LP tenv lenv ff t l cenv penv ws
        (* conservative meta-policy: the job is already executing and
           it is not task-blocked - then it keeps executing *)
(*        if (andb (is_executing lenv cenv i) (negb (blocked_task ti l)))  *)
        in if (executing lenv cenv i) then FF 
        (* STEP 3: the job i is not already executing on a core on which it
           can keep running: then we try to assign a core to i *)
        else (Bind (preempt_strongly_blocked env cenv renv)
          (fun cenv1 =>
             let cc := core_assign_CO TP LP tenv env lenv cenv1 renv ff l i 
            (* cc is None iff i cannot be scheduled on any available core,
               given the current scheduling of the higher-priority jobs
               (no backtracking!) - save for errors *)
             in match cc with
               (* i cannot be scheduled *)
             | OK _ None => FF
               (* i has been scheduled; the core environment is updated *) 
             | OK _ (Some cenv2) => CoreAssignMem TP LP tenv lenv ff t l 
                                                      cenv2 (env, renv) ws
             | _ => ErrorN                                         
             end)) end end.                

(* main: sequentialize step 1 and step 2, with blocked preemption
   before 2 *)
Definition buildSchedule_5 (TP: TPSpec) (LP: LockProtocol)  
         (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id)
         (ls: list job_id)
     (env: JEnv) (cenv: CEnv) (renv: REnv) :
  RS (JEnv * CEnv * REnv) :=
  Bind (LockAssignMem TP LP tenv lenv t l ls env cenv renv)
       (fun ls => Bind (preempt_strongly_blocked env cenv renv)
                       (fun cenv1 =>
                          CoreAssignMem TP LP tenv lenv
                                     (base_DPrior_HEq TP tenv)
                                     t l cenv1 (env, renv) ls)). 



(**********************************************************************)

(* build the generic schedule: order the jobs by priority, then build
   the schedule and update the environments (jobs, cores and
   resources) *)
Definition BuildScheduleC (TP: TPSpec) (LP: LockProtocol) (A: Algo)
           (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id) 
           (env: JEnv)
           (cenv: CEnv) (renv: REnv) :
  RS (JEnv * CEnv * REnv) :=
  (* order jobs by priority *)
  let fenv := SortedFEnv TP LP tenv env renv lenv l 
  in let env := fst (destFEnv fenv)  
  in let ls := map fst env
  (* build the schedule *)
     in match A with
     | V1 => buildSchedule_1 TP LP tenv lenv t l ls env cenv renv
     | V2 => buildSchedule_2 TP LP tenv lenv t l ls (env, cenv, renv)
     | V3 => buildSchedule_3 TP LP tenv lenv t l ls env cenv renv
     | V4 => buildSchedule_4 TP LP tenv lenv t l ls env cenv renv
     | V5 => buildSchedule_5 TP LP tenv lenv t l ls env cenv renv      
     end.

     
Definition BuildSchedule (TP: TPSpec) (LP: LockProtocol) (A: Algo) 
           (tenv: TEnv) (lenv: LEnv) (t: time) 
           (env: JEnv)
           (cenv: CEnv) (renv: REnv) :
  RS (JEnv * CEnv * REnv) :=
  let ls := SortedClusters (lp_cluster_pol LP) lenv
  in fold_leftRS (fun x y => BuildScheduleC TP LP A tenv lenv t y
                                          (fst (fst x)) (snd (fst x)) (snd x))
               ls (env, cenv, renv).                         

(* apply generic scheduling to the scheduler state *)
Definition SM_gen_schedule (M: Model) (*TP: TPSpec) (LP: LockProtocol*) :
  SM0 M :=
  fun sst => let TP := model_task_pol M
             in let LP := model_lock_protocol M
             in let A := model_algorithm M                                  
     in match sst with
             | SST _ x1 x2 x3 x4 x5 x6 =>
               let pp := BuildSchedule TP LP A x1 x5 (tmm_SchedTime x6)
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

