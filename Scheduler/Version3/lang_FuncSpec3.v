Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 

Require Import utils_BaseAux2.
Require Import utils_EnvAux2.
Require Import utils_Compare2.
Require Import input_ArrivalData2.
Require Import model_DataStruct2.
Require Import model_Policies2.
Require Import lib_DataLib2.
Require Import lib_SchedAuxLib2.
Require Import lang_SchedLib2.

Import ListNotations.


(* returns optional value *)
Fixpoint findER {K V: Type} {X: BDT V} (m: Env K V) (v: V) : option K :=
  match m with
     | nil => None
     | cons (k, v') ls => match (T_eqb v v') with
                            | true => Some k
                            | false => findER ls v
                            end               
    end.

(************************************************************************)
(** Priorities and priority relations ******************)

Definition GenPriorB (renv: list LockInfo) 
           (x: job_id) (fi: FInfo) : (nat * nat) :=
    current_TJ_priority renv x fi.

Definition GenPrior (P: IntegratedPriority) (renv: Res_envs) 
           (x: job_id) (fi: FInfo) : (nat * nat) :=
    current_int_priority P renv x fi.


(***** Priority comparison ***********************************************)

Definition compare2 (v1 v2: (nat * nat)) : comparison :=
 match (v1, v2) with
        | ((x1,y1),(x2,y2)) => let z := compare x1 x2
          in match z with
             | Eq => compare x2 y2
             | _ => z end end.          

Definition GenPriorRel (P: IntegratedPriority) (renv: Res_envs) 
           (j1 j2: (job_id * FInfo)) : comparison :=
  let P1 := GenPrior P renv (fst j1) (snd j1)
  in let P2 := GenPrior P renv (fst j2) (snd j2)                   
  in compare2 P1 P2.        
  
(* info-based favourite relation.
   weak ascending relation (<=) wrt qsort: R a b ---> ... a, b, ... ;
   in the case of R a a gives true, and therefore qsort does not swap
   the occurrences (the second a goes into the postfix) *)
Definition GenPriorBRelW (P: IntegratedPriority) (renv: Res_envs) 
           (j1 j2: (job_id * FInfo)) : bool :=
  match (GenPriorRel P renv j1 j2) with
  | Gt => false
  | _ => true               
  end.          

(* env-based version of the favourite relation *)
Definition GenPriorBRelW_P IM (P: IntegratedPriority) (tenv: Task_env)
           (jenv: Job_envs) (renv: Res_envs) 
           (j1 j2: job_id) : bool :=
  let fenv := Full_info_map IM tenv jenv 
  in match (fenv j1, fenv j2) with
     | (Some xi1, Some xi2) =>
       GenPriorBRelW P renv (j1, xi1) (j2, xi2)
     | _ => false end.                
  

(* strict ascending relation (<) with qsort; causes unnecessary
swapping on equal values *)
Definition GenPriorBRelS (P: IntegratedPriority) (renv: Res_envs)  
           (j1 j2: (job_id * FInfo)) : bool :=
  match (GenPriorRel P renv j1 j2) with
  | Lt => true
  | _ => false              
  end.          

Definition Full_info_mapCL IM (tenv: Task_env) (jenv: Job_envs)
           (l: clus_id) :
           job_id -> option FInfo :=
  Full_info_map IM tenv (filter_in_cluster l jenv).

Definition mk_FEnvCL IM (tenv: Task_env) (jenv: Job_envs)
           (l: clus_id) : FEnv :=
  filterEinL (in_cluster_jobs l jenv) (mk_FEnv IM tenv jenv).


(* F to be instantiated with A_cluster2cores *)
Definition mk_XFEnvCL IM (F: clus_id -> list core_id) 
                       (tenv: Task_env) (jenv: Job_envs)
                       (cenv: Core_env) (l: clus_id) : XFEnv :=
  filterEinL (F l) (mk_XFEnv IM tenv jenv cenv).


(* lifted priority relation with error handling *)
Definition Abs_Prior_HEq IM 
           (ff: IntegratedPriority -> Res_envs -> 
                (job_id * FInfo) -> (job_id * FInfo) -> bool)   
           (P: IntegratedPriority) (renv: Res_envs)
           (tenv: Task_env) (jenv: Job_envs)
           (l: clus_id) (j1 j2: job_id) : RS bool :=
  let fenv := Full_info_mapCL IM tenv jenv l in
  match (fenv j1, fenv j2) with
   (* OK *) 
  | (Some fi1, Some fi2) => Ret (ff P renv (j1, fi1) (j2, fi2))
   (* error, irrelevant *)
  | _ => Error _ None end.                              

Definition GenPrior_HEq IM := Abs_Prior_HEq IM GenPriorBRelW. 

(* strict descending weak relation (>=) with qsort *)
Definition GenPriorBRelW_rev (P: IntegratedPriority) (renv: Res_envs)  
           (j1 j2: (job_id * FInfo)) : bool :=
  match (GenPriorRel P renv j1 j2) with
  | Lt => false
  | _ => true              
  end.          

(* NOTE: here we need to order the cores lower priority
   first. priority relation over cores, defined by the priority
   relation between running jobs. idle cores have lowest priority. *)
Definition XFPriorB_HEq
        (P: IntegratedPriority) (renv: Res_envs)    
        (c1 c2: (core_id * (Core_info * option (job_id * FInfo)))) : bool :=
  let pj1 := snd (snd c1)
  in let pj2 := snd (snd c2)
     in match (pj1, pj2) with
        | (Some fj1, Some fj2) => GenPriorBRelW_rev P renv fj1 fj2
        | (None, Some _) => false
        | _ => true end.                      

(************************************************************************)

(* cluster priority relation *)
Definition ClusRel (P: ClusterPriority) (lenv: Clus_envs)
           (c1 c2: clus_id) : comparison :=
  match (c1, c2) with
  | (LId x1, LId x2) =>   
      compareF (P lenv) c1 c2 (compare x1 x2) end.

(* cluster priority boolean relation *)
Definition ClusBRel (P: ClusterPriority) (lenv: Clus_envs)
           (c1 c2: clus_id) : bool :=
  match (ClusRel P lenv c1 c2) with
  | Gt => false
  | _ => true
  end.         

(***********************************************************************)
(*** Sorted environments ************************************)

Definition SortedFEnv IM (P: IntegratedPriority) (renv: Res_envs)  
           (tenv: Task_env) (jenv: Job_envs) : FEnv :=
  qsort (GenPriorBRelW P renv) (mk_FEnv IM tenv jenv).

(* sorted restricted xf environment: we reverse the order, as we want
   to start from lower priorirty cores *)
Definition SortedFEnvCL IM (P: IntegratedPriority) (renv: Res_envs)  
           (tenv: Task_env) (jenv: Job_envs) (l: clus_id) : FEnv :=
  qsort (GenPriorBRelW P renv) (mk_FEnvCL IM tenv jenv l).
(*  qsort (DPrior_HEqB TP c) (mkFEnvC tenv env c). *)

(* sorted xf environment *)
Definition SortedXFEnv IM (F: clus_id -> list core_id)
            (P: IntegratedPriority) (renv: Res_envs)  
           (tenv: Task_env) (jenv: Job_envs) (cenv: Core_env)
           (l: clus_id) : XFEnv :=
  qsort (XFPriorB_HEq P renv) (mk_XFEnvCL IM F tenv jenv cenv l).
  
(* sorted cluster environment *)
Definition SortedClusters IM (P: ClusterPriority) (lenv: Clus_envs) :
  list clus_id :=
  qsort (ClusBRel P lenv) (present_clusters IM).


(***********************************************************************)
(******** Generalised scheduling: basic actions ***********************)

(* Sept 2021, NOTES:

   1) for each job, the ResDiff is computed based on the conditional
   lock requests made by that job. It needs to compute also the set of
   locks that is assigned to the job if the requests are
   granted. These locks are then added to the lock list. It is then
   desirable that the computation of a ResDiff neither depends on the
   lock list, since this is going to change after granting a request,
   nor on the processor state (core envs).

   2) the CoreSet is computed based on the target affinity (the
   affinity of the job after the requests are granted). It is
   therefore desirable that the target affinity does not depend on the
   lock list.

   3) The budget that may determine preemption needs to be the budget
   before the requests are granted. otherwise, granting a request
   might determine immediate preemption, which is not OK.  *)

Definition job_ResDiff (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (j: job_id) :
  (list ReqInfo * list LockInfo) :=
  let IM := model_imms M
  in let LL := model_lock_protocol M                    
  in let AP := section_affinity_policy LL tm jenv renv IM
    (* OK. needs to be computed, as the lock is being created.  
       it cannot depend on the existing locks, because it would make
       the creation depend on the granting process, which is
       undesirable  *)
  in let BP := section_budget_policy LL tm jenv renv IM
    (* OK. needs also to be computed, once and for all. Again, it
    should not depend on locks *) 
  in let LP := section_sched_policy LL renv IM
    (* analogous to BP *)                                      
  in let t := TM_time tm
(*  in let ls := RE_locks renv
  in let AF := current_affinity ls j  (* this is wrong, it comes from
  ls, which means the old locks (up to the processing of unconditional
  requests) *)
*)
  (* here it computes the new locks *)                       
  in compute_conditional_reqs_full AP BP LP t renv j.

Definition job_ResDiff_reqs (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (j: job_id) : list ReqInfo :=
  fst (job_ResDiff M tm jenv renv j).

Definition job_ResDiff_locks (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (j: job_id) : list LockInfo :=
  snd (job_ResDiff M tm jenv renv j).

Definition job_new_reqs (renv: Res_envs)
           (j: job_id) : list ReqInfo :=
  job_requests (RE_reqs renv) j.

Definition new_req2lock (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
  (ri: ReqInfo) : LockInfo :=
  let IM := model_imms M
  in let LL := model_lock_protocol M                    
  in let AP := section_affinity_policy LL tm jenv renv IM
    (* OK. needs to be computed, as the lock is being created.  
       it cannot depend on the existing locks, because it would make
       the creation depend on the granting process, which is
       undesirable  *)
  in let BP := section_budget_policy LL tm jenv renv IM
    (* OK. needs also to be computed, once and for all. Again, it
    should not depend on locks *) 
  in let LP := section_sched_policy LL renv IM
    (* analogous to BP *)                                      
  in let t := TM_time tm

  (* here it computes the new locks *)                       
  in req2lockInfo AP BP LP t ri.


Definition new_reqs2locks (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
  (rs: list ReqInfo) : list LockInfo :=
  let IM := model_imms M
  in let LL := model_lock_protocol M                    
  in let AP := section_affinity_policy LL tm jenv renv IM
    (* OK. needs to be computed, as the lock is being created.  
       it cannot depend on the existing locks, because it would make
       the creation depend on the granting process, which is
       undesirable  *)
  in let BP := section_budget_policy LL tm jenv renv IM
    (* OK. needs also to be computed, once and for all. Again, it
    should not depend on locks *) 
  in let LP := section_sched_policy LL renv IM
    (* analogous to BP *)                                      
  in let t := TM_time tm

  (* here it computes the new locks *)                       
  in compute_conditional_reqs2locks AP BP LP t rs.

Definition job_TargetCores (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs)
           (j: job_id) (ji: Job_info) : list core_id :=
  let IM := model_imms M 
  (* here it computes the new locks *)
  in let ls := job_ResDiff_locks M tm jenv renv j 

  (* the fall-back affinity, computed from ji and the old locks *)                               
  in let a1 := current_affinity (RE_locks renv) j ji 

  (* the target affinity, computed from a1 and the new locks *)  
  in let a2 := current_affinityP ls j a1 
                                
  in job_runnable_on_cores IM (fun _ => a2) tenv lenv jenv j.


Definition job_target_affinity (M: Model) (renv: Res_envs) 
           (tm: TimeMod) (jenv: Job_envs) 
           (j: job_id) (ji: Job_info) : aff_id :=
  (* here it computes the new locks *)
  let ls := job_ResDiff_locks M tm jenv renv j 

  (* the fall-back affinity, computed from ji and the old locks*)               
  in let a1 := current_affinity (RE_locks renv) j ji 

  (* the target affinity, computed from a1 and the new locks *)  
  in current_affinityP ls j a1.

(* in progress... *)
Definition abs_job_TargetCores (M: Model)
           (F: TimeMod -> Job_envs -> job_id -> Job_info -> aff_id)
           (tm: TimeMod) (jenv: Job_envs) 
           (tenv: Task_env) (lenv: Clus_envs)
           (j: job_id) : list core_id :=
  match (Job_info_map jenv j) with
  | None => nil   
  | Some ji =>
    let a := F tm jenv j ji  
    in job_runnable_on_cores M (fun _ => a) tenv lenv jenv j end.


(* here when the job is pinned, it is spin-blocked by a
   higher-priority job (or an already executing one) that has blocked
   it. it can be preempted by another higher-priority job, but it can
   also stay assigned to its pinned core, even if it is blocked. In
   contrast, cs is the set of the cores where the job can run
   unblocked. *)
Definition tagged_job_TargetCores (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (cenv: Core_env)
           (j: job_id) (ji: Job_info) : (list core_id * PSort) :=

  let cs := intersect
      (preemptible_cores M tm renv jenv tenv cenv)
      (job_TargetCores M tm jenv renv tenv lenv j ji)

  in let IM := model_imms M 
  in let pc := job_pinned_to_core IM tm renv tenv jenv cenv j
  in let ps := compute_PSort IM tm renv tenv jenv j                                 
  in match pc with
     | Some x => ([x], ps)
     | _ => (cs, ps) end.              

Definition tagged_job_TargetCores_P (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (cenv: Core_env)
           (j: job_id) : list core_id :=
  match Job_info_map jenv j with
  | Some ji => fst (tagged_job_TargetCores M tm jenv renv tenv lenv cenv j ji)
  | _ => nil end.                                    


(**************************************************************************)
(***** Abstract runqueues *********************************************)


Definition job_SchedInfo (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (j: job_id) (fi: FInfo) :
  (list ReqInfo * list core_id) :=
  (job_ResDiff_reqs M tm jenv renv j,
   job_TargetCores M tm jenv renv tenv lenv j (JInf fi)).

Definition SchedInfo_env (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) :
  JEnv (list ReqInfo * list core_id) :=
  let fenv := SortedFEnv (model_imms M) (integrated_priority M)
                             renv tenv jenv                    
  in mapEf2 (job_SchedInfo M tm jenv renv tenv lenv) fenv.

Definition SchedInfo_map (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (j: job_id) :
  option (list ReqInfo * list core_id) :=
  findE (SchedInfo_env M tm jenv renv tenv lenv) j.

(* for a cluster *)
Definition SchedInfoCL_env (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (l: clus_id) :
  JEnv (list ReqInfo * list core_id) :=
  let fenv := SortedFEnvCL (model_imms M) (integrated_priority M)
                             renv tenv jenv l                    
  in mapEf2 (job_SchedInfo M tm jenv renv tenv lenv) fenv.

Definition SchedInfoCL_map (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (l: clus_id) (j: job_id) :
  option (list ReqInfo * list core_id) :=
  findE (SchedInfoCL_env M tm jenv renv tenv lenv l) j.

(* whole lot, cluster-wise *)
Definition SchedInfoCLG_env (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) :
  JEnv (list ReqInfo * list core_id) :=
  let ls := SortedClusters (model_imms M) (cluster_priority M) lenv
  in concat (map (SchedInfoCL_env M tm jenv renv tenv lenv) ls).

Definition SchedInfoCLG_map (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (j: job_id) :
  option (list ReqInfo * list core_id) :=
  findE (SchedInfoCLG_env M tm jenv renv tenv lenv) j.


(************************************************************************)
(*** Auxiliary functions *********************************************)

Definition properly_remove_core :
  core_id -> list core_id -> option (list core_id) :=
  proper_deletion.

Fixpoint OK_locks_R (ls: list (option res_id * list job_id)) : bool :=
     match ls with
     | nil => true
     | x :: xs => let bb := OK_locks_R xs 
       in match (fst x) with
          | None => bb
          | Some r => match (findE ls (fst x)) with
                      | Some ((y1 :: (y2 :: _))) => false
                      | _ => bb end end end.                         
  
Definition OK_locks (ls: list LockInfo) : bool :=
 let vs := EEnvK2L (map fst ls) in OK_locks_R vs.


(****)

Fixpoint all_eq (j: job_id) (js: list job_id) : option job_id :=
  match js with
  | nil => None
  | y :: ys => if T_eqb j y then all_eq j ys else Some y end.           

(* returns the blocking job, if there is *)
Fixpoint OK_locks_R1 (ls: list (option res_id * list job_id))
  (j: job_id) : option job_id :=
     match ls with
     | nil => None
     | x :: xs => let bb := OK_locks_R1 xs j  
       in match (fst x) with
          | None => bb
          | Some r => match (findE ls (Some r)) with
                      | Some js =>
                        if InList js j then all_eq j js else bb 
                      | _ => bb end end end.                         
 
Definition OK_locks1 (ls: list LockInfo) (j: job_id) : option job_id :=
 let vs := EEnvK2L (map fst ls) in OK_locks_R1 vs j.

(* ls1 are the new locks (for j), ls2 are the very old ones, ls3 are
   the not-so-old ones (assigned during the current cycle); in case
   there is no conflict, returns the new ones, otherwise returns the
   blocking job *) 
Definition compatible_locks_union1 (ls1 ls2 ls3: list LockInfo)
           (j: job_id) : (list LockInfo + job_id) :=
  let ls := ls1 ++ (ls2 ++ ls3)
  in match (OK_locks1 ls j) with
     | None => inl ls1
     | Some j1 => inr j1 end.

(* pj: blocking job; pcs: free cores after new
   allocation (compatible deletion).  returns allocation y with new
   reqs rs and locks ls, when the compatible deletion is defined and
   either there is no blocking job, or the given job is spinning *)
(*
Definition cond_opt_sched_output3 {J R L C} 
           (pj: option J) (pcs: option (list C))
           (rs: R) (ls: L) (y: C * J) :
  option ((C * J) * (R * L * list C)) :=
  match (pj, pcs) with
    (* not blocked (pj is the optional blocking job) *)
  | (None, Some cs1) => Some (y, (rs, ls, cs1))
    (* spin-locking, actually blocked *)                            
  | (Some j, Some cs1) => Some (y, (rs, ls, cs1))          
  | _ => None
  end.              
*)

(* pj: blocking job; pcs: free cores after new
   allocation (compatible deletion).  returns allocation y with new
   reqs rs and locks ls, when the compatible deletion is defined and
   either there is no blocking job, or the given job is spinning *)
Definition cond_opt_output {J C Rs Ls} 
            (y: C * J) (rs: Rs) (ls: Ls) (pcs: option (list C)) :
  option ((C * J) * (Rs * Ls * list C)) :=
  match pcs with
    (* not blocked, or spin-locking (NP) *)
  | Some cs1 => Some (y, (rs, ls, cs1))                             
  | _ => None
  end.              


(**********************************************************************)
(*** Main algorithm **************)

(* b: bool = true iff the job is NP *)(*
Variant SJust (J C: Type) : Type := SchedJob (c: C) 
                           | BadCore (c: C) 
                           | TakenCore (c: C)
                           | Blocking (j: J).               
*)

(* b: bool = true iff the job is NP *)
Variant LJust (C: Type) : Type := BCore (c: C) 
                           | TCore (c: C).               

(* b: bool = true iff the job is NP *)
Variant NJust (J C: Type) : Type := LocNS (l: LJust C) 
                           | GlobNS (j: J).

(* b: bool = true iff the job is NP *)
Variant SJust (J C: Type) : Type := SchedJob (c: C) 
                           | NSchedJob (l: NJust J C).               

Definition BadCore {J C: Type} (c: C) :=
  NSchedJob J C (LocNS _ _ (BCore C c)). 

Definition TakenCore {J C: Type} (c: C) :=
  NSchedJob J C (LocNS _ _ (TCore C c)). 

Definition Blocking {J C: Type} (j: J) :=
  NSchedJob J C (GlobNS _ _ j). 

Definition SRes (J C K: Type) : Type := (J * SJust J C * K).


Definition neg_SRes {J C S} (s: SRes J C S) : bool :=
  match snd (fst s) with
  | SchedJob _ => false
  | _ => true end.

Definition core_SRes {J C S} (s: SRes J C S) : option C :=
  match snd (fst s) with
  | SchedJob c => Some c
  | _ => None end.

Definition job_SRes {J C S} (s: SRes J C S) : J := fst (fst s).

Definition all_neg_SRes {J C S} (ls: list (SRes J C S)) : bool :=
  fold_right (fun x xs => if (T_eqb (neg_SRes x) true) then false
                          else (T_eqb xs true)) true ls.


Definition neg_SJust {J C} (s: SJust J C) : bool :=
  match s with
  | SchedJob _ => false
  | _ => true end.

Definition all_neg_SJust {J C} (ls: list (SJust J C)) : bool :=
  fold_right (fun x xs => if (T_eqb (neg_SJust x) true) then false
                          else (T_eqb xs true)) true ls.


(* here cs0 rs0 ls0 are for the PREVIOUS assignment. the result is an
   optional assignment of a core to a job *)
Definition schedule_job_aux_opt {J R L C} {X1: BDT J} {X2: BDT C} 
         (R2L: (* new_req2lock *)
              R -> L)
         (LLf: (* compatible_locks_union1 *) 
               list L -> list L -> list L -> J -> (list L + J)) 
         (RRf: (* delete_reqs_eq *) 
               list R -> list R -> list R) 
         (CCf: (* properly_remove_core *)
            C -> list C -> option (list C))
         (* NP core allocations *)
         (nps: list (J * C))
         (* old locks *)
         (ls000: list L)
         (* job to be scheduled *)
         (w: (J * (list R * list C)))
         (* state info *)
         (sts: list R * list L * list C) 
         (* core to allocate *)
         (c: C) :        
         (* P core allocations so far *)
(*   option ((C * J) * (list R * list L * list C)) := *)
   RS (SRes J C (list R * list L * list C)) :=
  (* state info: unsatisfied requests so far (global) *)
  let rs0 := fst (fst sts)
  (* state info: locks (already) assigned (in current activation) *)
  in let ls0 := snd (fst sts) 
  (* state info: unassigned cores so far (global) *)
  in let cs0 := snd sts 
  (* job info: rs are the reqs of job w, cs the good cores for w *)
  in match w with
     | (j, (rs, cs)) =>
       (* new locks requested by j *)   
       let lsj := map R2L rs
       (* computes the locks that can be assigned to j and updates
              the locks assigned on the current activation,    
              (together with the remaining requests). 
              Also returns an optional blocking job.
              If there is a blocking job, no new locks are assigned to j. 
              (no dependency on nps considered) *)  
       in let FF :=
           match (LLf lsj ls000 ls0 j) with
              (* reqs satisfied *)    
           | inl ls1 => (RRf rs0 rs, ls0 ++ ls1, None)
              (* j blocked by j1 *)            
           | inr j1 => (rs0, ls0, Some j1)  
           end 
       in match FF with
          | (new_rs, new_ls, pbj) =>
            match findE nps j with
             (* j is NP *) 
            | Some c1 => if T_eqb c c1
                         (* c good for j: does not matter whether j is blocked,
                            as j is NP *) 
                         then match (CCf c cs0) with 
                              | Some cs1 =>
                                OK _ (j, SchedJob _ _ c, (new_rs, new_ls, cs1))
                              (* error, as c can't have been assigned *)       
                              | None => Error _ None end               
                         (* c not good for j *)                            
                         else OK _ (j, BadCore c, sts)
             (* j is not NP *)                    
             | None =>                            
                match InList cs c with
                (* c not good for j *)  
                | false => OK _ (j, BadCore c, sts)     
                (* c good for j *)
                | true => match pbj with
                        (* not blocked *)  
                        | None => match (CCf c cs0) with
                           | Some cs1 =>
                              (* c is free *)        
                              OK _ (j, SchedJob _ _ c, (new_rs, new_ls, cs1))
                             (* c is not free *)
                           | None => OK _ (j, TakenCore c, sts) end     
                          (* the jobs is blocked *)                  
                        | Some j1 => OK _ (j, Blocking j1, sts)     
       end end end end end.      


(*******************************************************************)

Definition unoptL_RS {V: Type} (ls: list (RS V)) : list V :=
  @fold_right (list V) (RS V)
  (fun x k => match x with | OK y => y :: k | _ => k end) nil ls. 

Definition unoptRS {V: Type} (ls: list (RS V)) : RS (list V) :=
  @fold_right (RS (list V)) (RS V)
              (fun x k => match (x, k) with | (OK y, OK h) => OK _ (y :: h)
                                  | _ => Error _ None end) (OK _ nil) ls. 

Definition RS_map {A B} (F: A -> B) (ls: list (RS A)) : RS (list B) := 
  fold_right (Bind2 _ (fun x ys => F x :: ys)) (RS_Ret nil) ls.

(*
Fixpoint RS_mapR {A B} (F: A -> B) (ls: list (RS A)) : RS (list B) :=
  match ls with
  | nil => OK _ nil
  | (OK x) :: ys => match RS_map_foldR F ys with
                    | OK xs => OK _ (F x :: xs)
                    | _ => Error _ None
                    end             
  | _ => Error _ None
  end.             
*)

Definition RS_concat {A} (ls: list (RS (list A))) : RS (list A) :=
  fold_right (Bind2 _ (fun z zs => app z zs)) (OK _ nil) ls.

(*
Fixpoint RS_concatR {A} (ls: list (RS (list A))) : RS (list A) :=
  match ls with
  | nil => RS_Ret nil
  | x :: xs => RS_Bind x
        (fun y => RS_Bind (RS_concatR xs) (fun ys => RS_Ret (app y ys))) 
  end.
*)  

Definition RS_lift_map {A B} (F: A -> RS B) (ls: list A) : RS (list B) := 
  fold_right (fun x ys => Bind2 _ (fun z zs => z :: zs) (F x) ys)
             (OK _ nil) ls.


Definition fold_leftRS {A B} (F: A -> B -> RS A) (bs: list B) (a: A) :
  RS A :=
  let F1 := fun (y : RS A) (x : B) =>
  match y with
  | @OK _ z => F z x
  | @Error _ _ => Error A None
            end 
  in fold_left F1 bs (OK _ a).

(*
Fixpoint RS_mapAR {A B} (F: A -> RS B) (ls: list A) : RS (list B) :=
  match ls with
  | nil => OK _ nil
  | x :: xs => match (F x, RS_mapAR F xs) with
               | (OK y, OK ys) => OK _ (y :: ys)
               | _ => Error _ None
               end
  end.                 
*)

(*
Definition UnpackW_base1 {J C S: Type}
           (ls: list (J * SJust J C)) (jis: J * SJust J C * S) :
  (list (J * SJust J C) * S) := (fst jis :: ls, snd jis).
*)

(*
Definition UnpackW {J C H S : Type}
           (F: (J * H) -> S -> C -> RS (SRes J C S))
           (ls: list (SJust J C)) (ji: J * H) (s: S) (c: C) :
  RS (list (SJust J C) * S) :=
  RS_Bind (F ji s c) (fun x => RS_Ret (UnpackW_base ls x)). 
*)

(* ls are the assignments so far; extends the assignments and returns
the new state if the job can be scheduled on the core, otherwise drops
all history (dead end) *)
Definition UnpackS_base {J C S: Type}
           (ls: list (C * J)) (jis: J * SJust J C * S) :
  (option (list (C * J) * S)) :=
  match jis with
  | (j1, SchedJob c1, s1) => Some ((c1, j1) :: ls, s1)
  | (j1, _, _) => None end.                        

Definition UnpackZ {J I C S: Type}
           (F: (J * I) -> S -> C -> RS (SRes J C S))
           (ji: J * I) (s: S) (c: C) :
  RS ((J * SJust J C) * S) :=
  RS_Bind (F ji s c) (fun x => RS_Ret x). 


(* flattens the schedulings to options (Some if the job is sheduled,
None of it isn't) *)
Definition UnpackW_base {J C S: Type}
           (ls: list (C * J)) (s: S) (jis: J * SJust J C) :
  (option (list (C * J) * S)) :=
  match (jis, s) with
  | (j1, SchedJob c1, s1) => Some ((c1, j1) :: ls, s1)
  | (j1, _, _) => None end.                        

(* connector to brige over different types *)
Definition UnpackW {J I C S: Type}
           (F: (J * I) -> S -> C -> RS (SRes J C S))
           (ji: J * I) (ls: list (C * J)) (s: S) (c: C) :
  RS ((J * SJust J C) * (list (C * J) * S)) :=
  RS_Bind (F ji s c) (fun x => RS_Ret (fst x, (ls, snd x))). 

(* deals with only one partial schedule (ls, s). Returns all the
possible schedulings of ji on top of it. *)
Definition schedule_jtocsW {J I C S: Type}
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) :
  RS (list ((J * SJust J C) * (list (C * J) * S))) :=
  let FF := UnpackW F ji ls s
  in RS_lift_map FF cs.

(* maps schedule_jtocsW to all the partial schedules zs *)
Definition schedule_jallW {J I C S: Type}
  (F: (J * I) -> S -> C -> RS (SRes J C S))         
  (cs: list C) (zs: list (list (C * J) * S)) (ji: J * I) :
    RS (list ((J * SJust J C) * (list (C * J) * S))) :=
  RS_concat (map (fun xx => schedule_jtocsW F cs ji (fst xx) (snd xx)) zs).

(* flattens the result of UnpackW_base by unopting the option list *)
Definition UnpackW1_list {J C S: Type}
          (jiss: list ((J * SJust J C) * (list (C * J) * S))) :
   list (list (C * J) * S) :=
  unoptL (map (fun x => UnpackW_base (fst (snd x)) (snd (snd x)) (fst x)) jiss).

Definition UnpackW_list {J C S: Type}
          (jiss: list (SRes J C S * (list (C * J)))) :
   list (list (C * J) * S) :=
  unoptL (map (fun x => UnpackW_base (snd x) (snd (fst x)) (fst (fst x))) jiss).

(* deals with all the possible schedulings of a job ji (relative to all
the partial schedules zs); uses the all_neg_SJust condition to cut off
the narrowing in case ji can't be scheduled. Notice that this
condition could have been replaced by case on on UnpackW1_list gg,
which is empty iff the all_neg condition is satisfied. *)  
Definition schedule_jobW {J I C S: Type}
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C) (zs: list (list (C * J) * S)) (ji: J * I) :
  RS (list (list (C * J) * S)) :=
  let FF := schedule_jallW F cs zs ji
  in RS_Bind FF (fun gg => RS_Ret match
                               all_neg_SJust (map snd (map fst gg)) with
                | true  => zs
                | false => UnpackW1_list gg end).           

(* deals with all the jobs in the ordered list ws to be scheduled,
relative to the partial schedules zs. If applied to all the jobs,
starting from the empty partial schedule, returns all the possible
full schedules *)
Definition schedule_jfoldW {J I C S: Type}
  (FF: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C) (ws: list (J * I)) (zs: list (list (C * J) * S)) :
    RS (list (list (C * J) * S)) := 
  fold_leftRS (schedule_jobW FF cs) ws zs.

Definition schedule_all_jobsW {J I C S: Type}
  (FF: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C) (ws: list (J * I)) (s: S) : RS (list (list (C * J) * S)) :=
  schedule_jfoldW FF cs ws [(nil, s)].

Definition mk_schedule_jobsW {J R L C} {X1: BDT J} {X2: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L -> J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (nps: list (J * C))
         (rs000: list R) 
         (ls000: list L) 
         (cs000: list C)
         (ws: list (J * (list R * list C))) :
  RS (list (list (C * J) * (list R * list L * list C))) := 
  schedule_all_jobsW (* J (list R * list C) C (list R * list L * list C) *)
                (schedule_job_aux_opt R2L LLf RRf CCf nps ls000)
                cs000 ws (rs000, ls000, cs000).


(*
Definition UnpackW1 {J C S: Type}
           (F: (J * SJust J C) -> S -> C -> RS (SRes J C S))
           (ls: list (J * SJust J C)) (ji: J * SJust J C) (s: S) (c: C) :
  RS (list (J * SJust J C) * S) :=
  RS_Bind (F ji s c) (fun x => RS_Ret (UnpackW_base ls x)). 
 *)


(*
Definition UnpackW {J I C S: Type}
           (F: (J * I) -> S -> C -> RS (SRes J C S))
           (ls: list (J * SJust J C)) (ji: J * I) (s: S) (c: C) :
  RS (list (J * SJust J C) * S) :=
  RS_Bind (F ji s c) (fun x => RS_Ret (UnpackW_base ls x)). 
*)

(* ls are the assignments so far; extends the assignments and returns
the new state if the job ji can be scheduled on the core c, otherwise drops
all history (dead end), lifting UnpackS_base *)
Definition UnpackS {J I C S: Type}
           (F: (J * I) -> S -> C -> RS (SRes J C S))
           (ls: list (C * J)) (ji: J * I) (s: S) (c: C) :
  RS (option (list (C * J) * S)) :=
  RS_Bind (F ji s c) (fun x => RS_Ret (UnpackS_base ls x)). 

(* maps UnpackS for job ji over all the cores cs *)
Definition schedule_jtocs_internS {J I C S: Type}
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) :
  RS (list (option (list (C * J) * S))) := RS_lift_map (UnpackS F ls ji s) cs.  

(*
Definition schedule_jtocs_internW {J C S: Type}
  (F: (J * SJust J C) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (ji: J * SJust J C) (ls: list (J * SJust J C)) (s: S) :
  RS (list (list (J * SJust J C) * S)) :=
  RS_lift_map (UnpackW F ls ji s) cs.  
*)

Definition UnpackZ_list {J C S: Type}
           (ls: list (C * J)) (jiss: list (SRes J C S)) :
   list (list (C * J) * S) :=
  unoptL (map (UnpackS_base ls) jiss).

Definition schedule_jtocs_internZ {J I C S: Type}
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (ji: J * I) (s: S) :
  RS (list (SRes J C S)) :=
  RS_lift_map (UnpackZ F ji s) cs.  


(* Finds all the possible core assignments to a job, compatibly with a
history ls and a state s, and updates it to a list of partial
schedules (history*state). If the job ji can be scheduled on some
core, it returns the partial schedules generated by the updates. If ji
cannot be scheduled on any core, it returns the originary partial
schedule. Notice that in case ji can be scheduled on some core, the
originary schedule is not included in the updated ones. This
corresponds to the idea: if the job can be scheduled, it has to be
scheduled. *)
Definition schedule_jtocsS {J I C S: Type}
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) :
  RS (list (list (C * J) * S)) :=
  let FF := schedule_jtocs_internS F cs ji ls s
  in RS_Bind FF (fun gg => RS_Ret match unoptL gg with
                | nil  => [(ls, s)]
                | ys => ys end).           


           
Definition schedule_jtocsZ {J I C S: Type}
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) :
  RS (list (list (C * J) * S)) :=
  let FF := schedule_jtocs_internZ F cs ji s
  in RS_Bind FF (fun gg => RS_Ret match all_neg_SRes gg with
                | true  => [(ls, s)]
                | false => UnpackZ_list ls gg end).           

Definition schedule_jallA {J I C S: Type}
  (FF: (J * I) -> list (C * J) -> S ->
                RS (list (list (C * J) * S)))         
  (cs: list C) (zs: list (list (C * J) * S)) (ji: J * I) :
  RS (list (list (C * J) * S)) :=  
  RS_concat (map (fun xx => FF ji (fst xx) (snd xx)) zs).

Definition schedule_jallAS {J I C S: Type}
  (F: (J * I) -> S -> C -> RS (SRes J C S))         
  (cs: list C) (zs: list (list (C * J) * S)) (ji: J * I) :
    RS (list (list (C * J) * S)) :=
  RS_concat (map (fun xx => schedule_jtocsS F cs ji (fst xx) (snd xx)) zs).


Definition schedule_jfoldA {J I C S: Type}
  (FF: (J * I) -> list (C * J) -> S ->
                RS (list (list (C * J) * S)))         
  (cs: list C) (ws: list (J * I)) (zs: list (list (C * J) * S)) :
    RS (list (list (C * J) * S)) := 
  fold_leftRS (schedule_jallA FF cs) ws zs.


Definition schedule_jfoldAS {J I C S: Type}
  (F: (J * I) -> S -> C -> RS (SRes J C S))         
  (cs: list C) (ws: list (J * I)) (zs: list (list (C * J) * S)) :
    RS (list (list (C * J) * S)) := 
  fold_leftRS (schedule_jallAS F cs) ws zs.


Definition schedule_all_jobsA (J I C S: Type)
  (FF: (J * I) -> list (C * J) -> S ->
                RS (list (list (C * J) * S)))         
  (cs: list C) (ws: list (J * I)) (s: S) : RS (list (list (C * J) * S)) :=
  schedule_jfoldA FF cs ws [(nil, s)].


Definition schedule_all_jobsAS (J I C S: Type)
  (F: (J * I) -> S -> C -> RS (SRes J C S))         
  (cs: list C) (ws: list (J * I)) (s: S) : RS (list (list (C * J) * S)) :=
  schedule_jfoldAS F cs ws [(nil, s)].


Definition mk_schedule_jobsS {J R L C} {X1: BDT J} {X2: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L -> J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (nps: list (J * C))
         (rs000: list R) 
         (ls000: list L) 
         (cs000: list C)
         (ws: list (J * (list R * list C))) :
  RS (list (list (C * J) * (list R * list L * list C))) := 
  schedule_all_jobsA J (list R * list C) C (list R * list L * list C)
               (schedule_jtocsS 
                  (schedule_job_aux_opt R2L LLf RRf CCf nps ls000)
                cs000)              
                cs000 ws (rs000, ls000, cs000).

Definition mk_schedule_jobsS1 {J R L C} {X1: BDT J} {X2: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L -> J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (nps: list (J * C))
         (rs000: list R) 
         (ls000: list L) 
         (cs000: list C)
         (ws: list (J * (list R * list C))) :
  RS (list (list (C * J) * (list R * list L * list C))) := 
  schedule_all_jobsAS J (list R * list C) C (list R * list L * list C)
                (schedule_job_aux_opt R2L LLf RRf CCf nps ls000)
                cs000 ws (rs000, ls000, cs000).


Definition mk_schedule_jobsZ {J R L C} {X1: BDT J} {X2: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L -> J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (nps: list (J * C))
         (rs000: list R) 
         (ls000: list L) 
         (cs000: list C)
         (ws: list (J * (list R * list C))) :
  RS (list (list (C * J) * (list R * list L * list C))) := 
  schedule_all_jobsA J (list R * list C) C (list R * list L * list C)
               (schedule_jtocsZ 
                  (schedule_job_aux_opt R2L LLf RRf CCf nps ls000)
                cs000)              
                cs000 ws (rs000, ls000, cs000).

(*******************************************************************)

(* B instantiates to PSort. zs is the processor state (all the partial
   traces so far). w is a job from the runqueue. This function tries
   to assing w, given partial trace st, to each of the cores in cs
   (using 'map'). *)
Definition schedule_job_to_cores {J R L C} {X1: BDT J} {X2: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L -> J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (nps: list (J * C))
         (ls000: list L) 
         (cs000: list C)
         (* state st: current partial trace *)
         (st: (list (C * J) * (list R * list L * list C)))
         (w: (J * (list R * list C))) :
  RS (list (list (C * J) * (list R * list L * list C))) :=
  schedule_jtocsS (schedule_job_aux_opt R2L LLf RRf CCf nps ls000)
               cs000 w (fst st) (snd st).


Definition mk_schedule_jobsSC {J R L C} {X1: BDT J} {X2: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L -> J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (nps: list (J * C))
         (rs000: list R) 
         (ls000: list L) 
         (cs000: list C)
         (ws: list (J * (list R * list C))) :
  RS (list (list (C * J) * (list R * list L * list C))) := 
  schedule_all_jobsAS J (list R * list C) C (list R * list L * list C)
               (schedule_job_aux_opt R2L LLf RRf CCf nps ls000)
                cs000 ws (rs000, ls000, cs000).


(* B instantiates to PSort. zs is the processor state so far. w is a
   job from the runqueue. here cs000 ls000 are for the INITIAL
   assignment. given the job w, tries to assign it to each of the 
   cores, for each of the partial traces. *)
Definition schedule_job_allSC {J R L C} {X1: BDT J} {X2: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L -> J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (nps: list (J * C))
         (ls000: list L) 
         (cs000: list C)
         (* state zs: allocation history so far *)
         (zs: list (list (C * J) * (list R * list L * list C)))
         (w: (J * (list R * list C))) :
  RS (list (list (C * J) * (list R * list L * list C))) :=
  schedule_jallAS
    (schedule_job_aux_opt R2L LLf RRf CCf nps ls000)
                cs000 zs w.

(* fold_left: recurse on the runqueue ws, accumulating the changes *)
Definition schedule_job_foldSC {J R L C} {X1: BDT J} {X2: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L -> J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (nps: list (J * C))
         (ls000: list L) 
         (cs000: list C)
         (ws: list (J * (list R * list C)))
         (pr: list (list (C * J) * (list R * list L * list C))) :
  RS (list (list (C * J) * (list R * list L * list C))) :=
  schedule_jfoldAS (schedule_job_aux_opt R2L LLf RRf CCf nps ls000)
               cs000 ws pr.


(****** USELESS *********************************************************)
(*
Definition UnpackW_base {J H S: Type}
           (ls: list (J * H)) (jis: J * H * S) :
  (list (J * H) * S) := (fst jis :: ls, snd jis).


Definition schedule_jtocs_internS1 {J I C S: Type}
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) :
  list (RS (option (list (C * J) * S))) := map (UnpackS F ls ji s) cs.  

Definition UnpackW {J I C S: Type}
           (F: (J * I) -> S -> C -> RS (SRes J C S))
           (ls: list (J * SJust J C)) (ji: J * I) (s: S) (c: C) :
  RS (list (J * SJust J C) * S) :=
  match F ji s c with
  | OK (jst, s1) => OK _ (jst :: ls, s1)                                   
  | Error _ => Error _ None end.                        

Definition UnpackS1 {J I C S: Type}
           (F: (J * I) -> S -> C -> RS (SRes J C S))
           (ls: list (C * J)) (ji: J * I) (s: S) (c: C) :
  RS (option (list (C * J) * S)) :=
  match F ji s c with
  | OK (j1, SchedJob c1, s1) => OK _ (Some ((c1, j1) :: ls, s1))
  | OK (j1, _, _) => OK _ None                                    
  | Error _ => Error _ None end.                        

*)

(*************************************************************************)

(*
(* If the job ji can be scheduled on some core, it returns the partial
schedules generated by the updates. If ji cannot be scheduled on any
core, it returns the originary partial schedule. Notice that in case
ji can be schedueld on some core, the originary schedule is not
included in the updated ones. This corresponds to the idea: if the job
can be scheduled, it has to be scheduled. *)
Definition schedule_jtocs_aux {J I C S: Type}
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) :
  list (list (C * J) * S) :=
  let FF := schedule_jtocs_intern F cs ji ls s
  in match unoptL FF with
     | nil  => [(ls, s)]
     | ys => ys end.           


Definition schedule_jtocsS {J I C S: Type}
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) :
  RS (list (list (C * J) * S)) :=
  let FF := schedule_jtocs_internS F cs ji ls s
  in match unoptRS FF with
     | nil  => [(ls, s)]
     | ys => ys end.           
*) 

(**** NOT USED *************************************************************)

Definition Unpack {J I C S: Type}
           (F: (J * I) -> S -> C -> option ((C * J) * S))
           (ls: list (C * J)) (ji: J * I) (s: S) (c: C) :
  option (list (C * J) * S) :=
  match F ji s c with
  | Some (xx, s1) => Some (xx :: ls, s1)
  | None => None end.                        

Definition schedule_jtocs_intern {J I C S: Type}
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) :
  list (option (list (C * J) * S)) := map (Unpack F ls ji s) cs.  

(* If the job ji can be scheduled on some core, it returns the partial
schedules generated by the updates. If ji cannot be scheduled on any
core, it returns the originary partial schedule. Notice that in case
ji can be schedueld on some core, the originary schedule is not
included in the updated ones. This corresponds to the idea: if the job
can be scheduled, it has to be scheduled. *)
Definition schedule_jtocs {J I C S: Type}
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) :
  list (list (C * J) * S) :=
  let FF := schedule_jtocs_intern F cs ji ls s
  in match unoptL FF with
     | nil  => [(ls, s)]
     | ys => ys end.           

(*************************************************************************)


Definition schedule_jall {J I C S: Type}
  (F: (J * I) -> S -> C -> option ((C * J) * S))         
  (cs: list C) (zs: list (list (C * J) * S)) (ji: J * I) :
    list (list (C * J) * S) :=
  concat (map (fun xx => schedule_jtocs F cs ji (fst xx) (snd xx)) zs).

Definition schedule_jfold {J I C S: Type}
  (F: (J * I) -> S -> C -> option ((C * J) * S))         
  (cs: list C) (ws: list (J * I)) (zs: list (list (C * J) * S)) :
    list (list (C * J) * S) := 
  fold_left (schedule_jall F cs) ws zs.

Definition schedule_all_jobs (J I C S: Type)
  (F: (J * I) -> S -> C -> option ((C * J) * S))         
  (cs: list C) (ws: list (J * I)) (s: S) : list (list (C * J) * S) :=
  schedule_jfold F cs ws [(nil, s)].

(*
Definition mk_schedule_jobs {J R L C} {X1: BDT J} {X2: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L -> J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (nps: list (J * C))
         (rs000: list R) 
         (ls000: list L) 
         (cs000: list C)
         (ws: list (J * (list R * list C))) :
  list (list (C * J) * (list R * list L * list C)) := 
  schedule_all_jobs J (list R * list C) C (list R * list L * list C)
                (schedule_job_aux_opt R2L LLf RRf CCf nps ls000)
                cs000 ws (rs000, ls000, cs000).
*)

(*******************************************************************)

(*
(* B instantiates to PSort. zs is the processor state (all the partial
   traces so far). w is a job from the runqueue. This function tries
   to assing w, given partial trace st, to each of the cores in cs
   (using 'map'). *)
Definition schedule_job_to_cores {J R L C} {X1: BDT J} {X2: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L -> J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (nps: list (J * C))
         (ls000: list L) 
         (cs000: list C)
         (* state st: current partial trace *)
         (st: (list (C * J) * (list R * list L * list C)))
         (w: (J * (list R * list C))) :
  list (list (C * J) * (list R * list L * list C)) :=
  schedule_jtocs (schedule_job_aux_opt R2L LLf RRf CCf nps ls000)
               cs000 w (fst st) (snd st).

(* B instantiates to PSort. zs is the processor state so far. w is a
   job from the runqueue. here cs000 ls000 are for the INITIAL
   assignment. given the job w, tries to assign it to each of the 
   cores, for each of the partial traces. *)
Definition schedule_job_all {J R L C} {X1: BDT J} {X2: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L -> J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (nps: list (J * C))
         (ls000: list L) 
         (cs000: list C)
         (* state zs: allocation history so far *)
         (zs: list (list (C * J) * (list R * list L * list C)))
         (w: (J * (list R * list C))) :
  list (list (C * J) * (list R * list L * list C)) :=
  schedule_jall (schedule_job_aux_opt R2L LLf RRf CCf nps ls000)
                cs000 zs w.

(* fold_left: recurse on the runqueue ws, accumulating the changes *)
Definition schedule_job_fold {J R L C} {X1: BDT J} {X2: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L -> J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (nps: list (J * C))
         (ls000: list L) 
         (cs000: list C)
         (ws: list (J * (list R * list C)))
         (pr: list (list (C * J) * (list R * list L * list C))) :
  list (list (C * J) * (list R * list L * list C)) :=
  schedule_jfold (schedule_job_aux_opt R2L LLf RRf CCf nps ls000)
               cs000 ws pr.

*)

(*
Definition schedule_jtocs_internS_aux {J I C S: Type}
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) :
  list (RS (option (list (C * J) * S))) := map (UnpackS F ls ji s) cs.  

Definition RS_map_fold {A} (ls: list (RS A)) : RS (list A) :=
  fold_right (fun x ys => match (x, xs) with (OK y, OK ys) => OK (y :: ys))
Definition schedule_jtocs_internS_aux {J I C S: Type}
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) :
  RS (list (option (list (C * J) * S))) :=
  
Definition schedule_jtocs_internS {J I C S: Type}
           (F: (J * I) -> S -> C -> RS (SRes J C S))
           (cs: list C)         
           (ji: J * I) (ls: list (C * J)) (s: S) :
  list (RS (option (list (C * J) * S))) :=
  match    

           (ls: list (J * SJust J C)) (ji: J * I) (s: S) (c: C) :
  RS (list (J * SJust J C) * S) :=
  match F ji s c with
  | OK (jst, s1) => OK _ (jst :: ls, s1)                                   
  | Error _ => Error _ None end.                        
*)


(**********************************************************************)
(*** Abstract specification *****************************)

Definition abs_is_running {J C S} {X: BDT J}
           (sst: (list (C * J) * S))
           (j: J) : bool :=
  let ls := fst sst
  in InList (map snd ls) j.

(*
Definition abs_is_running_old {J R L C} {X: BDT J}
           (sst: (list (C * J) * (list R * list L * list C)))
           (j: J) : bool :=
  let ls := fst sst
  in InList (map snd ls) j.
*)

Definition abs_is_running_on_core {J R L C} {X: BDT J} {X1: BDT C}
           (sst: (list (C * J) * (list R * list L * list C)))
           (j: J) (c: C) : bool :=
  let ls := map (fun x => (snd x, fst x)) (fst sst)
  in match findE ls j with
     | Some x => T_eqb x c
     | _ => false end.                      

Definition abs_has_gteq_priority {J R C} {X: BDT J}
           (ws: list (J * (list R * list C)))
           (j1 j2: J) : bool :=
  is_before (map fst ws) j1 j2.


(* OK - requires global pre-computation of non-preemptible jobs, to
   obtain ws *)
Definition abs_is_not_preemptible {J C} {X: BDT J}
           (ws: list (J * C))
           (j: J) : bool :=
  match findE ws j with
  | None => false
  | Some x => true end.


(* j1 is blocked by j2 when the list is non-empty *)
Definition blocking_list {J L D}
         {X1: BDT J} {X2: BDT D}
         (L2JL: list L -> J -> list L)
         (L2D: L -> D)
         (* ls0 are the old locks (may be old activation locks, 
                                   or current activation locks);
            ls1 are the locks that are requested (not assigned yet) by j1 *)
         (ls0 ls1: list L)
         (j1 j2: J) : list D :=
  (* old locks of j2 *)   
  let ls_old_J2 := L2JL ls0 j2               
  (* the intersection between new requests from j1 and
     lock already owned by j2 *)                     
  in intersect (map L2D ls1) (map L2D ls_old_J2).

(* ls0 can be instantiated in two different ways:
   with old activation locks (past), or current activation locks (hpj) *) 
Definition abs_has_been_blocked {J R C L1 L2}
         {X1: BDT J} {X2: BDT L1}
         (R2L: R -> (L1 * L2))
         (L2JL: list (L1 * L2) -> J -> list (L1 * L2))
         (ls0: list (L1 * L2))
         (ws: list (J * (list R * list C)))
         (j1 j2: J) : bool :=
  let xs := match findE ws j1 with
            | (Some xi1) => let ls1 := map R2L (fst xi1)
                            in blocking_list L2JL fst ls0 ls1 j1 j2
            (* j not in ws, this is actually an error *)    
            | _ => nil end                      
  in match xs with
     | _ :: _ => true  
     | nil => false end.

Definition abs_has_just_been_blocked_by_hpj {J R C L1 L2}
         {X1: BDT J} {X2: BDT L1}
         (R2L: R -> (L1 * L2))
         (L2JL: list (L1 * L2) -> J -> list (L1 * L2))
         (sst: (list (C * J) * (list R * list (L1 * L2) * list C))) 
         (ws: list (J * (list R * list C)))
         (j1 j2: J) : bool :=
  let ls0 := snd (fst (snd sst))
  in abs_has_been_blocked R2L L2JL ls0 ws j1 j2.

                       
Definition abs_can_run_on_core {J R C} {X1: BDT J} {X2: BDT C}  
         (ws: list (J * (list R * list C)))
         (j: J) (c: C) : bool :=
  match findE ws j with
  | None => false
  | Some x => InList (snd x) c end.            
 
Definition abs_is_pending {J R C} {X1: BDT J}
         (ws: list (J * (list R * list C)))
         (j: J) : bool :=           
  InList (map fst ws) j.  

Definition AbsSoundPrefix {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C} 
         (nps: list (J * C))
         (ws: list (J * (list R * list C))) 
         (sst: (list (C * J) * (list R * list (L1 * L2) * list C)))
         (j: J) : Prop :=
  forall j' c', 
    abs_is_running_on_core sst j' c' = true ->
         (abs_has_gteq_priority ws j' j = true \/
          abs_is_not_preemptible nps j' = true).
    
Definition AbsSoundnessConseq {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (ws: list (J * (list R * list C))) 
         (sst: (list (C * J) * (list R * list (L1 * L2) * list C))) 
         (j: J) (c: C) : Prop :=
    abs_can_run_on_core ws j c = true ->
       (exists j': J,
         (abs_is_running_on_core sst j' c = true) /\
         (abs_has_gteq_priority ws j' j = true \/
          abs_is_not_preemptible nps j' = true))
       \/ (exists j': J,
        abs_has_been_blocked R2L ff2 ls000 ws j j' = true
        \/ abs_has_just_been_blocked_by_hpj R2L ff2 sst ws j j' = true). 

Definition LocAbsSoundness {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (ws: list (J * (list R * list C))) 
         (sst: (list (C * J) * (list R * list (L1 * L2) * list C))) 
         (j: J) (c: C) : Prop :=
  not (abs_is_running sst j = true) ->
  AbsSoundnessConseq R2L ff2 ls000 nps ws sst j c.

Definition AbsSoundness {J R L1 L2 C}
         {X1: BDT J} {X2: BDT C} {X3: BDT L1}
         (R2L: R -> (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (cs000: list C)  
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (ws: list (J * (list R * list C))) 
         (sst: (list (C * J) * (list R * list (L1 * L2) * list C)))
         (j: J) : Prop :=
    not (abs_is_running sst j = true) ->
    forall c: C, In c cs000 ->
        AbsSoundnessConseq R2L ff2 ls000 nps ws sst j c.

Definition LocAbsCoreSoundness {J R L C}
      {X1: BDT J} {X5: BDT C}
         (cs0: list C)
         (sst: (list (C * J) * (list R * list L * list C)))
         (c: C) : Prop :=
  let fcs := snd (snd sst)
  in let acs := map fst (fst sst)                             
  in InList cs0 c = true ->
     (InList fcs c = true
      \/ InList acs c = true) /\
     (InList fcs c = true /\ InList acs c = true -> False).

Definition AbsCoreSoundness {J R L C}
      {X1: BDT J} {X5: BDT C}
         (cs0: list C)
         (sst: (list (C * J) * (list R * list L * list C))) : Prop :=
  forall c: C, LocAbsCoreSoundness cs0 sst c.


Definition AbsSoundness_statement {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2)
               -> J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (nps: list (J * C))         
         (ws: list (J * (list R * list C))) : Prop :=
  forall ssts,
    OK _ ssts = mk_schedule_jobsS R2L LLf RRf CCf nps rs0 ls0 cs0 ws -> 
    forall sst, In sst ssts -> 
      forall j: J, abs_is_pending ws j = true ->
                   AbsSoundness R2L ff2 cs0 ls0 nps ws sst j.             


(**********************************************************************)
(*** concrete instantiation of the main abstract algorithm 
  and of the abstract spec ******************)

(* deals with lock requests. P job: either it can satisfy all the
   reqs, or returns None for locks. NP job: returns unchanged if not
   satisfiable. This guarantees that NP jobs won't be preempted (only
   None triggers premption) *)
Definition cond_renv_P_trafo1 (rs1 rs2: list ReqInfo)
           (ls1 ls2 ls3: list LockInfo) (j: job_id) :
  ((list LockInfo + job_id) * list ReqInfo) :=
  let rs3 := delete_reqs_eq rs1 rs2
  in let pls3 := compatible_locks_union1 ls1 ls2 ls3 j
  in match pls3 with
     | inl _ => (pls3, rs3)
     | inr _ => (pls3, rs1) end.               


(* WRONG: should ensure spinning behaviour, not necessarily NP.
   useless: does not ensure NP behaviour *)
Definition inst_is_not_spinning (ps: PSort) : bool :=
  match ps with
  | NP_job => true
  | _ => false end.              

Definition base_already_running (t: time)
           (env: JEnv (time * option nat)) (j: job_id) : bool :=
  match (findE env j) with 
  | Some x => negb (just_rescheduled t (snd x))
  | _ => false end.                 

Definition already_running (tm: TimeMod)
           (env: Job_envs) (j: job_id) : bool :=
  base_already_running (TM_time tm) (TJE_budget env) j.              

(* TO BE CHECKED: this says that all the blocking locks were obtained
   before the current activation. possible alternative: replace
   list_max with list_min, to say that at least one was obtained
   before. However, the latter seems unreasonably weak. *)
Definition already_held_lock (tm: TimeMod)
           (lenv: list Lock) : bool :=  
  let ls := map snd (map snd lenv)
  in let t1 := list_max ls              
  in ltb t1 (TM_time tm).

(* concrete algorithm (abstract algorithm instantiation) *)
Definition mk_instant_schedules_S (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs) 
           (tenv: Task_env) (lenv: Clus_envs) (cenv: Core_env) : 
    RS (list (CEnv job_id * (list ReqInfo * list LockInfo * list core_id))) :=
  @mk_schedule_jobsS job_id _ _ _ _ _  
                    (new_req2lock M tm jenv renv)
                    compatible_locks_union1
                    delete_reqs_eq
                    properly_remove_core
                    (non_preemptible_cores2 M tm renv jenv tenv cenv)
                    (RE_reqs renv)
                    (RE_locks renv)
                    (present_cores M)
                    (SchedInfoCLG_env M tm jenv renv tenv lenv).

(* concrete specification *)
Definition InstSoudness_statement (M: Model)
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs) 
           (tenv: Task_env) (lenv: Clus_envs) (cenv: Core_env) : Prop :=
  @AbsSoundness_statement job_id ReqInfo Lock _ core_id _ _ _  
                    (new_req2lock M tm jenv renv)
                    compatible_locks_union1
                    delete_reqs_eq
                    properly_remove_core
                    job_locks
                    (present_cores M)
                    (RE_reqs renv)
                    (RE_locks renv)
                    (non_preemptible_cores2 M tm renv jenv tenv cenv)
                    (SchedInfoCLG_env M tm jenv renv tenv lenv).


(************************************************************************)
(*** Deterministic algorithm ***************************************)

Definition apply_det_policy_S (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs) 
           (tenv: Task_env) (lenv: Clus_envs) (cenv: Core_env) : 
    option (CEnv job_id * (list ReqInfo * list LockInfo * list core_id)) :=
  let ffs := mk_instant_schedules_S M tm jenv renv tenv lenv cenv
  in match ffs with
  | OK fs => let ls := map fst fs                               
             in let x := model_det_pol M jenv ls
             in let d := match fs with
                   | nil => None | v :: _ => Some v end   
             in match x with
                | Some y => if InList ls y then findE2 fs y else d   
                | _ => d end
  | _ => None end.                


Definition opt_upE {A B C} (t: C) (ls: list (A * B)) :
  list (option (B * C) * A) :=
  map (fun x => (Some (snd x, t), fst x)) ls.

(* main deterministic algorithm *)
Definition QM_apply_scheduling (M: Model) :
  @State (model_imms M) -> RS State :=
  fun sst =>
    match sst with
    | SST tenv cenv jenv lenv renv tm =>
      let lls := apply_det_policy_S M tm jenv renv tenv lenv cenv
      in match lls with
         | (Some (cjs, (reqs, locks, _))) =>
           let jcenvs := (JEnv_reschedule_list tm jenv cenv
                                         (opt_upE (TM_time tm) cjs))
           in OK _ (SST (model_imms M) tenv (snd jcenvs) (fst jcenvs) lenv
                                       (R_envs reqs locks) tm)
         | _ => Error _ None end end.          
      

(****************************************************************************)
(*** Scheduler routine ***********************************************)

Definition Arrival_Manager (M: Model) (MD: ModelData)
           (t: time) : SA State :=
    SLift (TM_sched_time_update M MD t)
    >s> (AM_add_new_jobs M MD)
    >sl> AM_add_lock_reqs M MD.  

Definition Observation_Manager (M: Model) (MD: ModelData) : SA State :=
  SLift (OM_update_rec_service M)                    
  >sl> OM_delete_complete M MD
  >sl> LL_update_task_budgets M.                        

Definition Method_Update_Manager (M: Model) : SA State :=
  SLift (TT_update_task_priority M)
  >sl> LL_update_active_tasks M
  >sl> JJ_update_job_cluster M
  >sl> JJ_update_job_affinity M                            
  >sl> JJ_update_job_full_budget M
  >sl> JJ_update_job_nptag M.                               

(* budget update and reset needs to precede priority update *)
Definition Attribute_Update_Manager (M: Model) : SA State :=
  SLift (UM_budget_reset M)
  >sl> JJ_update_job_priority M.

Definition Lock_Manager (M: Model) (MD: ModelData) : SA State :=
  SLift (QM_process_unconditional_reqs M)
  >sl> (QM_process_spinning_reqs M)      
  >sl> (AM_release_locks M MD)
  >sl> (AM_delete_timers M)       
  >sl> QM_update_LPPS M.      

Definition Scheduling_Manager (M: Model) (MD: ModelData) : SA State :=
  QM_apply_scheduling M
  >sl> TM_act_time_update M MD.


Definition SchedStateUpdate (MM: Model) (MD: ModelData) (t: time) :
  SA State :=
  Arrival_Manager MM MD t
  >s> Observation_Manager MM MD
  >s> Method_Update_Manager MM
  >s> Attribute_Update_Manager MM
  >s> Lock_Manager MM MD
  >s> Scheduling_Manager MM MD.                       


(**** END ********************************************************)

(*
Print intersect.
Check intersect.

Definition funny (ls1 ls2: list nat) : list nat :=
  intersect ls1 ls2.


(* j1 is blocked by j2 when the list is non-empty *)
Definition past_block_list {J R C B L1 L2}
         {X1: BDT J} {X2: BDT L1}
         (R2L: R -> (L1 * L2))
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ws: list (J * (list R * list C * B)))
         (j1 j2: J) : list L1 :=
  (* old locks of j1 and j2; we only consider locks that have been
     assigned to j2 in the past, not in the current activation *)
  (* old locks of j2 *)                    
  let ls_old_J2 := ff2 ls0 j2               
  in match (findE ws j1) with
     | (Some xi1) =>
       (* locks from new reqs of j1 *)
       let ls_new_J1 := map R2L (fst (fst xi1))
       (* all the locks of j1 *)                    
       (* in let ls_J := ls_old_J ++ ls_new_J *)
          (* the intersection between new requests from j1 and
             lock already owned by j2 *)                     
          in (intersect (map fst ls_new_J1) (map fst ls_old_J2))
     | _ => nil          
     end.



(* j1 is blocked by j2 when the list is non-empty *)
Definition hpj_blocking_list {J R C B L1 L2}
         {X1: BDT J} {X2: BDT L1}
         (R2L: R -> (L1 * L2))
  (* ls0 are the locks already assigned during the current activation *)
         (ls0 ls1: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (ws: list (J * (list R * list C * B)))
         (j1 j2: J) : list L1 :=
  (* old locks of j1 and j2: they should include locks assigned in the
     current activation, if j2 is scheduled (thus higher-priority than
     j1) *)
  (* all the already assigned locks (old and not-so-old) *)
  let ls_all := ls000 ++ ls1 
  (* old locks of j1 (note, all the old j1 locks have to be in ls0 ) *)
  in let ls_old_J := ff2 ls000 j1
  (* all the locks of j2 *)                     
  in let ls_J2 := ff2 j2 ls_all    
  in match (findE ws j1) with
     | (Some xi1) =>
       (* locks from new reqs of j1 *)
       let ls_new_J := map R2L (fst (fst xi1))
       (* all the locks of j1 *)                    
       in let ls_J := ls_old_J ++ ls_new_J            
       in (intersect (map fst ls_J) (map fst ls_J2))
     | _ => nil          
     end.



(* j1 is blocked by j2 *)
Definition new_block_list {J R C B L1 L2}
         {X1: BDT J} {X2: BDT L1}
         (R2L: R -> (L1 * L2))
  (* ls000: old locks; 
     ls1: locks already assigned during the current activation *)
         (ls000 ls1: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (ws: list (J * (list R * list C * B)))
         (j1 j2: J) : list L1 :=
  (* old locks of j1 and j2: they should include locks assigned in the
     current activation, if j2 is scheduled (thus higher-priority than
     j1) *)
  (* all the already assigned locks (old and not-so-old) *)
  let ls_all := ls000 ++ ls1 
  (* old locks of j1 (note, all the old j1 locks have to be in ls0 ) *)
  in let ls_old_J := ff2 ls000 j1
  (* all the locks of j2 *)                     
  in let ls_J2 := filter (fun x => T_eqb (ff4 (fst x)) j2) ls_all    
  in match (findE ws j1) with
     | (Some xi1) =>
       (* locks from new reqs of j1 *)
       let ls_new_J := map R2L (fst (fst xi1))
       (* all the locks of j1 *)                    
       in let ls_J := ls_old_J ++ ls_new_J            
       in (intersect (map fst ls_J) (map fst ls_J2))
     | _ => nil          
     end.


Definition abs_has_been_blocked_by {J R C B L1 L2}
         {X1: BDT J} {X2: BDT L1}
         (R2L: R -> (L1 * L2))
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ws: list (J * (list R * list C * B)))
         (j1 j2: J) : bool :=
  let xs := past_block_list R2L ls0 ff2 ws j1 j2
  in match xs with
     | _ :: _ => true  
     | nil => false end.

(* ff3 is just to say that the locks in the block list have been
   acquired by the blocking job (j2) at previous activations. This
   could be refied, by saying that they have been acquired before the
   blocking requests (by j1) were made.  *)
Definition abs_is_blocked_by_hpj {J R C B L1 L2}
           {X1: BDT J} {X2: BDT L1}
         (R2L: R -> (L1 * L2))
         (ls000 ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (ws: list (J * (list R * list C * B)))
(*         (sst: (list (C * J) * (list R * list (L1 * L2) * list C))) *)
         (j1 j2: J) : bool :=
  let xs := new_block_list R2L ls000 ls0 ff2 ff4 ws j1 j2
  in andb (is_before (map fst ws) j2 j1)
     (match xs with
      | _ :: _ => true  
      | nil => false end).
*)

(********************************************************************)
(********************************************************************)
(********************************************************************)
(******************************************************************)
(***** NOT USED *******************)
(*
(* OK. b = false: job is non-preemptible *)
Definition cond_opt_sched_output {J R L C} (b: bool) 
           (xs: list (C * J)) (rs0 rs1: R) (ls0: L) 
           (ls: L + J) (cs0: list C) (cs: option (list C)) (y: C * J) :
  (list (C * J) * (R * L * list C)) :=
  match (b, ls, cs) with
  | (_, inl ls1, Some cs1) => (y :: xs, (rs1, ls1, cs1))
  | (false, inr _, Some cs1) => (y :: xs, (rs0, ls0, cs1))          
  | (_, _) => (xs, (rs0, ls0, cs0))
  end.              

Definition cond_opt_sched_output2 {J R L C} (cs0: list C)
           (b: bool) (pj: option J) (pcs: option (list C))
           (xs: list (C * J)) (rs: R) (ls: L) (y: C * J) :
  (list (C * J) * (R * L * list C)) :=
  match (b, pj, pcs) with
  | (_, None, Some cs1) => (y :: xs, (rs, ls, cs1))
  | (false, Some j, Some cs1) => (y :: xs, (rs, ls, cs1))          
  | (_, _) => (xs, (rs, ls, cs0))
  end.              


Definition compatible_locks_union (ls1 ls2: list LockInfo) :
  option (list LockInfo) :=
  let ls := ls1 ++ ls2
  in if (OK_locks ls) then Some ls else None.


(* deals with lock requests. P job: either it can satisfy all the
   reqs, or returns None for locks. NP job: returns unchanged if not
   satisfiable. This guarantees that NP jobs won't be preempted (only
   None triggers premption) *)
Definition cond_renv_P_trafo (rs1 rs2: list ReqInfo)
           (ls1 ls2: list LockInfo) :
  (option (list LockInfo) * list ReqInfo) :=
  let rs3 := delete_reqs_eq rs1 rs2
  in let ls3 := compatible_locks_union ls1 ls2
  in match ls3 with
     | Some _ => (ls3, rs3)
     | _ => (None, rs1) end.               


Definition LocAbsSoundnessE {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (cs0: list C)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B))) 
         (sst: (list (C * J) * (list R * list (L1 * L2) * list C)))
         (j: J) (c: C) : Prop :=
  LocAbsSoundness R2L ls0 ff2 ff4 nps ws sst j c /\
  LocAbsCoreSoundness cs0 sst c.

Definition AbsSoundnessE {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (cs0: list C)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B))) 
         (sst: (list (C * J) * (list R * list (L1 * L2) * list C)))
         (j: J) : Prop :=
  AbsSoundness R2L cs0 ls0 ff2 ff4 nps ws sst j /\
  AbsCoreSoundness cs0 sst.

(* NOT USED: j1 and j2 block each other *)
Definition block_list {J R C B L1 L2}
         {X1: BDT J} {X2: BDT L1}
         (R2L: R -> (L1 * L2))
         (ls0: list (L1 * L2))
         (ff1: list R -> J -> list R)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ws: list (J * (list R * list C * B)))
         (j1 j2: J) : list L1 :=
  (* old locks of j1 and j2; this should include locks assigned in the
     current activation, if j2 is scheduled (thus higher-priority than
     j1) *)                
  let ls12 := ff2 ls0 j1               
  in let ls22 := ff2 ls0 j2               
  in match (findE ws j1, findE ws j2) with
     | (Some xi1, Some xi2) =>
       (* locks from new reqs of j1 *)
       let ls13 := map R2L (fst (fst xi1))
       (* locks from new reqs of j2 *)
       in let ls23 := map R2L (fst (fst xi2))
       in let lsA := ls12 ++ ls13
       in let lsB := ls22 ++ ls23                      
          in (intersect (map fst lsA) (map fst lsB))
     | _ => nil          
     end.

(*
  let ls_old_J := ff2 ls0 j1
  in let jenv := EEnvK1 sst                    
  in match (findE ws j1, findE jenv j2) with
     | (Some xi1, Some yi2) =>
       (* locks from new reqs of j1 *)
       let ls_new_J := map R2L (fst (fst xi1))
       in let ls_new_NJ := snd (fst yi2)                    
       in let ls_J := ls_old_J ++ ls_new_J            
          in (intersect (map fst ls_J) (map fst ls_new_NJ))
     | _ => nil          
     end.
*)
(*
(* j1 is blocked by j2 *)
Definition asym_block_list {J R C B L1 L2}
         {X1: BDT J} {X2: BDT L1}
         (R2L: R -> (L1 * L2))
  (*      (rs0: list R)  (* redundant *) *)
         (ls0: list (L1 * L2))
         (ff1: list R -> J -> list R)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ws: list (J * (list R * list C * B)))
         (j1 j2: J) : list L1 :=
  (* old locks of j1 and j2; this should include locks assigned in the
     current activation, if j2 is scheduled (thus higher-priority than
     j1) *)                
  let ls12 := ff2 ls0 j1               
  in let ls22 := ff2 ls0 j2               
  in match (findE ws j1, findE ws j2) with
     | (Some xi1, Some xi2) =>
       (* locks from new reqs of j1 *)
       let ls13 := map R2L (fst (fst xi1))
       in let lsA := ls12 ++ ls13             
          in (intersect (map fst lsA) (map fst ls22))
     | _ => nil          
     end.
*)

Definition schedule_job_auxC {J B R L C} {X1: BDT J} {X2: BDT C} 
         (R2L: R -> L)
         (LLf: list R -> list R ->
               list L -> list L -> J -> (list L + J) * list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool) 
         (nps: list (J * C))
         (w: (J * (list R * list C * B)))
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (asgs: list (C * J)) (c: C) :
   option (list (C * J) * (list R * list L * list C)) :=
  (* rs are the job w reqs, ls the corresponding locks *)
  match w with
     | (j, (rs, cs, b)) =>
       let ls := map R2L rs
       in let pp := LLf rs0 rs ls0 ls j   
       in let pls1 := fst pp
       in let rs1 := snd pp
       in let ls1np := match pls1 with
                       | inl ls1 => ls1
                       | inr _ => ls0 end
       in match (InList cs c) with
          | false => None     
          | true =>      
            match (findE nps j) with
               (* preemptible *)
             | None =>
               let F := fun c0 =>
                          cond_opt_sched_output (BBf b) asgs rs rs1 ls pls1
                                                cs0 (CCf c0 cs0) (c0, j)
               in Some (F c)                         
               (* non-preemptible *)     
             | Some c => Some ((c, j) :: asgs, (rs1, ls1np, cs0))     
           end end end.


(* Favourite algorithm. B instantiates to PSort. zs is the processor
   state so far. w is a job from the runqueue. here cs0 rs0 ls0 are
   for the INITIAL assignment (i.e. w is the first job of the ordered
   list). case analysis on the previous state. *)
Definition schedule_jobC {J B R L C} {X1: BDT J} {X2: BDT C}
         (R2L: R -> L)
         (LLf: list R -> list R ->
               list L -> list L -> J -> (list L + J) * list R)
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (nps: list (J * C))
         (* zs: allocation history so far *)
         (zs: list (list (C * J) * (list R * list L * list C)))
         (w: (J * (list R * list C * B))) (c: C) :
  list (list (C * J) * (list R * list L * list C)) :=
  let F := schedule_job_auxC R2L LLf CCf BBf nps w 
  in match zs with
     | nil => unoptL [F cs0 rs0 ls0 nil c]
     | ys => unoptL (map (fun y => match y with (asgs, (rqs, lks, fcs)) =>
                               F fcs rqs lks asgs c end) ys)
     end.     

(* Favourite algorithm. B instantiates to PSort. zs is the processor
   state so far. w is a job from the runqueue. here cs0 rs0 ls0 are
   for the INITIAL assignment (i.e. w is the first job of the ordered
   list). case analysis on the previous state. *)
Definition schedule_job {J B R L C} {X1: BDT J} {X2: BDT C}
         (R2L: R -> L)
         (LLf: list R -> list R ->
               list L -> list L -> J -> (list L + J) * list R)
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (nps: list (J * C))
         (zs: list (list (C * J) * (list R * list L * list C)))
         (w: (J * (list R * list C * B))) :
  list (list (C * J) * (list R * list L * list C)) :=
  concat (map (schedule_jobC R2L LLf CCf BBf cs0 rs0 ls0 nps zs w) cs0).


(* fold_left: recurse on the runqueue ws *)
Definition fold_schedule_job2 {J B R L C} {X1: BDT J} {X2: BDT C}
         (R2L: R -> L)
         (LLf: list R -> list R ->
               list L -> list L -> J -> (list L + J) * list R)
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (pr: list (list (C * J) * (list R * list L * list C))) :
  list (list (C * J) * (list R * list L * list C)) :=
  fold_left (schedule_job R2L LLf CCf BBf cs0 rs0 ls0 nps) ws pr. 


Definition mk_schedule_jobs_OLD {J B R L C} {X1: BDT J} {X2: BDT C}
         (R2L: R -> L)
         (LLf: list R -> list R ->
               list L -> list L -> J -> (list L + J) * list R)
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B))) :
  list (list (C * J) * (list R * list L * list C)) :=
  fold_schedule_job2 R2L LLf CCf BBf cs0 rs0 ls0 nps ws nil.




(*** SUPERSEDED ******************************)

Definition opt_sched_output {A B C D}
           (x: (A * (B * option C * option D))) :
  option (A * (B * C * D)) :=
  match x with
  | (a, (b, Some c, Some d)) => Some (a, (b, c, d))
  | _ => None end.

(* here cs0 rs0 ls0 are for the PREVIOUS assignment. the result is a
   list of assignments of cores to jobs (a list of possible shcedules,
   or processor states) *)
Definition schedule_job_aux_OLD {J B R L C} {X: BDT J}  
         (R2L: R -> L)
         (LLf: B -> list R -> list R ->
               list L -> list L -> option (list L) * list R)
         (CCf: C -> list C -> option (list C))
         (nps: list (J * C))
         (w: (J * (list R * list C * B)))
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (asgs: list (C * J)) :
  list (option (list (C * J) * (list R * list L * list C))) :=
     match w with
     | (j, (rs, cs, b)) =>
       let pp := LLf b rs0 rs ls0 (map R2L rs) (* the locks so far *)  
       in let ls1 := fst pp
       in let rs1 := snd pp                 
          in match (findE nps j) with
             | None => map (fun c => (opt_sched_output
                              ((c, j) :: asgs, (rs1, ls1, CCf c cs0)))) cs
             | Some c => [(opt_sched_output ((c, j) :: asgs,
                                             (rs1, ls1, Some cs0)))]     
           end end.

(* NOT USED !!!!!!!!!!!!! *)
Definition cond_renv_NP_trafo_base {R L}
           (F: list R -> list R ->
               list L -> list L ->
               option (list L) * list R) 
           (rs1 rs2: list R)
           (ls1 ls2: list L) :
  (list L * list R) :=
  let pp := F rs1 rs2 ls1 ls2
  in match pp with
     | (Some x, y) => (x, y)
     | _ => (ls2, rs2) end.              
(*
Definition cond_renv_NP_trafo_aux {R L}
           (F: option (list L) * list R) 
           (rs1 rs2: list R)
           (ls1 ls2: list L) :
  (list L * list R) :=
  let pp := F rs1 rs2 ls1 ls2
  in match pp with
     | (Some x, y) => (x, y)
     | _ => (ls2, rs2) end.              
*)


Definition schedule_job_aux' {J B R L C} {X: BDT J}  
         (R2L: R -> L)
         (RRf: list R -> list R -> list R)  
         (LLf: list L -> list L -> option (list L))
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool) 
         (nps: list (J * C))
         (w: (J * (list R * list C * B)))
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (asgs: list (C * J)) :
  list (option (list (C * J) * (list R * list L * list C))) :=
     match w with
     | (j, (rs, cs, b)) =>
       let ls1 := LLf ls0 (map R2L rs) (* the locks so far *)  
       in let rs1 := RRf rs0 rs 
       in let ls1np := option_default ls0 ls1                                  
          in match (findE nps j) with
               (* preemptible *)
             | None =>
               let F := fun ls' => (fun c => (opt_sched_output
                             ((c, j) :: asgs, (rs1, ls', CCf c cs0))))
               in match BBf b with
                   (* suspend beh *)          
                  | true => map (F ls1) cs
                   (* spin lock beh *)             
                  | false => map (F (Some ls1np)) cs               
                  end
               (* non-preemptible *)     
             | Some c => [Some ((c, j) :: asgs, (rs1, ls1np, cs0))]     
           end end.


Definition schedule_job_aux_OLD3 {J B R L C} {X: BDT J}  
         (R2L: R -> L)
         (LLf: list R -> list R ->
               list L -> list L -> option (list L) * list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool) 
         (nps: list (J * C))
         (w: (J * (list R * list C * B)))
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (asgs: list (C * J)) :
  list (option (list (C * J) * (list R * list L * list C))) :=
     match w with
     | (j, (rs, cs, b)) =>
       let pp := LLf rs0 rs ls0 (map R2L rs) (* the locks so far *)  
       in let ls1 := fst pp
       in let rs1 := snd pp
       in let ls1np := option_default ls0 ls1                                  
          in match (findE nps j) with
               (* preemptible *)
             | None =>
               let F := fun ls' => (fun c => (opt_sched_output
                             ((c, j) :: asgs, (rs1, ls', CCf c cs0))))
               in match BBf b with
                   (* suspend beh *)          
                  | true => map (F ls1) cs
                   (* spin lock beh *)             
                  | false => map (F (Some ls1np)) cs               
                  end
               (* non-preemptible *)     
             | Some c => [Some ((c, j) :: asgs, (rs1, ls1np, cs0))]     
           end end.


Definition schedule_job_aux_OLD4 {J B R L C} {X: BDT J}  
         (R2L: R -> L)
         (RRf: list R -> list R -> list R)  
         (LLf: list L -> list L -> option (list L))
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool) 
         (nps: list (J * C))
         (w: (J * (list R * list C * B)))
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (asgs: list (C * J)) :
  list (option (list (C * J) * (list R * list L * list C))) :=
     match w with
     | (j, (rs, cs, b)) =>
       let ls1 := LLf ls0 (map R2L rs) (* the locks so far *)  
       in let rs1 := RRf rs0 rs 
       in let ls1np := option_default ls0 ls1                                  
          in match (findE nps j) with
               (* preemptible *)
             | None =>
               let F := fun ls' => (fun c => (opt_sched_output
                             ((c, j) :: asgs, (rs1, ls', CCf c cs0))))
               in match BBf b with
                   (* suspend beh *)          
                  | true => map (F ls1) cs
                   (* spin lock beh *)             
                  | false => map (F (Some ls1np)) cs               
                  end
               (* non-preemptible *)     
             | Some c => [Some ((c, j) :: asgs, (rs1, ls1np, cs0))]     
           end end.


(* WRONG - does not ensure non-preemption *)
Definition abs_is_not_preemptible_WRONG {J R C B} {X: BDT J}
           (ff: B -> bool)
           (ws: list (J * (list R * list C * B)))
           (j: J) : bool :=
  match findE ws j with
  | None => false
  | Some x => ff (snd x) end.


(* deals with lock requests. P job: either it can satisfy all the
   reqs, or returns None for locks. NP job: returns unchanged if not
   satisfiable. This guarantees that NP jobs won't be preempted (only
   None triggers premption) *)
Definition cond_renv_trafo_OLD (ps: PSort) (rs1 rs2: list ReqInfo)
           (ls1 ls2: list LockInfo) :
  (option (list LockInfo) * list ReqInfo) :=
  let rs3 := delete_reqs_eq rs1 rs2
  in let ls3 := compatible_locks_union ls1 ls2
  in let pp := (ls3, rs3)                                     
  in match ps with
     | P_job => pp
     | _ => match ls3 with
            | Some _ => pp
            | _ => (Some ls2, rs2) end end.              

(* NOT USED !!!!!!!!!! *)
Definition cond_renv_NP_trafo
           (rs1 rs2: list ReqInfo)
           (ls1 ls2: list LockInfo) :
  (list LockInfo * list ReqInfo) :=
  cond_renv_NP_trafo_base cond_renv_P_trafo rs1 rs2 ls1 ls2.


(**********************************************************************)

(* Favourite algorithm. B is PSort *)
Definition mk_allpathsK6 {J B R L C}
         (R2L: R -> L)
         (LLf: B -> list R -> list R ->
               list L -> list L -> option (list L) * list R)
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (zs: list (list (C * J) * (list R * list L * list C)))
         (w: (J * (list R * list C * B))) :
  list (list (C * J) * (list R * list L * list C)) :=
  unoptL 
  match zs with
  | nil =>
    match w with
    | (j, (rs, cs, b)) =>
      let pp := LLf b rs0 rs ls0 (map R2L rs)
      in let ls1 := fst pp
      in let rs1 := snd pp                 
      in map (fun c => (opt_sched_output
                          ([(c, j)], (rs1, ls1, CCf c cs0)))) cs end
   (* ** *)      
   | y :: ys =>            
     match (y, w) with
     | (asgs, (rqs, lks, fcs), (j, (rs, cs, b))) =>
       let pp := LLf b rqs rs lks (map R2L rs) (* the locks so far *)  
       in let ls1 := fst pp
       in let rs1 := snd pp                 
       in map (fun c => (opt_sched_output
                    ((c, j) :: asgs, (rs1, ls1, CCf c fcs)))) cs    
     end
   end.    


Definition mk_allpathsK6L {J B R L C}
         (R2L: R -> L)
         (LLf: B -> list R -> list R ->
               list L -> list L -> option (list L) * list R)
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
                  (ws: list (J * (list R * list C * B))) :
  list (list (C * J) * (list R * list L * list C)) :=
  fold_left (mk_allpathsK6 R2L LLf CCf cs0 rs0 ls0) ws nil. 


(***********************************************************************)


Definition job_SchedulingInfo (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (j: job_id) (fi: FInfo) :
  (list ReqInfo * list LockInfo * list core_id) :=
  (job_ResDiff M tm jenv renv j,
   job_TargetCores M tm jenv renv tenv lenv j (JInf fi)).

Definition SchedulingInfo_env (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) :
  JEnv (list ReqInfo * list LockInfo * list core_id) :=
  let fenv := SortedFEnv (model_imms M) (integrated_priority M)
                             renv tenv jenv                    
  in mapEf2 (job_SchedulingInfo M tm jenv renv tenv lenv) fenv.

Definition SchedulingInfo_map (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (j: job_id) :
  option (list ReqInfo * list LockInfo * list core_id) :=
  findE (SchedulingInfo_env M tm jenv renv tenv lenv) j.

(* for a cluster *)
Definition SchedulingInfoCL_env (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (l: clus_id) :
  JEnv (list ReqInfo * list LockInfo * list core_id) :=
  let fenv := SortedFEnvCL (model_imms M) (integrated_priority M)
                             renv tenv jenv l                    
  in mapEf2 (job_SchedulingInfo M tm jenv renv tenv lenv) fenv.

Definition SchedulingInfoCL_map (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (l: clus_id) (j: job_id) :
  option (list ReqInfo * list LockInfo * list core_id) :=
  findE (SchedulingInfoCL_env M tm jenv renv tenv lenv l) j.

(* whole lot, cluster-wise *)
Definition SchedulingInfoCLG_env (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) :
  JEnv (list ReqInfo * list LockInfo * list core_id) :=
  let ls := SortedClusters (model_imms M) (cluster_priority M) lenv
  in concat (map (SchedulingInfoCL_env M tm jenv renv tenv lenv) ls).

Definition SchedulingInfoCLG_map (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (j: job_id) :
  option (list ReqInfo * list LockInfo * list core_id) :=
  findE (SchedulingInfoCLG_env M tm jenv renv tenv lenv) j.


(**************************************************************************)






Definition job_SchedInfo_S (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (cenv: Core_env)
           (j: job_id) (fi: FInfo) :
  (list ReqInfo * list core_id * PSort) :=
  let pp := tagged_job_TargetCores M tm jenv renv tenv lenv cenv j (JInf fi)
  in (job_ResDiff_reqs M tm jenv renv j, fst pp, snd pp).

Definition SchedInfo_S_env (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (cenv: Core_env) :
  JEnv (list ReqInfo * list core_id * PSort) :=
  let fenv := SortedFEnv (model_imms M) (integrated_priority M)
                             renv tenv jenv                    
  in mapEf2 (job_SchedInfo_S M tm jenv renv tenv lenv cenv) fenv.

Definition SchedInfo_S_map (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (cenv: Core_env) (j: job_id) :
  option (list ReqInfo * list core_id * PSort) :=
  findE (SchedInfo_S_env M tm jenv renv tenv lenv cenv) j.

(* for a cluster *)
Definition SchedInfoCL_S_env (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (cenv: Core_env)
           (l: clus_id) :
  JEnv (list ReqInfo * list core_id * PSort) :=
  let fenv := SortedFEnvCL (model_imms M) (integrated_priority M)
                             renv tenv jenv l                    
  in mapEf2 (job_SchedInfo_S M tm jenv renv tenv lenv cenv) fenv.

Definition SchedInfoCL_S_map (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (cenv: Core_env)
           (l: clus_id) (j: job_id) :
  option (list ReqInfo * list core_id * PSort) :=
  findE (SchedInfoCL_S_env M tm jenv renv tenv lenv cenv l) j.

(* whole lot, cluster-wise *)
Definition SchedInfoCLG_S_env (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (cenv: Core_env) :
  JEnv (list ReqInfo * list core_id * PSort) :=
  let ls := SortedClusters (model_imms M) (cluster_priority M) lenv
  in concat (map (SchedInfoCL_S_env M tm jenv renv tenv lenv cenv) ls).

Definition SchedInfoCLG_S_map (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (cenv: Core_env)
           (j: job_id) :
  option (list ReqInfo * list core_id * PSort) :=
  findE (SchedInfoCLG_S_env M tm jenv renv tenv lenv cenv) j.

(*********************************************************************)
(*********************************************************************)
(*********************************************************************)
(********** NOT USEFUL ***********************************)

Definition job_ActivePrior (M: Model) (renv: Res_envs) 
           (x: job_id) (fi: FInfo) : (nat * nat) :=
   GenPrior (integrated_priority M) renv x fi.

Definition job_SchedulingInfo' (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (j: job_id) (fi: FInfo) :
  (list ReqInfo * list LockInfo * list core_id * (nat * nat)) :=
  (job_ResDiff M tm jenv renv j,
   job_TargetCores M tm jenv renv tenv lenv j (JInf fi),
   job_ActivePrior M renv j fi).

Definition SchedulingInfo_env' (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) :
  JEnv (list ReqInfo * list LockInfo * list core_id * (nat * nat)) :=
  let fenv := mk_FEnv (model_imms M) tenv jenv
  in mapEf2 (job_SchedulingInfo' M tm jenv renv tenv lenv) fenv.                    
Definition SchedulingInfo_map' (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs) (j: job_id) :
  option (list ReqInfo * list LockInfo * list core_id * (nat * nat)) :=
  findE (SchedulingInfo_env' M tm jenv renv tenv lenv) j.



(*********************************************************************)
(*** SUPERSEDED, NOT USED *******************************)

(* NOT USED !!!!!!!!!
   if the job is spin-blocked (b=false), its reqs are not going to be
   satisfied even if the job stays on core. (we assume the spin-based
   lock requests have already been deleted) *)
Definition cond_delete_reqs (b: bool) (ls renv: list ReqInfo) :
  list ReqInfo := if b then delete_reqs_eq renv ls else renv. 

(* NOT USED !!!!!!!!!!
   if the job is spin-blocked (b=false), its locks are going to remain
   unchanged. (we assume the spin-locks have already been added) *)
Definition cond_compatible_locks_union (b: bool) (ls1 ls2: list LockInfo) :
  option (list LockInfo) :=
  if b then compatible_locks_union ls1 ls2 else Some ls1.

(*
Definition cond_opt_sched_output {A R L C} (b: bool) (xc: option C)
           (xs: list A) (rs0 rs1: R) (ls0: L) (cs0: C)
           (ls: option L) (cs: option C) (y: A) :
  (list A * (R * L * C)) :=
  match (xc, b, ls, cs) with
  | (_, _, Some ls1, Some cs1) => (y :: xs, (rs1, ls1, cs1))
  | (false, None, Some cs1) => (y :: xs, (rs0, ls0, cs1))          
  | (_, _) => (xs, (rs0, ls0, cs0))
  end.              
*)

Definition mk_allpathsK0 {J R L C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L)
         (CCf: C -> option (list C) -> option (list C))
         (cs0: list C) 
         (zs: list (list (J * C) * option (list C) * list L))
         (w: (J * list C * list R)) :
  list (list (J * C) * option (list C) * list L) :=
  match zs with
  | nil =>
    match w with
    | (j, cs, rs) =>
      let ls := map R2L rs (* the locks for j *)  
      in map (fun c => ([(j, c)], CCf c (Some cs0), ls)) cs end
   (* ** *)      
   | y :: ys =>            
     match (y, w) with
     | (asgs, fcs, lks, (j, cs, rs)) =>
       let ls := map R2L rs ++ lks (* the locks so far *)  
       in map (fun c => ((j, c) :: asgs, CCf c fcs, ls)) cs end
   end.    

Definition mk_allpathsK1 {J R L C}
         (R2L: R -> L)
         (LLf: list L -> option (list L) -> option (list L))
         (CCf: C -> option (list C) -> option (list C))
         (cs0: list C) 
         (zs: list (list (J * C) * option (list C) * option (list L)))
         (w: (J * list C * list R)) :
  list (list (J * C) * option (list C) * option (list L)) :=
  match zs with
  | nil =>
    match w with
    | (j, cs, rs) =>
      let ls := map R2L rs 
      in map (fun c => ([(j, c)], CCf c (Some cs0), Some ls)) cs end
   (* ** *)      
   | y :: ys =>            
     match (y, w) with
     | (asgs, Some fcs, Some lks, (j, cs, rs)) =>
       let ls := map R2L rs ++ lks (* the locks so far *)  
       in map (fun c => ((j, c) :: asgs, CCf c (Some fcs), Some ls)) cs
     | _ => zs    
     end
   end.    

Definition mk_allpathsK2 {J R L C}
         (R2L: R -> L)
         (LLf: list L -> list L -> option (list L))
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (ls0: list L)
         (zs: list (list (J * C) * option (list C) * option (list L)))
         (w: (J * list C * list R)) :
  list (list (J * C) * option (list C) * option (list L)) :=
  match zs with
  | nil =>
    match w with
    | (j, cs, rs) =>
      let ls := LLf ls0 (map R2L rs)  
      in map (fun c => ([(j, c)], CCf c cs0, ls)) cs end
   (* ** *)      
   | y :: ys =>            
     match (y, w) with
     | (asgs, Some fcs, Some lks, (j, cs, rs)) =>
       let ls := LLf lks (map R2L rs) (* the locks so far *)  
       in map (fun c => ((j, c) :: asgs, CCf c fcs, ls)) cs
     | _ => zs    
     end
   end.    

Definition mk_allpathsK2L {J R L C}
         (R2L: R -> L)
         (LLf: list L -> list L -> option (list L))
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (ls0: list L)
         (ws: list (J * list C * list R)) :
  list (list (J * C) * option (list C) * option (list L)) :=
  fold_left (mk_allpathsK2 R2L LLf CCf cs0 ls0) ws nil. 


Definition mk_allpathsK3 {J R L C}
         (R2L: R -> L)
         (RRf: list R -> list R -> list R)  
         (LLf: list L -> list L -> option (list L))
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (zs: list (list (J * C) * option (list C) *
                    option (list L) * list R))
         (w: (J * list C * list R)) :
  list (list (J * C) * option (list C) * option (list L) * list R) :=
  match zs with
  | nil =>
    match w with
    | (j, cs, rs) =>
      let ls := LLf ls0 (map R2L rs)  
      in map (fun c => ([(j, c)], CCf c cs0, ls, RRf rs0 rs)) cs end
   (* ** *)      
   | y :: ys =>            
     match (y, w) with
     | (asgs, Some fcs, Some lks, rqs, (j, cs, rs)) =>
       let ls := LLf lks (map R2L rs) (* the locks so far *)  
       in map (fun c => ((j, c) :: asgs, CCf c fcs, ls, RRf rqs rs)) cs
     | _ => zs    
     end
   end.    

Definition mk_allpathsK3L {J R L C}
         (R2L: R -> L)
         (RRf: list R -> list R -> list R)  
         (LLf: list L -> list L -> option (list L))
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (ws: list (J * list C * list R)) :
  list (list (J * C) * option (list C) * option (list L) * list R) :=
  fold_left (mk_allpathsK3 R2L RRf LLf CCf cs0 rs0 ls0) ws nil. 


Definition mk_allpathsK4 {J R L C}
         (R2L: R -> L)
         (RRf: list R -> list R -> list R)  
         (LLf: list L -> list L -> option (list L))
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (zs: list (list (C * J) * (list R *
                    option (list L) * option (list C))))
         (w: (J * (list R * list C))) :
  list (list (C * J) * (list R * option (list L) * option (list C))) :=
  match zs with
  | nil =>
    match w with
    | (j, (rs, cs)) =>
      let ls := LLf ls0 (map R2L rs)  
      in map (fun c => ([(c, j)], (RRf rs0 rs, ls, CCf c cs0))) cs end
   (* ** *)      
   | y :: ys =>            
     match (y, w) with
     | (asgs, (rqs, Some lks, Some fcs), (j, (rs, cs))) =>
       let ls := LLf lks (map R2L rs) (* the locks so far *)  
       in map (fun c => ((c, j) :: asgs, (RRf rqs rs, ls, CCf c fcs))) cs
     | _ => zs    
     end
   end.    

Definition mk_allpathsK4L {J R L C}
         (R2L: R -> L)
         (RRf: list R -> list R -> list R)  
         (LLf: list L -> list L -> option (list L))
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (ws: list (J * (list R * list C))) :
  list (list (C * J) * (list R * option (list L) * option (list C))) :=
  fold_left (mk_allpathsK4 R2L RRf LLf CCf cs0 rs0 ls0) ws nil. 

Definition mk_instant_schedules (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs) 
           (tenv: Task_env) (lenv: Clus_envs) (cenv: Core_env)
  : list (CEnv job_id * (list ReqInfo *
          option (list LockInfo) * option (list core_id))) :=
  @mk_allpathsK4L job_id _ _ _
               (new_req2lock M tm jenv renv)
               delete_reqs_eq
               compatible_locks_union
               properly_remove_core
               (preemptible_cores (model_imms M) tm renv jenv tenv cenv)
               (RE_reqs renv)
               (RE_locks renv)
               (SchedInfoCLG_env M tm jenv renv tenv lenv).

Definition apply_det_policy (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs) 
           (tenv: Task_env) (lenv: Clus_envs) (cenv: Core_env)
  : option (CEnv job_id * (list ReqInfo *
          option (list LockInfo) * option (list core_id))) :=
  let fs := mk_instant_schedules M tm jenv renv tenv lenv cenv
  in let ls := map fst fs                               
  in let x := model_det_pol M jenv ls
  in let d := match fs with
                   | nil => None | v :: _ => Some v end   
  in match x with
     | Some y => if InList ls y then findE2 fs y else d
                   
     | _ => d end.                

(**********************************************************)

(* B is boolean *)
Definition mk_allpathsK5 {J B R L C}
         (R2L: R -> L)
         (RRf: B -> list R -> list R -> list R)  
         (LLf: B -> list L -> list L -> option (list L))
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (zs: list (list (C * J) * (list R * list L * list C)))
         (w: (J * (list R * list C * B))) :
  list (list (C * J) * (list R * list L * list C)) :=
  unoptL 
  match zs with
  | nil =>
    match w with
    | (j, (rs, cs, b)) =>
      let ls := LLf b ls0 (map R2L rs)
      in map (fun c => (opt_sched_output
                          ([(c, j)], (RRf b rs0 rs, ls, CCf c cs0)))) cs end
   (* ** *)      
   | y :: ys =>            
     match (y, w) with
     | (asgs, (rqs, lks, fcs), (j, (rs, cs, b))) =>
       let ls := LLf b lks (map R2L rs) (* the locks so far *)  
       in map (fun c => (opt_sched_output
                    ((c, j) :: asgs, (RRf b rqs rs, ls, CCf c fcs)))) cs    
     end
   end.    

Definition mk_allpathsK5L {J B R L C}
         (R2L: R -> L)
         (RRf: B -> list R -> list R -> list R)  
         (LLf: B -> list L -> list L -> option (list L))
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (ws: list (J * (list R * list C * B))) :
  list (list (C * J) * (list R * list L * list C)) :=
  fold_left (mk_allpathsK5 R2L RRf LLf CCf cs0 rs0 ls0) ws nil. 


(************************************************************)
(*  NOT GOOD, just for the comments.
 
Asgnm_info = CompSet = ResDiff; CoreSet *)
Definition job_all_info (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_env) (lenv: Clus_envs)
           (j: job_id) (ji: Job_info) :
  (list ReqInfo * list LockInfo * list core_id) :=
  let IM := model_imms M
  in let LL := model_lock_protocol M                    
  in let AP := section_affinity_policy LL tm jenv renv IM
    (* OK. needs to be computed, as the lock is being created.  
       it cannot depend on the existing locks, because it would make
       the creation depend on the granting process, which is
       undesirable  *)
  in let BP := section_budget_policy LL tm jenv renv IM
    (* OK. needs also to be computed, once and for all. Again, it
    should not depend on locks *) 
  in let LP := section_sched_policy LL renv IM
    (* analogous to BP *)                                      
  in let t := TM_time tm
  in let ls := RE_locks renv
  in let AF := current_affinity ls j  (* this is wrong, it comes from
  ls, which means the old locks (up to the processing of unconditional
  requests) *)
                        
  in let pp := compute_conditional_reqs_full AP BP LP t renv j
    (* here it computes the new locks *)                                          
  in let cs := job_runnable_on_cores IM AF tenv lenv jenv j
    (* this should be computed from the new locks too. it should not depend 
    on other jobs locks. *)                                      

  in (pp, cs).



(**********************************************************************)
(******************* USELESS **************************)

(* here cs0 rs0 ls0 are for the PREVIOUS assignment. the result is an
   optional assignment of a core to a job *)
Definition schedule_job_aux_opt_WRONG1 {J B R L C} {X1: BDT J} {X2: BDT C} 
         (R2L: (* new_req2lock *)
              R -> L)
         (LLf: (* compatible_locks_union1 *) 
               list L -> list L -> list L -> J -> (list L + J)) 
         (RRf: (* delete_reqs_eq *) 
               list R -> list R -> list R) 
         (CCf: (* properly_remove_core *)
            C -> list C -> option (list C))
         (BBf: (* inst_is_not_spinning *)
            B -> bool)
         (* NP core allocations *)
         (nps: list (J * C))
         (* old locks *)
         (ls000: list L)
         (* job to be scheduled *)
         (w: (J * (list R * list C * B)))
         (* core to allocate *)
         (c: C)         
         (* unassigned cores so far *)
         (cs0: list C)
         (* unsatisfied requests so far *)
         (rs0: list R)
         (* locks (already) assigned so far (in current activation) *)
         (ls0: list L) :
         (* P core allocations so far *)
(*         (asgs: list (C * J)) : *)
   option ((C * J) * (list R * list L * list C)) :=
  (* rs are the job w reqs, ls the corresponding locks *)
  match w with
  | (j, (rs, cs, b)) =>
       (* new locks requested by j *)   
       let ls := map R2L rs
       in let FF :=
           match (LLf ls ls000 ls0 j) with
              (* reqs satisfied *)    
           | inl ls1 => (RRf rs0 rs, ls0 ++ ls1, None)
              (* j blocked by j1 *)            
           | inr j1 => (rs0, ls0, Some j1)  
           end 
       in match FF with
          | (new_rs, new_ls, pbj) =>
            match (InList cs c, findE nps j) with
             (* c not free-available for j, j preemptible *)  
            | (false, None) => None     
             (* c free-available for j, j preemptible *)
            | (true, None) => cond_opt_sched_output3 (BBf b) pbj (CCf c cs0)
                                                     new_rs new_ls (c, j)
            (* c not free-available for j, j NP *)
            | (false, Some c1) => if T_eqb c c1 then 
              cond_opt_sched_output3 false pbj (Some cs0) 
                                     new_rs new_ls (c, j)
                                  else None   
             (* c free-available for j, j NP (impossible, error) *)
            | _ => None
            end
       end end.      
                     

(* here cs0 rs0 ls0 are for the PREVIOUS assignment. the result is an
   optional assignment of a core to a job *)
Definition schedule_job_aux_opt_WRONG {J B R L C} {X1: BDT J} {X2: BDT C} 
         (R2L: (* new_req2lock *)
              R -> L)
         (LLf: (* compatible_locks_union1 *) 
               list L -> list L -> list L -> J -> (list L + J)) 
         (RRf: (* delete_reqs_eq *) 
               list R -> list R -> list R) 
         (CCf: (* properly_remove_core *)
            C -> list C -> option (list C))
         (BBf: (* inst_is_not_spinning *)
            B -> bool)
         (* NP core allocations *)
         (nps: list (J * C))
         (* old locks *)
         (ls000: list L)
         (* job to be scheduled *)
         (w: (J * (list R * list C * B)))
         (* core to allocate *)
         (c: C)         
         (* unassigned cores so far *)
         (cs0: list C)
         (* unsatisfied requests so far *)
         (rs0: list R)
         (* locks (already) assigned so far (in current activation) *)
         (ls0: list L) :
         (* P core allocations so far *)
(*         (asgs: list (C * J)) : *)
   option ((C * J) * (list R * list L * list C)) :=
  (* rs are the job w reqs, ls the corresponding locks *)
  match w with
  | (j, (rs, cs, b)) =>
       (* new locks requested by j *)   
       let ls := map R2L rs
       in let FF :=
           match (LLf ls ls000 ls0 j) with
              (* reqs satisfied *)    
           | inl ls1 => (RRf rs0 rs, ls0 ++ ls1, None)
              (* j blocked by j1 *)            
           | inr j1 => (rs0, ls0, Some j1)  
           end 
       in match (InList cs c) with
             (* c not available for j *)  
          | false => None     
             (* c available for j *)
          | true =>
            match FF with
            | (new_rs, new_ls, pbj) =>               
              match (findE nps j) with
                (* preemptible *)
              | None =>  (* BBf b = false iff all reqs are spin reqs *)
                cond_opt_sched_output3 (BBf b) pbj (CCf c cs0)
                                             new_rs new_ls (c, j) 
                (* non-preemptible *)     
              | Some c1 => (* WRONG!
                              Some ((c1, j), (new_rs, new_ls, cs0)) *)
                (* forces spin-lock behaviour, in case of blocking *)
                cond_opt_sched_output3 false pbj (CCf c cs0)
                                             new_rs new_ls (c, j) 
           end end end end.

*)
(********************************************************************)
(*
Definition TM_time_update' (MM: Model) (M: ModelData) (t: duration) :
  SA State := 
   fun sst => OK _ (TM_time_update MM M t sst).
*)

(*
SchedInfoCLG_env (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
           (tenv: Task_envs) (lenv: Clus_envs) :
  JEnv (list ReqInfo * list core_id)


new_req2lock (M: Model)  
           (tm: TimeMod) (jenv: Job_envs) (renv: Res_envs)
  (ri: ReqInfo) : LockInfo :=
    
           
         (R2L: R -> L)
         (RRf: list R -> list R -> list R)  
         (LLf: list L -> list L -> option (list L))
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (ws: list (J * list C * list R)) :
  list (list (J * C) * option (list C) * option (list L) * list R) :=

*)

(*
Definition mk_allpathsK1 {J R L C}
         (R2L: R -> L)
         (LLf: list L -> option (list L) -> option (list L))
         (CCf: C -> option (list C) -> option (list C))
         (cs0: list C) 
         (zs: list (list (J * C) * option (list C) * option (list L)))
         (w: (J * list C * list R)) :
  list (list (J * C) * option (list C) * option (list L)) :=
  match zs with
  | nil =>
    match w with
    | (j, cs, rs) =>
      let ls := option_Bind rs (fun xs => Some (map R2L xs)) 
      in map (fun c => ([(j, c)], CCf c (Some cs0), ls)) cs end
   (* ** *)      
   | y :: ys =>            
     match (y, w) with
     | (asgs, fcs, lks, (j, cs, rs)) =>
       let ls := map R2L rs ++ lks (* the locks so far *)  
       in map (fun c => ((j, c) :: asgs, CCf c fcs, ls)) cs end
   end.    

Definition mk_allpathsK1 {J R L C}
         (R2L: R -> L)
         (LLf: list L -> option (list L) -> option (list L))
         (CCf: C -> option (list C) -> option (list C))
         (cs0: list C) 
         (zs: list (list (J * C) * option (list C) * option (list L)))
         (w: (J * list C * list R)) :
  list (list (J * C) * option (list C) * option (list L)) :=
  match zs with
  | nil =>
    match w with
    | (j, cs, rs) =>
      let ls := map R2L rs 
      in map (fun c => ([(j, c)], CCf c (Some cs0), Some ls)) cs end
   (* ** *)      
   | y :: ys =>            
     match (y, w) with
     | (asgs, Some fcs, Some lks, (j, cs, rs)) =>
       let ls := map R2L rs ++ lks (* the locks so far *)  
       in map (fun c => ((j, c) :: asgs, CCf c (Some fcs), Some ls)) cs
     | _ => zs    
     end
   end.    


Definition mk_allpathsK2 {J R L C}
         (R2L: R -> L)
         (LLf: list L -> option (list L) -> option (list L))
         (CCf: C -> option (list C) -> option (list C))
         (cs0: list C) 
         (zs: list (list (J * C) * option (list C) * option (list L)))
         (w: (J * list C * list R)) :
  list (list (J * C) * option (list C) * option (list L)) :=
  match zs with
  | nil =>
    match w with
    | (j, cs, rs) =>
      let ls := option_Bind rs (fun xs => Some (map R2L xs)) 
      in map (fun c => ([(j, c)], CCf c cs0, ls)) cs end
   (* ** *)      
   | y :: ys =>            
     match (y, w) with
     | (asgs, fcs, lks, (j, cs, rs)) =>
       let ls := map R2L rs ++ lks (* the locks so far *)  
       in map (fun c => ((j, c) :: asgs, CCf c fcs, ls)) cs end
   end.    


Definition mk_allpathsK0 {J R L C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L)
         (CCf: C -> list C -> list C)
         (cs0: list C)
         (* *)
         (zs: (list (list (option (J * C * list C)) * list L)))
         (w: (J * list C * list R)) : 
  (list (list (option (J * C * list C)) * list L)) :=
  match w with
  | (j, rs, cs) =>
    let ls := map R2L rs (* the locks for j *)
    in let svs := fun ys =>
       fold_leftP (fun cs1 c =>
              option_Bind (CCf c ys) (fun ks => (j, c, ks)) :: cs1) cs 
                               (* the possible assignments of j *)
       in match zs with  
          | nil => (svs cs0, ls)
          | x :: xs =>
            match x with
            | None => zs
            | Some p =>
              match p with             
              | (_, cs2) =>    


Fixpoint mk_allpathsK {J R L C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L)
         (CCf: C -> list C -> list C) 
         (ls: list (J * list R * list C)) :
  (list (list (J * C) * list L * list C)) :=
 match ls with
  | nil => nil
  | pp :: xxs => let frst := mk_allpathsJ xxs
     in match pp with
     | (j, rqs, lks, cs) =>                                                  
      in concat (map (fun y => map (fun k => (j, y) :: k) frst) xs) end.
  
*)

(*
  :=
  match ls with
  | nil => nil
  | pp :: xxs => let frst := mk_allpathsJ xxs
      in let j := fst pp
      in let xs := snd pp                                   
      in concat (map (fun y => map (fun k => (j, y) :: k) frst) xs) end.



(* A = list (list core_id), B = list LockInfo *)
Fixpoint mk_allpaths {A B C}
         (f1: A -> list B -> list B) (f2: A -> list C -> list C)
         (ls: list (list A) * list B * list C) :
  (list (list A) * list B * list C) :=
  

  
  match ls with
  | nil => nil
  | xs :: xxs => let frst := mk_allpaths xxs
                 in concat (map (fun y => map (fun k => y :: k) frst) xs) end.                     
*)

(************************************************************************)
(***********************************************************************)
(************************************************************************)

(*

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
                   (* r is already locked by i (NOTE: currently it
                   never occurs; reentring lock requests are filtered
                   out at arrival) *)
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

Definition buildSchedule_step (TP: TPSpec) (LP: LockProtocol)  
         (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id) (i: job_id)
         (penv: (JEnv * CEnv * REnv)) : RS (JEnv * CEnv * REnv) :=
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
      (* returns penv (the input), in case either i cannot be
         scheduled or it is already running (and can keep doing so
         without migrating), and there is no error *)
      (* STEP 1: try to satisfy the (i,ji) lock requests *)
      in let qq := locks_assign TP LP tenv env renv i ji t 
      (* qq is None iff (i,ji) is blocked - save for errors *)
      in match qq with
        (* there is an error *)
      | Error _ _ => ErrorN   
        (* Never actually arises: (i,ji) is blocked, 
           so it cannot be scheduled *)
      | OK _ None => Ret penv
        (* the lock requests of (i,ji) have been satisfied; job and
           resource environments have been updated *)          
      | OK _ (Some (env2, renv2)) =>
        (* STEP 2: preempts all the strongly blocked; needs to be done, as
           there may be newly blocked jobs. *)
        Bind (preempt_strongly_blocked env2 cenv renv2)  
        (* conservative meta-policy: the job is already executing and
           it is not task-blocked - then it keeps executing *)
          (fun cenv1 => if (andb (executing lenv cenv1 i)
                                 (can_carry_on tenv env2 lenv cenv1 l i))
             then Ret (env2, cenv1, renv2) 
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

(* TODO:

   1: DONE - revise strongly_blocked definition to include
   cannot_continue -> anyway_blocked.
   
   2: DONE - add preempt_anyway_blocked at start, (drop None case out
   of lock_assign: NOT NEEDED), (fix None case handler of core_assign:
   NOT NEEDED). Alternatively: add preempt_anyway_blocked at start of
   the recursive algo. 

   Plus: fix inconsistency in treating reentrant locks, wrt
   strongly_blocked and lock_assign.  *)
  
Definition anyway_blocked (renv: REnv) (lenv: LEnv) (fenv: FEnv)
           (c: core_id) (j: job_id) (ji: Job_info) : bool :=
  orb (strongly_blocked renv ji) (negb (can_run_on lenv fenv j c)). 

Definition preempt_one_X 
           (f: Job_info -> bool)
           (g: job_id -> core_id -> bool)
           (c: core_id) (fenv: FEnv) (cenv: CEnv) : RS CEnv :=
  match (findE cenv c) with
  | None => Ret cenv  
  | Some ci => let mi := ci_job ci in
               match mi with
               | None => Ret cenv
               | Some j => match (findE fenv j) with  
                           | None => ErrorN   
                           | Some ji => if orb (f (JInf ji)) (g j c)
                                        then Ret (preempt_jobE c cenv)
                                        else Ret cenv      
                           end end end.

Definition preempt_all_X 
           (f: Job_info -> bool)
           (g: job_id -> core_id -> bool)
            (fenv: FEnv) (cenv: CEnv) (cs: list core_id) : RS CEnv :=
  let h := (fun y x => preempt_one_X f g y fenv x) in
  fold_rightRS h cenv cs.

(* alternatively: could have been based on 'can_carry_on' *)
Definition preempt_anyway_blocked (fenv: FEnv) (cenv: CEnv)
           (renv: REnv) (lenv: LEnv) : RS CEnv :=
  let cs := map fst cenv
  in preempt_all_X (strongly_blocked renv)
                   (fun x y => negb (can_run_on lenv fenv x y))
                   fenv cenv cs.

Definition L_preempt_anyway_blocked (tenv: TEnv) (lenv: LEnv)
         (penv: (JEnv * CEnv * REnv)) : RS (JEnv * CEnv * REnv) := 
  let env := fst (fst penv)
  in let cenv := snd (fst penv)
  in let renv := snd penv
  in let fenv := mkFEnv tenv env 
     in match (preempt_anyway_blocked fenv cenv renv lenv) with
        | OK _ cenv1 => Ret (env, cenv1, renv)
        | _ => ErrorN end.                    


Definition buildSchedule_full_step (TP: TPSpec) (LP: LockProtocol)  
         (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id) (i: job_id)
         (penv: (JEnv * CEnv * REnv)) : RS (JEnv * CEnv * REnv) :=
   Bind (L_preempt_anyway_blocked tenv lenv penv)
        (buildSchedule_step TP LP tenv lenv t l i).

(*
  let env := fst (fst penv)
    in let cenv := snd (fst penv)
    in let renv := snd penv
    in let fenv := mkFEnv tenv env 
    in Bind (preempt_anyway_blocked fenv cenv renv lenv)
            (fun cenv1 => buildSchedule_step TP LP tenv lenv t l i
                                             (env, cenv1, renv)).            
*)

(* main: builds a schedule for the highest priority jobs in the list
   ls, solving locking and scheduling problems in parallel; performs
   blocked job preemption (to ensure idle cores go first on the next
   round) *)
Fixpoint buildSchedule_2X (TP: TPSpec) (LP: LockProtocol)  
         (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id)
         (ls: list job_id)
     (penv: (JEnv * CEnv * REnv)) :
  RS (JEnv * CEnv * REnv) :=
  (* assumption: ls is ordered by priority *)
  match ls with
    (* no more jobs to be scheduled *)
  | nil => Ret penv (* (env, cenv, renv) *)
    (* next trying to schedule i *)         
  | i :: ws => Bind (buildSchedule_full_step TP LP tenv lenv t l i penv)
                    (buildSchedule_2X TP LP tenv lenv t l ws)
  end.                               

Fixpoint buildSchedule_2 (TP: TPSpec) (LP: LockProtocol)  
         (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id)
         (ls: list job_id)
     (penv: (JEnv * CEnv * REnv)) :
  RS (JEnv * CEnv * REnv) :=
  (* assumption: ls is ordered by priority *)
  match ls with
    (* no more jobs to be scheduled *)
  | nil => Ret penv (* (env, cenv, renv) *)
    (* next trying to schedule i *)         
  | i :: ws => Bind (buildSchedule_step TP LP tenv lenv t l i penv)
                    (buildSchedule_2 TP LP tenv lenv t l ws)
  end.                               

(* alternative main: builds a schedule for the highest priority jobs
   in the list ls, solving locking and scheduling problems in
   parallel; performs blocked job preemption (to ensure idle cores go
   first on the next round) *)
Definition buildSchedule_2_top (TP: TPSpec) (LP: LockProtocol)  
         (tenv: TEnv) (lenv: LEnv) (t: time) (l: cluster_id)
         (ls: list job_id)
     (penv: (JEnv * CEnv * REnv)) :
  RS (JEnv * CEnv * REnv) := 
  Bind (L_preempt_anyway_blocked tenv lenv penv)
       (buildSchedule_2 TP LP tenv lenv t l ls).


*)
