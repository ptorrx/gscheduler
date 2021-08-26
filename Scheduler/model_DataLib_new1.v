Require Import Nat.
Require Import List.
Require Import ListSet. 

Require Import utils_BaseAux.
Require Import utils_EnvAux.
Require Import input_ArrivalData_new1.
Require Import model_DataStruct_new1.
Require Import model_Policies_new1.
(* Require Import model_TRecs. *)

Import ListNotations.


(** TYPE ABBREVIATIONS for environments *)

(* task environment *)
Definition TIEnv : Type := TEnv Task_info.

(* job environment *)
Definition JIEnv : Type := JEnv Job_info.

(*
(* resource environment *)
Definition RIEnv : Type := REnv Res_info.
*)

(* core environment *)
Definition CIEnv : Type := CEnv Core_info.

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


(******************************************************************)

(*** Auxiliary basic functions for environments *)

(* job id list, without duplicates *)
Definition ST_present_jobs IM (sst: @State IM) : list job_id :=
  Keys _ (JE_job (ST_jenv sst)).

(* job id list, without duplicates *)
Definition present_jobs (jenv: Job_envs) : list job_id :=
  Keys _ (JE_job jenv).
(*
  nodupL _ (map fst (JE_job (ST_jenv sst))). *)

Definition present_tasks (IM: ImmS) : list task_id :=
  task_list (ITasks IM).
  
(*  nodupL _ (map fst (TE_task IM)). *)

Definition present_res (IM: ImmS) : list res_id :=
  A_res_list (IArch IM).
  
(*  nodupL _ (map fst (RE_res IM)). *)

Definition present_cores (IM: ImmS) : list core_id :=
  A_core_list (IArch IM).

(*  nodupL _ (map fst (CE_core IM)). *)

Definition present_clusters (IM: ImmS) : list clus_id :=
  A_cluster_list (IArch IM).

(*
  nodupL _ (map fst (LE_cluster IM)). *)


(*
Definition job_id_list (env: JEnv) : list job_id :=
  nodupN (map fst env).
*)

(*** Auxiliary functions for clusters and cores *)
(*
(* return the cores in a given cluster *)
Definition cluster2cores (lenv: LEnv Cluster) (l: clus_id) :
  list core_id :=
  match (findE lenv l) with
  | Some x => cluster_cores x | _ => nil end.

(* return the cores with an affinity in a given cluster *)
Definition affinity2cores (lenv: LEnv Cluster) (l: clus_id)
           (a: aff_id) : list core_id :=
  match (findE lenv l) with
  | Some x => cluster_affinity_cores x a | _ => nil end.
*)

Definition task2affinities (lenv: LEnv (task_id -> list aff_id))
            (t: task_id) (l: clus_id) : list aff_id :=
  match findE lenv l with
  | Some f => f t
  | _ => nil end.                   

Definition task2cores (A: Arch) (lenv: LEnv (task_id -> list aff_id))
           (t: task_id) (l: clus_id) : list core_id :=
  concat (map (fun x => A_location2cores A l x) (task2affinities lenv t l)).


(*
Definition task2affinities (tenv: TEnv (list aff_id))
           (i: task_id) : list aff_id :=
  match findE tenv i with
  | Some bs => bs
  | _ => nil end.                   

Definition task2cores (A: Arch) (tenv: TEnv (list aff_id))
           (i: task_id) : list core_id :=
  match findE tenv i with
  | Some bs => concat (map (A_affinity2cores A) bs)
  | _ => nil end.                   
*)

(*
Definition task2clusters (A: Arch) (tenv: TEnv (list aff_id))
           (i: task_id) : list clus_id :=
  match findE tenv i with
  | Some bs => map (A_affinity2cluster A) bs
  | _ => nil end.                   
*)

Definition TaskAffinities IM (lenv: LEnv (task_id -> list aff_id)) 
  : TEnv (clus_id -> list aff_id) :=
  MapToEnv (task2affinities lenv) (present_tasks IM).

Definition TaskCores IM (A: Arch) (lenv: LEnv (task_id -> list aff_id)) 
  : TEnv (clus_id -> list core_id) :=
  MapToEnv (task2cores A lenv) (present_tasks IM).


(*
Definition TaskAffinities (tenv: TEnv (list aff_id)) 
  : TEnv (list aff_id) :=
  MapToEnv (task2affinities tenv) (map fst tenv).

(*
Definition TaskClusters (A: Arch) (tenv: TEnv (list aff_id)) 
  : TEnv (list clus_id) :=
  MapToEnv (task2clusters A tenv) (map fst tenv).
*)

Definition TaskCores (A: Arch) (tenv: TEnv (list aff_id)) 
  : TEnv (list core_id) :=
  MapToEnv (task2cores A tenv) (map fst tenv).
*)
(*
Definition task_cores (ff: affinity_id -> cluster_id)
           (lenv: LEnv) (ti: Task_info) : list core_id :=
  concat (map (cluster2cores lenv) (map ff (task_affinities ti))).
*)
(*
(* maps tasks to their clusters *)
Definition TaskAffinities (tenv: TEnv) :
  list (task_id * list affinity_id) :=
  mapE task_affinities tenv.

Definition TaskClusters (ff: affinity_id -> cluster_id)
           (tenv: TEnv) : list (task_id * list cluster_id) :=
  mapE (fun x => map ff (task_affinities x)) tenv.

(* maps tasks to their cores *)
Definition TaskCores (ff: affinity_id -> cluster_id)
           (lenv: LEnv) (tenv: TEnv)  :
  list (task_id * list core_id) := mapE (task_cores ff lenv) tenv. 
*)

(***********************************************************************)

Definition Full_info_map IM (tr: Task_envs) (jr: Job_envs) (i: job_id) :
  option FInfo :=
  let jenv := Job_info_map jr
  in let tenv := Task_info_map tr
  in let ti := job_task (ITasks IM) i                             
  in option_Bind (jenv i) (fun x =>
     option_Bind (tenv ti) (fun w =>
     Ret (FI w x))).      
  
Definition Proc_info_map IM (tr: Clus_envs) (jr: Core_envs) (i: core_id) :
  option PInfo :=
  let jenv := Core_info_map jr
  in let lenv := Clus_info_map tr
  in let li := A_core2cluster (IArch IM) i                            
  in option_Bind (jenv i) (fun x =>
     option_Bind (lenv li) (fun w =>
     Ret (PI w x))).      

(* for each core id, combines core info and full info *)
Definition XF_info_map IM (tenv: Task_envs) (jenv: Job_envs) 
                        (cenv: Core_envs) (c: core_id) :
  option (Core_info * option (job_id * FInfo)) :=
  let fimp := Full_info_map IM tenv jenv
  in let cimp := Core_info_map cenv
  in match (cimp c) with
     | Some ci => Some (ci, match (C_job ci) with
                            | Some j => mk_prt_graph fimp j
                            | _ => None (* no executing job *)
                            end)         
     | _ => None (* no core info *)                       
     end.

Definition mk_FEnv IM (tr: Task_envs) (jr: Job_envs) : FEnv := 
  PMapToEnv (Full_info_map IM tr jr) (map fst (JE_job jr)). 

Definition mk_PEnv IM (tr: Clus_envs) (jr: Core_envs) : PEnv := 
  PMapToEnv (Proc_info_map IM tr jr) (present_cores IM). 

Definition mk_XFEnv IM (tenv: Task_envs) (jenv: Job_envs) 
                    (cenv: Core_envs) : XFEnv := 
  PMapToEnv (XF_info_map IM tenv jenv cenv) (present_cores IM). 


(*
(* construct the executing full job environment *)
Definition mkXFEnv (tenv: TEnv) (env: JEnv) (cenv: CEnv) : XFEnv :=
  unoptionL (map (XFull_info tenv env cenv) (map fst cenv)).
*)

(** LOCKING PROTOCOL RELATED auxiliary functions ************************)

(* maps resources to requesting jobs *)
Definition mk_lock_req_queue (jrenv: list ReqInfo) (r: res_id) :
  list job_id :=
  let ls1 := map fst jrenv
  in let ls2 := map snd ls1              
  in findEE2to1 ls2 (Some r).

(*
Definition mk_lock_req_queue (jenv1: JEnv TJob) (jenv3: JREnv ReqInfo)
           (tenv: TEnv Task) : res_id -> list job_id :=
  fun res =>
    let ls := filter (fun x => InList
          (resource_reqs_ji jenv1 jenv3 tenv (fst x)) res) jenv3
    in map fst ls.                 
*)

(* maps jobs to locked resources, with granting time *)
Definition mk_held_locks (jrenv: list LockInfo)
           (j: job_id) : list (res_id * list (sec_id * time)) :=
  let ls1 := map fst jrenv
  in let ls2 := map snd ls1              
  in unoptKeyE (findEE1L ls2 j).

(*
(* maps jobs to locked resources, with granting time *)
Definition mk_held_locks (renv2: REnv (option (job_id * time)))
           (j: job_id) : list (res_id * time) :=
  let ls := unoptE renv2
  in let hs := filter (fun x => let y := snd x in T_eqb j (fst y)) ls
  in map (fun x => (fst x, snd (snd x))) hs.                    
*)


(* maps jobs to the list of other jobs they are blocking *)
Definition mk_concur_jobs (jrenv1: list ReqInfo) (jrenv2: list LockInfo)
           (j: job_id) : list job_id :=
  let hldlcks := map fst (mk_held_locks jrenv2 j)
  in let ls1 := map fst jrenv1
  in let ls2 := map snd ls1                                 
  in let rqs := unoptE (EEnvK1 ls2)
  in nodupL _ (concat (map (v_filter_ks rqs) hldlcks)).
                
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

(** strongly blocked ********************************************)

Definition locked_resources (jrenv: list LockInfo) : list res_id :=
  let ls1 := map fst jrenv
  in let ls2 := map snd ls1                                   
  in nodupL _ (unoptL (map fst (EEnvK2 ls2))).                             

(*
Definition Locked_resources (renv: REnv (option (job_id * time))) :
  list res_id :=
  map fst (filter (fun x => is_some (snd x)) renv).
*)

Definition is_job_request (j: job_id) (r: ReqInfo) : bool :=
  match r with
  | (_, ((j0, _), _), _) => T_eqb j j0 end.

Definition job_requests (jrenv: list ReqInfo) (j: job_id) : list ReqInfo :=
  filter (is_job_request j) jrenv.


Definition is_job_lock (j: job_id) (r: LockInfo) : bool :=
  match r with
  | (_, ((j0, _), _), _) => T_eqb j j0 end.

Definition job_locks (jrenv: list LockInfo) (j: job_id) : list LockInfo :=
  filter (is_job_lock j) jrenv.

(********************************************************************)

Fixpoint compute_new_sched_info_R (* (senv: Sched_envs) (renv: Res_envs) *)
         (tm: TimeMod) (env: Job_envs) (vs: list LockInfo) (j: job_id) :
  option Sched_info :=
  match vs with
  | nil => None
  | w :: ws => match w  with
               | (_, _, (_, _, P)) =>
                 match P with
                 | Some F => F tm env
                 | _ => compute_new_sched_info_R tm env ws j end end end.

Definition compute_new_sched_info (* (senv: Sched_envs) (renv: Res_envs) *)
         (tm: TimeMod) (env: Job_envs) (lks: list LockInfo) (j: job_id) :
  option Sched_info :=
  let vs := job_locks lks j
  in compute_new_sched_info_R tm env vs j.
    

Fixpoint retrieve_new_affinity_R (* (senv: Sched_envs) (renv: Res_envs) *)
    (vs: list LockInfo) (j: job_id) : option aff_id :=
  match vs with
  | nil => None
  | w :: ws => match w  with
               | (_, _, (_, x, _)) => match x with
                                      | Some a => Some a
                                      | _ =>
                                        retrieve_new_affinity_R ws j
                                      end end end.

Definition retrieve_new_affinity (* (senv: Sched_envs) (renv: Res_envs) *)
           (lks: list LockInfo) (j: job_id) : option aff_id :=
  let vs := job_locks lks j
  in retrieve_new_affinity_R vs j.


(***********************************************************************)


(* was: blocked *)
Definition requesting (jrenv: list ReqInfo) (j: job_id) : bool :=
  match (job_requests jrenv j) with nil => false | _ => true end.   
          
(*  let ls1 := map fst jrenv
  in let ls2 := map snd ls1                                   
  in let xs := unoptL (findEE1to2 ls2 j)   
  in match xs with nil => false | _ => true end.                 
*)

(* was: strongly blocked; these jobs are actualy blocked, but may not
be preempted *)
Definition weakly_blocked (jrenv1: list ReqInfo)
           (jrenv2: list LockInfo) (j: job_id) : bool :=
  let ls := locked_resources jrenv2
  in let ls1 := map fst jrenv1
  in let ls2 := map snd ls1                                   
  in let xs := unoptL (findEE1to2 ls2 j)   
(*  in let xs := findEE1to2 jrenv1 j *)
  in let ks := filter (InList ls) xs                        
  in match ks with nil => false | _ => true end.                 

(* XXX blocked and can be preempted: TO THE BLOCK QUEUE
  NOTE: last -> active *)
Definition strongly_blocked (res: Res_envs) (jenv: Job_envs) 
           (j: job_id) : option bool :=
  let jrenv1 := RE_reqs res
  in let jrenv2 := RE_locks res                           
  in match (currentSchedInfo jenv j) with         
     | Some x => match (SJ_blockbeh x) with
                 | Some Spin => Some false   (* remove input option? *) 
                 | _ => Some (weakly_blocked jrenv1 jrenv2 j)
                 end
     | _ => None end.     (* error *)         
       
(* the given task is not task-blocked in the given cluster *)
Definition task_not_blocked_in_location (ci: Clus_info)
           (t: task_id) (a: aff_id) : bool :=
  andb (InList (L_active ci t) a) (match (L_budget ci t) with
                                 | Some 0 => false | _ => true end).

Definition task_blocked_in_location (ci: Clus_info)
           (t: task_id) (a: aff_id) : bool :=
  negb (task_not_blocked_in_location ci t a).

(*
Definition task_blocked_in_cluster (ci: Clus_info)
           (t: task_id) : bool :=
  negb (task_not_blocked_in_cluster ci t).
*)
(*
Definition affinity_ok_for_task (ti: Task_info) (a: aff_id) : bool :=
  InList (T_affinities ti) a.
*)

(* OK: returns the cores in the affinity ONLY IF the affinity is not
blocked *)
Definition abs2_runnable_in_location_cores IM
           (jaff: Job_info -> aff_id)
           (jclus: Job_info -> clus_id)
           (lenv: Clus_envs)
           (j: job_id) (ji: Job_info) : list core_id :=
  let cf := Clus_info_map lenv
  in let l := J_cluster ji
  in let a := J_affinity ji
  in let t := job_task (ITasks IM) j                            
  in match (cf l) with
     | None => nil
     | Some x =>                                          
          if (task_not_blocked_in_location x t a) then 
             A_location2cores (IArch IM) l a else nil end. 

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
          Ret (task_not_blocked_in_location x t a)).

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
  
Definition runnable_on_core IM (* tm: TimeMod *)
           (jaff: Job_info -> aff_id)
           (lenv: Clus_envs)
           (jenv: Job_envs)
           (c: core_id) (j: job_id) : option bool :=
  JEnv_abs_runnable_on_core IM jaff J_cluster lenv jenv c j.

(* XXX: task-blocked, back to the READY QUEUE *)
Definition not_runnable_on_core IM (* tm: TimeMod *)
           (jaff: Job_info -> aff_id)
           (lenv: Clus_envs)
           (jenv: Job_envs)
           (c: core_id) (j: job_id) : option bool :=
  option_Bind (runnable_on_core IM jaff lenv jenv c j) (fun x => Ret x).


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


