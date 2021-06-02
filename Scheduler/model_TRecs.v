Require Import Nat.
Require Import List.
Require Import Equalities.

Require Import Equality.

Require Import utils_BaseAux.
Require Import utils_EnvAux.
Require Import input_ArrivalData.

Import ListNotations.
Import Nat.

(* BASE STRUCTURES *)

(* the type of the lock request info of a job: that is, the request,
   the request time, and received service at request time (unvaried at
   granting time) *) 
Definition ReqInfo : Type := (list ReqMs * (time * duration)).

Definition JEnv : Type -> Type := Env job_id.
Definition TEnv : Type -> Type := Env task_id.
Definition CEnv : Type -> Type := Env core_id.
Definition LEnv : Type -> Type := Env clus_id.
Definition AEnv : Type -> Type := Env aff_id.
Definition SEnv : Type -> Type := Env sec_id.
Definition REnv : Type -> Type := Env res_id.

Record TimeMod : Type := TMM {
(* 1: clock *)
  tmm_SchedTime : instant ;

(* 2: preceeding slice duration *)
  tmm_LastSlice : duration ;

(* 3: next activation *)
  tmm_NextActBound : duration ;                         
}.                             


(********************************************************************)

(* TAGGED RECORDS *)

(* Tag type families *)

(* Record tag type family: maps record tags to a tag type *)
Variant RTag : nat -> Type :=
  clusT  : RTag 0
| coreT  : RTag 0
| resT   : RTag 0
| taskT  : RTag 0
| lockT  : RTag 0
| schedT : RTag 0
| timeT  : RTag 0 
| jobT   : RTag 1
| stateT : RTag 2.

(* 0-field tag type family *) 
Variant FTag0 : RTag 0 -> Type :=
  L0_cluster    : FTag0 clusT
| L0_active     : FTag0 clusT
| L0_budget     : FTag0 clusT 
| C0_cluster    : FTag0 coreT 
| C0_task       : FTag0 coreT 
| C0_job        : FTag0 coreT 
| C0_service    : FTag0 coreT 
| C0_speed      : FTag0 coreT 
| R0_resource   : FTag0 resT 
| R0_locked     : FTag0 resT 
| R0_hist       : FTag0 resT 
| T0_task       : FTag0 taskT  
| T0_affinities : FTag0 taskT  
| T0_priority   : FTag0 taskT  
| T0_budget     : FTag0 taskT  
| LK0_reqs      : FTag0 lockT 
| LK0_held      : FTag0 lockT 
| LK0_concur    : FTag0 lockT 
| LK0_req_hist  : FTag0 lockT 
| SJ0_core      : FTag0 schedT 
| SJ0_affinity  : FTag0 schedT 
| SJ0_cluster   : FTag0 schedT 
| SJ0_priority  : FTag0 schedT 
| SJ0_budget    : FTag0 schedT 
| TM0_last      : FTag0 timeT   
| TM0_budget    : FTag0 timeT  
| TM0_service   : FTag0 timeT.

(* 1-field tag type family (job info fields) *) 
Variant FTag1 : RTag 1 -> Type :=
  J1_job       : FTag1 jobT  
| J1_sched     : FTag1 jobT  
| J1_lock      : FTag1 jobT  
| J1_time      : FTag1 jobT  
| J1_csec      : FTag1 jobT.  

(* 2-field tag type family (state fields) *)
Variant FTag2 : RTag 2 -> Type :=
  ST2_t   : FTag2 stateT  
| ST2_j   : FTag2 stateT  
| ST2_c   : FTag2 stateT  
| ST2_l   : FTag2 stateT  
| ST2_r   : FTag2 stateT  
| ST2_tm  : FTag2 stateT.

(**************************************************************)

(* Decidable equality and Boolean for tags *)

(* Decidable Boolean equality for record tags *)
Definition RTag_eqb (n: nat) (x y: RTag n) : bool :=
  match (x, y) with
  | (clusT, clusT) => true
  | (coreT, coreT) => true
  | (resT, resT) => true
  | (taskT, taskT) => true
  | (lockT, lockT) => true
  | (schedT, schedT) => true
  | (timeT, timeT) => true
  | (jobT, jobT) => true
  | (stateT, stateT) => true
  | _ => false
  end.   

Lemma RTag_eq_dec (n: nat) : forall (x y: RTag n), {x = y} + {x <> y}.
  destruct x;
  dependent destruction y; intuition; try (right; congruence).
Qed.

Lemma RTag_eqb_eq (n: nat) : forall x y,
    RTag_eqb n x y = true <-> @Logic.eq (RTag n) x y.
  destruct x;
  dependent destruction y; intuition; eauto ; (try congruence).
Qed.  

Instance RTag_BDT (n: nat) : BDT (RTag n).
  econstructor.
  eapply RTag_eq_dec; eauto.
  eapply RTag_eqb_eq; eauto.
Qed.

(* Decidable Boolean equality for 0-field tags *)
Definition FTag0_eqb (r: RTag 0) (x y: FTag0 r) : bool :=
  match (x, y) with
  | (L0_cluster, L0_cluster)    => true
  | (L0_active, L0_active)     => true                   
  | (L0_budget, L0_budget)     => true 
  | (C0_cluster, C0_cluster)    => true 
  | (C0_task, C0_task)       => true 
  | (C0_job, C0_job)        => true
  | (C0_service, C0_service)    => true 
  | (C0_speed, C0_speed)      => true 
  | (R0_resource, R0_resource)   => true
  | (R0_locked, R0_locked)     => true
  | (R0_hist, R0_hist)       => true 
  | (T0_task, T0_task)       => true 
  | (T0_affinities, T0_affinities) => true 
  | (T0_priority, T0_priority)   => true 
  | (T0_budget, T0_budget)     => true 
  | (LK0_reqs, LK0_reqs) => true
  | (LK0_held, LK0_held) => true
  | (LK0_concur, LK0_concur) => true
  | (LK0_req_hist, LK0_req_hist) => true
  | (SJ0_core, SJ0_core) => true
  | (SJ0_affinity, SJ0_affinity) => true
  | (SJ0_cluster, SJ0_cluster) => true
  | (SJ0_priority, SJ0_priority) => true
  | (SJ0_budget, SJ0_budget) => true
  | (TM0_last, TM0_last) => true
  | (TM0_budget, TM0_budget ) => true
  | (TM0_service, TM0_service) => true
  | _ => false
  end.   

Lemma FTag0_eq_dec (r: RTag 0) : forall (x y: FTag0 r), {x = y} + {x <> y}.
  destruct x;
  dependent destruction y; intuition; try (right; congruence).
Qed.

Lemma FTag0_eqb_eq (r: RTag 0) : forall x y,
    FTag0_eqb r x y = true <-> @Logic.eq (FTag0 r) x y.
  destruct x;
  dependent destruction y; intuition; eauto ; (try congruence).
Qed.  

Instance FTag0_BDT (r: RTag 0) : BDT (FTag0 r).
  econstructor.
  eapply FTag0_eq_dec; eauto.
  eapply FTag0_eqb_eq; eauto.
Qed.

(* Decidable Boolean equality for 1-field tags *)
Definition FTag1_eqb (r: RTag 1) (x y: FTag1 r) : bool :=
  match (x, y) with
  | (J1_job, J1_job)     => true
  | (J1_sched, J1_sched) => true                   
  | (J1_lock, J1_lock)   => true 
  | (J1_time, J1_time)   => true        
  | (J1_csec, J1_csec)   => true
  | _ => false
  end.       

Lemma FTag1_eq_dec (r: RTag 1) : forall (x y: FTag1 r), {x = y} + {x <> y}.
  destruct x;
  dependent destruction y; intuition; try (right; congruence).
Qed.

Lemma FTag1_eqb_eq (r: RTag 1) : forall x y,
    FTag1_eqb r x y = true <-> @Logic.eq (FTag1 r) x y.
  destruct x;
  dependent destruction y; intuition; eauto ; (try congruence).
Qed.  

Instance FTag1_BDT (r: RTag 1) : BDT (FTag1 r).
  econstructor.
  eapply FTag1_eq_dec; eauto.
  eapply FTag1_eqb_eq; eauto.
Qed.

(* Decidable Boolean equality for 2-field tags *)
Definition FTag2_eqb (r: RTag 2) (x y: FTag2 r) : bool :=
  match (x, y) with
  | (ST2_t, ST2_t)     => true
  | (ST2_j, ST2_j)     => true
  | (ST2_c, ST2_c)     => true
  | (ST2_l, ST2_l)     => true
  | (ST2_r, ST2_r)     => true
  | (ST2_tm, ST2_tm)     => true
  | _ => false
  end.       

Lemma FTag2_eq_dec (r: RTag 2) : forall (x y: FTag2 r), {x = y} + {x <> y}.
  destruct x;
  dependent destruction y; intuition; try (right; congruence).
Qed.

Lemma FTag2_eqb_eq (r: RTag 2) : forall x y,
    FTag2_eqb r x y = true <-> @Logic.eq (FTag2 r) x y.
  destruct x;
  dependent destruction y; intuition; eauto ; (try congruence).
Qed.  

Instance FTag2_BDT (r: RTag 2) : BDT (FTag2 r).
  econstructor.
  eapply FTag2_eq_dec; eauto.
  eapply FTag2_eqb_eq; eauto.
Qed.

(**************************************************************)

(* Tagged field types *)

(* explicit type definition: expose the field tag *)
Inductive HField (TT: Type) (F: TT -> Type) (c: TT) : Type :=
  HFLD (x: F c).

(* generic update function for an explictly tagged field 
   (in proof mode) *)
Definition update_HField' (TT: Type) (X: BDT TT) (F: TT -> Type)
           (c0: TT) (f: F c0 -> F c0) 
           (c1: TT) (v: HField TT F c1) : HField TT F c1.
  destruct v.
  destruct X.
  specialize (T_eq_dec c0 c1).
  destruct T_eq_dec.
  rewrite <- e in x.
  rewrite <- e.
  exact (HFLD _ _ _ (f x)).
  exact (HFLD _ _ _ x).
Defined.  
  
(* generic update function for an explictly tagged field 
   (as a proof term) *)
Definition update_HField (TT: Type) (X: BDT TT) (F: TT -> Type)
           (c0: TT) (f: F c0 -> F c0) 
           (c1: TT) (v: HField TT F c1) : HField TT F c1 :=
 match v with
 | HFLD _ _ _ x =>
   match (T_eq_dec c0 c1) with
   | left e =>
     let x0 := eq_rect_r (fun c2 : TT => F c2) x e  (* turns x to c0 *)
     in eq_rect c0 (fun c2 : TT => HField TT F c2)  (* turns _ to c1 *)
                (HFLD TT F c0 (f x0)) c1 e          
   | right _ => HFLD TT F c1 x end
 end.

(* generic monadic update function for an explictly tagged field (in
   proof mode) *)
Definition update_MField' {M: Type -> Type} (K: Monad M)
           (TT: Type) (X: BDT TT) (F: TT -> Type)
           (c0: TT) (f: F c0 -> M (F c0)) 
           (c1: TT) (v: HField TT F c1) : M (HField TT F c1).
  destruct v.
  destruct X.
  destruct K.
  specialize (T_eq_dec c0 c1).
  destruct T_eq_dec.
  
  rewrite <- e in x.
  rewrite <- e.
  exact (Bind _ _ (f x) (fun y => Ret _ (HFLD _ _ _ y))).
  exact (Ret _ (HFLD _ _ _ x)). 
Defined.  
  
(* generic monadic update function for an explictly tagged field (as a
   proof term) *)
Definition update_MField {M: Type -> Type} (K: Monad M)
           (TT: Type) (X: BDT TT) (F: TT -> Type)
           (c0: TT) (f: F c0 -> M (F c0)) 
           (c1: TT) (v: HField TT F c1) : M (HField TT F c1) :=
 match v with
 | HFLD _ _ _ x =>
   match (T_eq_dec c0 c1) with
   | left e =>
     let x0 := eq_rect_r (fun c2 : TT => F c2) x e  (* turns x to c0 *)
     in eq_rect c0 (fun c2 : TT => M (HField TT F c2))  (* turns _ to c1 *)
                (Bind (f x0) (fun y : F c0 => Ret (HFLD TT F c0 y)))    
                c1 e          
   | right _ => Ret (HFLD TT F c1 x) end
 end.


(**************************************************************)

(* 0-field tag type map: maps 0-field tags to types (the corresponding
   concrete field type) *)
Definition FTag0_map (r: RTag 0) (x: FTag0 r) : Type :=
  match x with 
  | L0_cluster    => LEnv Cluster
  | L0_active     => LEnv (list task_id)                  
  | L0_budget     => LEnv (option duration)
  | C0_cluster    => CEnv clus_id
  | C0_task       => CEnv (option task_id)
  | C0_job        => CEnv (option job_id)
  | C0_service    => CEnv duration
  | C0_speed      => CEnv nat
  | R0_resource   => REnv Resource
  | R0_locked     => REnv (list (job_id * time))
  | R0_hist       => REnv (list (NotMs * duration))
  | T0_task       => TEnv Task
  | T0_affinities => TEnv (list aff_id) 
  | T0_priority   => TEnv (clus_id -> option nat)
  | T0_budget     => TEnv (clus_id -> option duration)
  | LK0_reqs      => JEnv (option ReqInfo)
  | LK0_held      => JEnv (list res_id * time)
  | LK0_concur    => JEnv (list job_id)
  | LK0_req_hist  => JEnv (list ReqInfo)
  | SJ0_core      => JEnv (option core_id)
  | SJ0_affinity  => JEnv aff_id
  | SJ0_cluster   => JEnv clus_id
  | SJ0_priority  => JEnv (option nat)
  | SJ0_budget    => JEnv (option duration)
  | TM0_last      => JEnv (option instant)  
  | TM0_budget    => JEnv (option duration)
  | TM0_service   => JEnv duration end.


(*******************************************************************)

(* 0-field explicitly tagged records *) 

Definition HField0 (r: RTag 0) := HField (FTag0 r) (FTag0_map r).

Record Clus_HRec := L_HR {
  L_cluster_hf    : HField0 clusT L0_cluster ;
  L_active_hf     : HField0 clusT L0_active ;
  L_budget_hf     : HField0 clusT L0_budget ;
}.

Record Core_HRec := C_HR {
  C_cluster_hf    : HField0 coreT C0_cluster ;
  C_task_hf       : HField0 coreT C0_task ;
  C_job_hf        : HField0 coreT C0_job ;
  C_service_hf    : HField0 coreT C0_service ;
  C_speed_hf      : HField0 coreT C0_speed ;
}.

Record Res_HRec := R_HR {
  R_resource_hf   : HField0 resT R0_resource ;
  R_locked_hf     : HField0 resT R0_locked ;
  R_hist_hf       : HField0 resT R0_hist ;
}.                      

Record Task_HRec := T_HR {
  T_task_hf       : HField0 taskT T0_task ; 
  T_affinities_hf : HField0 taskT T0_affinities ;  
  T_priority_hf   : HField0 taskT T0_priority ; 
  T_budget_hf     : HField0 taskT T0_budget ; 
}.                       

Record Lock_HRec := LK_HR {
  LK_reqs_hf     : HField0 lockT LK0_reqs ;
  LK_held_hf     : HField0 lockT LK0_held ;
  LK_concur_hf   : HField0 lockT LK0_concur ;
  LK_req_hist_hf : HField0 lockT LK0_req_hist ;                       
}.                       

Record Sched_HRec := SJ_HR {
  SJ_core_hf      : HField0 schedT SJ0_core ;
  SJ_affinity_hf  : HField0 schedT SJ0_affinity ;
  SJ_cluster_hf   : HField0 schedT SJ0_cluster ;
  SJ_priority_hf  : HField0 schedT SJ0_priority ;
  SJ_budget_hf    : HField0 schedT SJ0_budget ;

}.         

Record Time_HRec := TM_HR {
  TM_last_hf      : HField0 timeT TM0_last ;   
  TM_budget_hf    : HField0 timeT TM0_budget ; 
  TM_service_hf   : HField0 timeT TM0_service ;
}.   

(**************************************************************)

(* 1-field tag type map (explicit): 
   maps 1-field tags to types (the corresponding concrete field type) *)
Definition FTag1_map (r: RTag 1) (x: FTag1 r) : Type :=
  match x with 
  | J1_job   => JEnv (Job * instant)  
  | J1_sched => Sched_HRec 
  | J1_lock  => Lock_HRec   
  | J1_time  => Time_HRec   
  | J1_csec  => Sched_HRec 
end.

(*******************************************************************)

(* 1-field explicitly tagged records *) 
Definition HField1 (r: RTag 1) := HField (FTag1 r) (FTag1_map r).

Record Job_HRec := J_HR {
  J_job_hf       : HField1 jobT J1_job ; 
  J_sched_hf     : HField1 jobT J1_sched ; 
  J_lock_hf      : HField1 jobT J1_lock ; 
  J_time_hf      : HField1 jobT J1_time ; 
  J_csec_hf      : HField1 jobT J1_csec ; 
}.

(**************************************************************)

(* 2-field tag type map: maps 2-field tags to types (the corresponding
   concrete field type) *)
Definition FTag2_map (r: RTag 2) (x: FTag2 r) : Type :=
  match x with 
  | ST2_t   => Task_HRec 
  | ST2_j   => Job_HRec  
  | ST2_c   => Core_HRec 
  | ST2_l   => Clus_HRec  
  | ST2_r   => Res_HRec   
  | ST2_tm  => TimeMod
end.

(*******************************************************************)

(* 2-field explicitly tagged records *) 
Definition HField2 (r: RTag 2) := HField (FTag2 r) (FTag2_map r).

Record State_HRec := ST_HR {
  ST_t_hf   : HField2 stateT ST2_t ;  
  ST_j_hf   : HField2 stateT ST2_j ; 
  ST_c_hf   : HField2 stateT ST2_c ; 
  ST_l_hf   : HField2 stateT ST2_l ;  
  ST_r_hf   : HField2 stateT ST2_r ;  
  ST_tm_hf  : HField2 stateT ST2_tm ;
}.

(*******************************************************************)

(* Generic 0-field transformation (explicit) *)
Definition update_HField0 (r: RTag 0) :
  forall (x0: FTag0 r) (f: FTag0_map r x0 -> FTag0_map r x0) 
         (x1: FTag0 r) (v: HField0 r x1), HField0 r x1 :=
  update_HField (FTag0 r) (FTag0_BDT r) (FTag0_map r).

(* Generic cluster record transformation (explicit) *)
Definition Clus_HTrafo (x0: FTag0 clusT)
           (f: FTag0_map clusT x0 -> FTag0_map clusT x0)
           (lr: Clus_HRec) : Clus_HRec :=
  let f1 := update_HField0 clusT x0 f 
  in match lr with
     | L_HR x1 x2 x3 =>
          L_HR (f1 L0_cluster x1) (f1 L0_active x2) (f1 L0_budget x3) end.

(* Generic core record transformation (explicit) *)
Definition Core_HTrafo (x0: FTag0 coreT)
           (f: FTag0_map coreT x0 -> FTag0_map coreT x0)
           (lr: Core_HRec) : Core_HRec :=
  let f1 := update_HField0 coreT x0 f 
  in match lr with
     | C_HR x1 x2 x3 x4 x5 =>
       C_HR (f1 C0_cluster x1) (f1 C0_task x2)
            (f1 C0_job x3) (f1 C0_service x4) (f1 C0_speed x5) end.

(* Generic resource record transformation (explicit) *)
Definition Res_HTrafo (x0: FTag0 resT)
           (f: FTag0_map resT x0 -> FTag0_map resT x0)
           (lr: Res_HRec) : Res_HRec :=
  let f1 := update_HField0 resT x0 f 
  in match lr with
     | R_HR x1 x2 x3 =>
          R_HR (f1 R0_resource x1) (f1 R0_locked x2) (f1 R0_hist x3) end.

(* Generic task record transformation (explicit) *)
Definition Task_HTrafo (x0: FTag0 taskT)
           (f: FTag0_map taskT x0 -> FTag0_map taskT x0)
           (lr: Task_HRec) : Task_HRec :=
  let f1 := update_HField0 taskT x0 f 
  in match lr with
     | T_HR x1 x2 x3 x4 =>
       T_HR (f1 T0_task x1) (f1 T0_affinities x2)
            (f1 T0_priority x3) (f1 T0_budget x4) end.

(* Generic lock record transformation (explicit) *)
Definition Lock_HTrafo (x0: FTag0 lockT)
           (f: FTag0_map lockT x0 -> FTag0_map lockT x0)
           (lr: Lock_HRec) : Lock_HRec :=
  let f1 := update_HField0 lockT x0 f 
  in match lr with
     | LK_HR x1 x2 x3 x4 =>
       LK_HR (f1 LK0_reqs x1) (f1 LK0_held x2)
            (f1 LK0_concur x3) (f1 LK0_req_hist x4) end.

(* Generic scheduling info record transformation (explicit) *)
Definition Sched_HTrafo (x0: FTag0 schedT)
           (f: FTag0_map schedT x0 -> FTag0_map schedT x0)
           (lr: Sched_HRec) : Sched_HRec :=
  let f1 := update_HField0 schedT x0 f 
  in match lr with
     | SJ_HR x1 x2 x3 x4 x5 =>
       SJ_HR (f1 SJ0_core x1) (f1 SJ0_affinity x2)
            (f1 SJ0_cluster x3) (f1 SJ0_priority x4) (f1 SJ0_budget x5) end.

(* Generic time record transformation (explicit) *)
Definition Time_HTrafo (x0: FTag0 timeT)
           (f: FTag0_map timeT x0 -> FTag0_map timeT x0)
           (lr: Time_HRec) : Time_HRec :=
  let f1 := update_HField0 timeT x0 f 
  in match lr with
     | TM_HR x1 x2 x3 =>
          TM_HR (f1 TM0_last x1) (f1 TM0_budget x2) (f1 TM0_service x3) end.


(* Generic 1-field transformation (explicit) *)
Definition update_HField1 (r: RTag 1) :
  forall (x0: FTag1 r) (f: FTag1_map r x0 -> FTag1_map r x0) 
         (x1: FTag1 r) (v: HField1 r x1), HField1 r x1 :=
  update_HField (FTag1 r) (FTag1_BDT r) (FTag1_map r).

(* Generic job info record transformation (explicit) *)
Definition Job_HTrafo (x0: FTag1 jobT)
           (f: FTag1_map jobT x0 -> FTag1_map jobT x0)
           (lr: Job_HRec) : Job_HRec :=
  let f1 := update_HField1 jobT x0 f 
  in match lr with
     | J_HR x1 x2 x3 x4 x5 =>
       J_HR (f1 J1_job x1) (f1 J1_sched x2)
            (f1 J1_lock x3) (f1 J1_time x4) (f1 J1_csec x5) end.


(* Generic 2-field transformation (explicit) *)
Definition update_HField2 (r: RTag 2) :
  forall (x0: FTag2 r) (f: FTag2_map r x0 -> FTag2_map r x0) 
         (x1: FTag2 r) (v: HField2 r x1), HField2 r x1 :=
  update_HField (FTag2 r) (FTag2_BDT r) (FTag2_map r).

(* Generic job info record transformation (explicit) *)
Definition State_HTrafo (x0: FTag2 stateT)
           (f: FTag2_map stateT x0 -> FTag2_map stateT x0)
           (lr: State_HRec) : State_HRec :=
  let f1 := update_HField2 stateT x0 f 
  in match lr with
     | ST_HR x1 x2 x3 x4 x5 x6 =>
       ST_HR (f1 ST2_t x1) (f1 ST2_j x2) (f1 ST2_c x3)
             (f1 ST2_l x4) (f1 ST2_r x5) (f1 ST2_tm x6) end.

(********************************************************************)

(* Monadic functions *)

(* Generic 0-field transformation (explicit) *)
Definition update_MField0 {M: Type -> Type} (K: Monad M) (r: RTag 0) :
  forall (x0: FTag0 r) (f: FTag0_map r x0 -> M (FTag0_map r x0)) 
         (x1: FTag0 r) (v: HField0 r x1), M (HField0 r x1) :=
  update_MField K (FTag0 r) (FTag0_BDT r) (FTag0_map r).

(* Generic 1-field transformation (explicit) *)
Definition update_MField1 {M: Type -> Type} (K: Monad M) (r: RTag 1) :
  forall (x0: FTag1 r) (f: FTag1_map r x0 -> M (FTag1_map r x0)) 
         (x1: FTag1 r) (v: HField1 r x1), M (HField1 r x1) :=
  update_MField K (FTag1 r) (FTag1_BDT r) (FTag1_map r).

(* Generic 2-field transformation (explicit) *)
Definition update_MField2 {M: Type -> Type} (K: Monad M) (r: RTag 2) :
  forall (x0: FTag2 r) (f: FTag2_map r x0 -> M (FTag2_map r x0)) 
         (x1: FTag2 r) (v: HField2 r x1), M (HField2 r x1) :=
  update_MField K (FTag2 r) (FTag2_BDT r) (FTag2_map r).

(********************************************************************)

(* Monadic record transformation rules *)

(* Generic cluster record transformation (explicit) *)
Definition Clus_MTrafo (x0: FTag0 clusT)
           (f: FTag0_map clusT x0 -> RS (FTag0_map clusT x0))
           (lr: Clus_HRec) : RS Clus_HRec :=
  let f1 := update_MField0 RS_Monad clusT x0 f 
  in match lr with
     | L_HR x1 x2 x3 =>
       Bind3 RS_Monad L_HR (f1 L0_cluster x1) (f1 L0_active x2)
             (f1 L0_budget x3) end.

(* Generic core record transformation (explicit) *)
Definition Core_MTrafo (x0: FTag0 coreT)
           (f: FTag0_map coreT x0 -> RS (FTag0_map coreT x0))
           (lr: Core_HRec) : RS Core_HRec :=
  let f1 := update_MField0 RS_Monad coreT x0 f 
  in match lr with
     | C_HR x1 x2 x3 x4 x5 =>
       Bind5 RS_Monad C_HR (f1 C0_cluster x1) (f1 C0_task x2)
            (f1 C0_job x3) (f1 C0_service x4) (f1 C0_speed x5) end.

(* Generic resource record transformation (explicit) *)
Definition Res_MTrafo (x0: FTag0 resT)
           (f: FTag0_map resT x0 -> RS (FTag0_map resT x0))
           (lr: Res_HRec) : RS Res_HRec :=
  let f1 := update_MField0 RS_Monad resT x0 f 
  in match lr with
     | R_HR x1 x2 x3 =>
       Bind3 RS_Monad R_HR (f1 R0_resource x1)
             (f1 R0_locked x2) (f1 R0_hist x3) end.

(* Generic task record transformation (explicit) *)
Definition Task_MTrafo (x0: FTag0 taskT)
           (f: FTag0_map taskT x0 -> RS (FTag0_map taskT x0))
           (lr: Task_HRec) : RS Task_HRec :=
  let f1 := update_MField0 RS_Monad taskT x0 f 
  in match lr with
     | T_HR x1 x2 x3 x4 =>
       Bind4 RS_Monad T_HR (f1 T0_task x1) (f1 T0_affinities x2)
            (f1 T0_priority x3) (f1 T0_budget x4) end.

(* Generic lock record transformation (explicit) *)
Definition Lock_MTrafo (x0: FTag0 lockT)
           (f: FTag0_map lockT x0 -> RS (FTag0_map lockT x0))
           (lr: Lock_HRec) : RS Lock_HRec :=
  let f1 := update_MField0 RS_Monad lockT x0 f 
  in match lr with
     | LK_HR x1 x2 x3 x4 =>
       Bind4 RS_Monad LK_HR (f1 LK0_reqs x1) (f1 LK0_held x2)
            (f1 LK0_concur x3) (f1 LK0_req_hist x4) end.

(* Generic scheduling info record transformation (explicit) *)
Definition Sched_MTrafo (x0: FTag0 schedT)
           (f: FTag0_map schedT x0 -> RS (FTag0_map schedT x0))
           (lr: Sched_HRec) : RS Sched_HRec :=
  let f1 := update_MField0 RS_Monad schedT x0 f 
  in match lr with
     | SJ_HR x1 x2 x3 x4 x5 =>
       Bind5 RS_Monad SJ_HR (f1 SJ0_core x1) (f1 SJ0_affinity x2)
            (f1 SJ0_cluster x3) (f1 SJ0_priority x4) (f1 SJ0_budget x5) end.

(* Generic time record transformation (explicit) *)
Definition Time_MTrafo (x0: FTag0 timeT)
           (f: FTag0_map timeT x0 -> RS (FTag0_map timeT x0))
           (lr: Time_HRec) : RS Time_HRec :=
  let f1 := update_MField0 RS_Monad timeT x0 f 
  in match lr with
     | TM_HR x1 x2 x3 =>
       Bind3 RS_Monad TM_HR (f1 TM0_last x1)
             (f1 TM0_budget x2) (f1 TM0_service x3) end.

(* Generic job info record transformation (explicit) *)
Definition Job_MTrafo (x0: FTag1 jobT)
           (f: FTag1_map jobT x0 -> RS (FTag1_map jobT x0))
           (lr: Job_HRec) : RS Job_HRec :=
  let f1 := update_MField1 RS_Monad jobT x0 f 
  in match lr with
     | J_HR x1 x2 x3 x4 x5 =>
       Bind5 RS_Monad J_HR (f1 J1_job x1) (f1 J1_sched x2)
            (f1 J1_lock x3) (f1 J1_time x4) (f1 J1_csec x5) end.

(* Generic job info record transformation (explicit) *)
Definition State_MTrafo (x0: FTag2 stateT)
           (f: FTag2_map stateT x0 -> RS (FTag2_map stateT x0))
           (lr: State_HRec) : RS State_HRec :=
  let f1 := update_MField2 RS_Monad stateT x0 f 
  in match lr with
     | ST_HR x1 x2 x3 x4 x5 x6 =>
       Bind6 RS_Monad ST_HR (f1 ST2_t x1) (f1 ST2_j x2) (f1 ST2_c x3)
             (f1 ST2_l x4) (f1 ST2_r x5) (f1 ST2_tm x6) end.


(*********************************************************************)
(*********************************************************************)



(* implicit type definition: it does not expose the field tag *)
Inductive GField (TT: Type) (F: TT -> Type) : Type :=
  FLD (c: TT) (x: F c).

(* generic update function for an implicitly tagged field *)
Definition update_GField (TT: Type) (X: BDT TT) (F: TT -> Type)
           (x0: TT) (f: F x0 -> F x0) 
           (v: GField TT F) : GField TT F :=
 match v with
 | FLD _ _ c x1 =>
         match (T_eq_dec _ c) with
         | left e =>
             let x2 := eq_rect_r (fun c0 : TT => F c0) x1 e in
             FLD TT F x0 (f x2)
         | right _ => FLD TT F c x1
         end
 end.

(* 0-field implicitly tagged records *) 

Definition GField0 (r: RTag 0) := GField (FTag0 r) (FTag0_map r).

Record Clus_Rec := L_R {
  L_cluster_f    : GField0 clusT ;
  L_active_f     : GField0 clusT ;
  L_budget_f     : GField0 clusT ;
}.

Record Core_Rec := C_R {
  C_cluster_f    : GField0 coreT ;
  C_task_f       : GField0 coreT ;
  C_job_f        : GField0 coreT ;
  C_service_f    : GField0 coreT ;
  C_speed_f      : GField0 coreT ;
}.

Record Res_Rec := R_R {
  R_resource_f   : GField0 resT ;
  R_locked_f     : GField0 resT ;
  R_hist_f       : GField0 resT ;
}.                      

Record Task_Rec := T_R {
  T_task_f       : GField0 taskT ; 
  T_affinities_f : GField0 taskT ;  
  T_priority_f   : GField0 taskT ; 
  T_budget_f     : GField0 taskT ; 
}.                       

Record Lock_Rec := LK_R {
  LK_reqs_f     : GField0 lockT ;
  LK_held_f     : GField0 lockT ;
  LK_concur_f   : GField0 lockT ;
  LK_req_hist_f : GField0 lockT ;                       
}.                       

Record Sched_Rec := SJ_R {
  SJ_core_f      : GField0 schedT ;
  SJ_affinity_f  : GField0 schedT ;
  SJ_cluster_f   : GField0 schedT ;
  SJ_priority_f  : GField0 schedT ;
  SJ_budget_f    : GField0 schedT ;
}.         

Record Time_Rec := TM_R {
  TM_last_f      : GField0 timeT ;   
  TM_budget_f    : GField0 timeT ; 
  TM_service_f   : GField0 timeT ;
}.                       

(**************************************************************)

(* 1-field tag type map (implicit): 
   maps 1-field tags to types (the corresponding concrete field type) *)
Definition IFTag1_map (r: RTag 1) (x: FTag1 r) : Type :=
  match x with 
  | J1_job   => JEnv (Job * instant)  
  | J1_sched => Sched_Rec 
  | J1_lock  => Lock_Rec   
  | J1_time  => Time_Rec   
  | J1_csec  => Sched_Rec 
end.

(**************************************************************)

(* 1-field implicitly tagged records *) 

Definition GField1 (r: RTag 1) := GField (FTag1 r) (IFTag1_map r).

Record Job_Rec := J_R {
  J_job_f       : GField1 jobT ; 
  J_sched_f     : GField1 jobT ; 
  J_lock_f      : GField1 jobT ; 
  J_time_f      : GField1 jobT ; 
  J_csec_f      : GField1 jobT ; 
}.

(**************************************************************)

(* 2-field tag type map: maps 2-field tags to types (the corresponding
   concrete field type) *)
Definition IFTag2_map (r: RTag 2) (x: FTag2 r) : Type :=
  match x with 
  | ST2_t   => Task_Rec 
  | ST2_j   => GField1 jobT  
  | ST2_c   => Core_Rec 
  | ST2_l   => Clus_Rec  
  | ST2_r   => Res_Rec   
  | ST2_tm  => TimeMod
end.

(**************************************************************)

(* Generic 0-field transformation (implicit) *)
Definition update_GField0 (r: RTag 0) :
  forall (x0: FTag0 r) (f: FTag0_map r x0 -> FTag0_map r x0) 
           (v: GField0 r), GField0 r :=
  update_GField (FTag0 r) (FTag0_BDT r) (FTag0_map r).

(* Generic lock record transformation (implicit) *)
Definition Lock_Trafo (x0: FTag0 lockT)
           (f: FTag0_map lockT x0 -> FTag0_map lockT x0)
           (lr: Lock_Rec) : Lock_Rec :=
  let f1 := update_GField0 lockT x0 f 
  in match lr with
     | LK_R x1 x2 x3 x4 =>
          LK_R (f1 x1) (f1 x2) (f1 x3) (f1 x4) end.

(**************************************************************)

(* 2-field implicitly tagged records *) 

Definition GField2 (r: RTag 2) := GField (FTag2 r) (IFTag2_map r).

Record State_Rec := ST_R {
  ST_t_f   : GField2 stateT ;  
  ST_j_f   : GField2 stateT ; 
  ST_c_f   : GField2 stateT ; 
  ST_l_f   : GField2 stateT ;  
  ST_r_f   : GField2 stateT ;  
  ST_tm_f  : GField2 stateT ;
}.

(**********************************************************************)

(* Examples *)

Section Exmp.

(* with implicitly tagged types *)
Variable chg2 : JEnv (list res_id * time) -> JEnv (list res_id * time).

Variable lck : Lock_Rec.

Definition chg2_trafo := Lock_Trafo LK0_held chg2 lck.

End Exmp.

(**************************************************************)
(**************************************************************)


(* extended, explicit type definition: expose the field tag, requires 
   equality with mapped type *)
Inductive WField (TT: Type) (F: TT -> Type) (c: TT) (CT: Type) : Type :=
  WFLD (e: CT = F c) (x: CT).

(* generic update function for an explictly tagged field 
   (in proof mode) *)
Definition update_WField' (TT: Type) (X: BDT TT) (F: TT -> Type)
           (c0: TT) (CT0: Type) (e: CT0 = F c0) (f: CT0 -> CT0) 
           (c1: TT) (CT1: Type) (v: WField TT F c1 CT1) :
  WField TT F c1 CT1.
  destruct v.
  destruct X.
  specialize (T_eq_dec c0 c1).
  destruct T_eq_dec.
  rewrite <- e1 in e0.
  rewrite <- e1.
  rewrite <- e in e0.
  rewrite e0.
  rewrite e0 in x.
  exact (WFLD _ _ _ _ e (f x)).
  exact (WFLD _ _ _ _ e0 x).
Defined.  
  
Definition update_WField (TT: Type) (X: BDT TT) (F: TT -> Type)
           (c0: TT) (CT0: Type) (e: CT0 = F c0) (f: CT0 -> CT0) 
           (c1: TT) (CT1: Type) (v: WField TT F c1 CT1) :
  WField TT F c1 CT1 :=
  match v with
  | WFLD _ _ _ _ e0 x =>
         match T_eq_dec c0 c1 with
         | left e1 =>
             let e2 := eq_ind_r (fun c2 : TT => CT1 = F c2) e0 e1
             in let e3 := eq_ind_r (fun T : Type => CT1 = T) e2 e
             in let e4 := eq_rect CT1 (fun CT2 : Type => CT2) x CT0 e3 
             in let e5 := eq_rect_r (fun CT2 : Type => WField TT F c0 CT2)
                                           (WFLD TT F c0 CT0 e (f e4)) e3    
             in eq_rect c0 (fun c2 : TT => WField TT F c2 CT1) e5 c1 e1
         | right _ => WFLD TT F c1 CT1 e0 x
         end
  end.

Definition update_ZField' {M: Type -> Type} (K: Monad M)
           (TT: Type) (X: BDT TT) (F: TT -> Type)
           (c0: TT) (CT0: Type) (e: CT0 = F c0) (f: CT0 -> M CT0) 
           (c1: TT) (CT1: Type) (v: WField TT F c1 CT1) :
  M (WField TT F c1 CT1).
  destruct v.
  destruct X.
  destruct K.
  specialize (T_eq_dec c0 c1).
  destruct T_eq_dec.
  rewrite <- e1 in e0.
  rewrite <- e1.
  rewrite <- e in e0.
  rewrite e0.
  rewrite e0 in x.
  exact (Bind _ _ (f x) (fun y => Ret _ (WFLD _ _ _ _ e y))).
  exact (Ret _ (WFLD _ _ _ _ e0 x)).
  Show Proof.
Defined.  

Definition update_ZField {M: Type -> Type} (K: Monad M)
           (TT: Type) (X: BDT TT) (F: TT -> Type)
           (c0: TT) (CT0: Type) (e: CT0 = F c0) (f: CT0 -> M CT0) 
           (c1: TT) (CT1: Type) (v: WField TT F c1 CT1) :
  M (WField TT F c1 CT1) :=
  match v with 
  | WFLD _ _ _ _ e0 x =>
    match T_eq_dec c0 c1 with
    | left e1 =>
      let e2 := eq_ind_r (fun c2 : TT => CT1 = F c2) e0 e1 
      in let e3 := eq_ind_r (fun T : Type => CT1 = T) e2 e
      in let e4 := eq_rect CT1 (fun CT2 : Type => CT2) x CT0 e3
      in let w := Bind (f e4) (fun y : CT0 => Ret (WFLD TT F c0 CT0 e y))       
      in let e5 := eq_rect_r (fun CT2 : Type => M (WField TT F c0 CT2))
                             w e3  
      in eq_rect c0 (fun c2 : TT => M (WField TT F c2 CT1)) e5 c1 e1
    | right _ => Ret (WFLD TT F c1 CT1 e0 x)
    end
  end.

(********************************************************************)

(*
Inductive FTyp0 : forall (r: RTag 0) (x: FTag0 r), Type -> Type :=
  | L_cluster (v: LEnv Cluster) : FTyp0 clusT L0_cluster (LEnv Cluster). 
  | L0_active     => LEnv (list task_id)                  
  | L0_budget     => LEnv (option duration)
  | C0_cluster    => CEnv clus_id
  | C0_task       => CEnv (option task_id)
  | C0_job        => CEnv (option job_id)
  | C0_service    => CEnv duration
  | C0_speed      => CEnv nat
  | R0_resource   => REnv Resource
  | R0_locked     => REnv (list (job_id * time))
  | R0_hist       => REnv (list (NotMs * duration))
  | T0_task       => TEnv Task
  | T0_affinities => TEnv (list aff_id) 
  | T0_priority   => TEnv (clus_id -> option nat)
  | T0_budget     => TEnv (clus_id -> option duration)
  | LK0_reqs      => JEnv (option ReqInfo)
  | LK0_held      => JEnv (list res_id * time)
  | LK0_concur    => JEnv (list job_id)
  | LK0_req_hist  => JEnv (list ReqInfo)
  | SJ0_core      => JEnv (option core_id)
  | SJ0_affinity  => JEnv aff_id
  | SJ0_cluster   => JEnv clus_id
  | SJ0_priority  => JEnv (option nat)
  | SJ0_budget    => JEnv (option duration)
  | TM0_last      => JEnv (option instant)  
  | TM0_budget    => JEnv (option duration)
  | TM0_service   => JEnv duration end.
 *)

(* Tag datatypes (one for each record to be tagged) *)
(*
Variant ClusT := L_cluster | L_active | L_budget.

Variant CoreT := C_cluster | C_task | C_job | C_service | C_speed. 

Variant ResT := R_resource | R_locked | R_hist. 

Variant TaskT := T_task | T_affinities | T_priority | T_budget.

Variant LockT := LK_reqs | LK_held | LK_concur | LK_req_hist. 

Variant SchedT := SJ_core | SJ_affinity | SJ_cluster
                  | SJ_priority | SJ_budget.

Variant TimeT := TM_last | TM_budget | TM_service.

Variant JobT := J_job | J_arrival | J_sched | J_lock | J_time | J_csec.

Variant StateT := ST_t | ST_j | ST_c | ST_l | ST_r | ST_tm.

*)
(**************************************************************)

(* Require Import PeanoNat. *)
(* Require Import ListSet. *)
(*
Require Import Eqdep.
Require Import Omega.
Require Import Eqdep FunctionalExtensionality Tactics.
Require Import JMeq.
Require Import ProofIrrelevance.
*)

(*

Variant FTag : forall n: nat, RTag n -> Type :=
  L1_cluster : FTag 1 clusT
| L1_active  : FTag 1 clusT
| L1_budget  : FTag 1 clusT 
| C1_cluster : FTag 1 coreT 
| C1_task    : FTag 1 coreT 
| C1_job     : FTag 1 coreT 
| C1_service : FTag 1 coreT 
| C1_speed   : FTag 1 coreT 
| R1_resource : FTag 1 resT 
| R1_locked   : FTag 1 resT 
| R1_hist     : FTag 1 resT 
| T1_task       : FTag 1 taskT  
| T1_affinities : FTag 1 taskT  
| T1_priority   : FTag 1 taskT  
| T1_budget     : FTag 1 taskT  
| LK0_reqs      : FTag 0 lockT 
| LK0_held      : FTag 0 lockT 
| LK0_concur    : FTag 0 lockT 
| LK0_req_hist  : FTag 0 lockT 
| SJ0_core      : FTag 0 schedT 
| SJ0_affinity  : FTag 0 schedT 
| SJ0_cluster   : FTag 0 schedT 
| SJ0_priority  : FTag 0 schedT 
| SJ0_budget    : FTag 0 schedT 
| TM0_last      : FTag 0 timeT   
| TM0_budget    : FTag 0 timeT  
| TM0_service   : FTag 0 timeT 
| J1_job       : FTag 1 jobT  
| J1_arrival   : FTag 1 jobT  
| J1_sched     : FTag 1 jobT  
| J1_lock      : FTag 1 jobT  
| J1_time      : FTag 1 jobT  
| J1_csec      : FTag 1 jobT  
| ST2_t   : FTag 2 stateT  
| ST2_j   : FTag 2 stateT  
| ST2_c   : FTag 2 stateT  
| ST2_l   : FTag 2 stateT  
| ST2_r   : FTag 2 stateT  
| ST2_tm  : FTag 2 stateT.


Fixpoint FTag_map (n: nat) (r: RTag n) (x: FTag r) {struct n} : Type :=
  match x with 
    L1_cluster => LEnv Cluster
  | L1_active  => LEnv (list task_id)                  
  | L1_budget  => LEnv (option duration)
  | C1_cluster => CEnv clus_id
  | C1_task    => CEnv (option task_id)
  | C1_job     => CEnv (option job_id)
  | C1_service => CEnv duration
  | C1_speed   => CEnv nat
  | R1_resource => REnv Resource
  | R1_locked   => REnv (list (job_id * time))
  | R1_hist     => REnv (list (NotMs * duration))
  | T1_task       => TEnv Task
  | T1_affinities => TEnv (list aff_id) 
  | T1_priority   => TEnv (clus_id -> option nat)
  | T1_budget     => TEnv (clus_id -> option duration)
  | LK1_reqs      => JEnv (option ReqInfo)
  | LK1_held      => JEnv (list res_id * time)
  | LK1_concur    => JEnv (list job_id)
  | LK1_req_hist  => JEnv (list ReqInfo)
  | SJ1_core      => JEnv (option core_id)
  | SJ1_affinity  => JEnv aff_id
  | SJ1_cluster   => JEnv clus_id
  | SJ1_priority  => JEnv (option nat)
  | SJ1_budget    => JEnv (option duration)
  | TM1_last      => JEnv (option instant)  
  | TM1_budget    => JEnv (option duration)
  | TM1_service   => JEnv duration
  | J1_job        => GField (FTag jobT) (FTag_map jobT)
  | _ => bool end.
                            
  | J1_arrival   : FTag jobT 
  | J1_sched     : FTag jobT 
  | J1_lock      : FTag jobT 
  | J1_time      : FTag jobT 
  | J1_csec      : FTag jobT 
| ST1_t   : FTag stateT 
| ST1_j   : FTag stateT 
| ST1_c   : FTag stateT 
| ST1_l   : FTag stateT 
| ST1_r   : FTag stateT 
| ST1_tm  : FTag stateT.
                      



(**************************************************************)

Inductive GField (TT FT: Type) (c: TT) : Type :=
  FLD (x: FT).

Definition EField (TT ID FT: Type) (c: TT) : Type := 
  GField TT (Env ID FT) c. 

Definition updt_field (TT FT: Type) (f: FT -> FT) (c: TT)
           (x: GField TT FT c) : GField TT FT c :=
  match x with
  | FLD _ _ _ y => FLD TT FT c (f y) end.  

(*************************************************************)

Inductive GField2 (TT FT: Type) : Type :=
  FLD2 (x: FT) (c: TT).

Definition EField2 (TT ID FT: Type) : Type := 
  GField2 TT (Env ID FT). 

Definition updt_field2 (TT FT: Type) (X: BDT TT) (f: FT -> FT) (c: TT)
           (x: GField2 TT FT) : GField2 TT FT :=
  match x with
  | FLD2 _ _ y c0 => if (T_eqb c c0) then FLD2 TT FT (f y) c0 else x end.  

(* equality here does not make sense. *)
Definition updt_field3 (TT FT: Type) (f: FT -> FT) (c: TT)
           (x: GField2 TT FT) : GField2 TT FT :=
  match x with
  | FLD2 _ _ y c0 => match (c = c0) with
                     | eq_refl => FLD2 TT FT (f y) c0 end end.  

(******************)

Inductive GField4 (TT: Type) (F: TT -> Type) : Type :=
  FLD4 (c: TT) (x: F c).

Lemma updt_field4 (TT: Type) (X: BDT TT) (F: TT -> Type)
           (tr: sigT (fun (c: TT) => F c -> F c)) 
           (x: GField4 TT F) : GField4 TT F.
  destruct tr.
  destruct x.
  destruct X.
  specialize (T_eq_dec0 x0 c).
  destruct T_eq_dec0.
  Show Proof.
  rewrite <- e in x.
  exact (FLD4 _ _ x0 (f x)).
  exact (FLD4 _ _ c x).
  Show Proof.
Defined.

Definition updt_field4a (TT: Type) (X: BDT TT) (F: TT -> Type)
           (tr: sigT (fun (c: TT) => F c -> F c)) 
           (x: GField4 TT F) : GField4 TT F :=
 let (x0, f) := tr in
 match x with
 | FLD4 _ _ c x1 =>
         match (T_eq_dec _ c) with
         | left e =>
             let x2 := eq_rect_r (fun c0 : TT => F c0) x1 e in
             FLD4 TT F x0 (f x2)
         | right _ => FLD4 TT F c x1
         end
 end.
  
(******************)

Inductive HField (R: Type) (TT: R -> Type)
          (F: forall r, TT r -> Type) : Type :=
    HFLD (r: R) (c: TT r) (x: F r c).

Lemma updt_fieldH (R: Type) (X: BDT R) (TT: R -> Type)
          (Y: forall r, BDT (TT r))
          (F: forall r, TT r -> Type)
           (tr: sigT (fun (r: R) => sigT (fun (c: TT r) => F r c -> F r c)))
           (x: HField R TT F) : HField R TT F.
  destruct tr.
  destruct s.
  destruct x.
  destruct X.
  specialize (T_eq_dec0 x0 r).
  destruct T_eq_dec0.
  - inversion e; subst.
    specialize (Y r).
    destruct Y.
    specialize (T_eq_dec0 x1 c).
    destruct T_eq_dec0.
    + rewrite e in f.
      exact (HFLD _ _ _ r c (f x)). 
    + exact (HFLD _ _ _ r c x).
  - exact (HFLD _ _ _ r c x).
Show Proof.    
Defined.

Definition updt_fieldH1 (R: Type) (X: BDT R) (TT: R -> Type)
          (Y: forall r, BDT (TT r))
          (F: forall r, TT r -> Type)
           (tr: sigT (fun (r: R) => sigT (fun (c: TT r) => F r c -> F r c)))
           (x: HField R TT F) : HField R TT F :=
let (x0, s) := tr in
 let (x1, f) := s in
 match x with
 | HFLD _ _ _ r c x2 =>
         match (T_eq_dec x0 r) with 
         | left e =>
             let X0 :=
               match e in (_ = y) return (y = r -> HField R TT F) with
               | Logic.eq_refl =>
                   fun H : x0 = r =>
                   (fun H0 : x0 = r =>
                    let H1 : x0 = r := H0 in
                    eq_rect_r (fun _ : R => HField R TT F)
                      (eq_rect_r
                         (fun x3 : R =>
                          forall x4 : TT x3,
                          (F x3 x4 -> F x3 x4) -> x3 = r -> HField R TT F)
                         (fun (x3 : TT r) (f0 : F r x3 -> F r x3) (_ : r = r)
                          =>
                              match (@T_eq_dec (TT r) (Y r) x3 c) with   
                              | left e0 =>
                                  let f1 :=
                                    eq_rect x3
                                      (fun x4 : TT r => F r x4 -> F r x4) f0 c
                                      e0 in
                                  HFLD R TT F r c (f1 x2)
                              | right _ => HFLD R TT F r c x2
                              end) e x1 f H0) H1) H
               end in
             X0 Logic.eq_refl
         | right _ => HFLD R TT F r c x2
         end
     end.
  
Inductive PPP : Type -> Type :=
   pp1 : PPP bool
 | pp2 : PPP bool
 | pp3 : PPP nat
 | pp4 : PPP unit
 | pp5 : PPP (list nat).

Definition chechit (x: PPP bool) : nat :=
  match x with
  | pp1 => 1
  | pp2 => 2
  | _ => 3 end.           
                     
*)
