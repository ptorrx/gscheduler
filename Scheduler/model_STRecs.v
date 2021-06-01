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

Record TimeMod : Type := TM {
(* 1: clock *)
  TM_time : instant ;

(* 2: preceeding slice duration *)
  TM_last : duration ;

(* 3: next activation *)
  TM_next : duration ;                         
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
| LJ0_reqs      : FTag0 lockT 
| LJ0_held      : FTag0 lockT 
| LJ0_concur    : FTag0 lockT 
| LJ0_req_hist  : FTag0 lockT 
| SJ0_core      : FTag0 schedT 
| SJ0_affinity  : FTag0 schedT 
| SJ0_cluster   : FTag0 schedT 
| SJ0_priority  : FTag0 schedT 
| SJ0_budget    : FTag0 schedT 
| TJ0_last      : FTag0 timeT   
| TJ0_budget    : FTag0 timeT  
| TJ0_service   : FTag0 timeT.

(* 1-field tag type family (job info fields) *) 
Variant FTag1 : RTag 1 -> Type :=
  J1_job       : FTag1 jobT  
| J1_sched     : FTag1 jobT  
| J1_lock      : FTag1 jobT  
| J1_time      : FTag1 jobT  
| J1_csec      : FTag1 jobT.  

(* 2-field tag type family (state fields) *)
Variant FTag2 : RTag 2 -> Type :=
  ST2_tenv   : FTag2 stateT  
| ST2_jenv   : FTag2 stateT  
| ST2_cenv   : FTag2 stateT  
| ST2_lenv   : FTag2 stateT  
| ST2_renv   : FTag2 stateT  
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
  | (LJ0_reqs, LJ0_reqs) => true
  | (LJ0_held, LJ0_held) => true
  | (LJ0_concur, LJ0_concur) => true
  | (LJ0_req_hist, LJ0_req_hist) => true
  | (SJ0_core, SJ0_core) => true
  | (SJ0_affinity, SJ0_affinity) => true
  | (SJ0_cluster, SJ0_cluster) => true
  | (SJ0_priority, SJ0_priority) => true
  | (SJ0_budget, SJ0_budget) => true
  | (TJ0_last, TJ0_last) => true
  | (TJ0_budget, TJ0_budget ) => true
  | (TJ0_service, TJ0_service) => true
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
  | (ST2_tenv, ST2_tenv)     => true
  | (ST2_jenv, ST2_jenv)     => true
  | (ST2_cenv, ST2_cenv)     => true
  | (ST2_lenv, ST2_lenv)     => true
  | (ST2_renv, ST2_renv)     => true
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

(*********************************************************************)

(* 0-field concrete type map: maps 0-field tags to types (the
   corresponding field concrete type) *)
Definition FTag0_map (r: RTag 0) (x: FTag0 r) : Type :=
  match x with 
  | L0_cluster    => Cluster
  | L0_active     => list task_id                  
  | L0_budget     => option duration
  | C0_cluster    => clus_id
  | C0_task       => option task_id
  | C0_job        => option job_id
  | C0_service    => duration
  | C0_speed      => nat
  | R0_resource   => Resource
  | R0_locked     => list (job_id * time)
  | R0_hist       => list (NotMs * duration)
  | T0_task       => Task
  | T0_affinities => list aff_id 
  | T0_priority   => clus_id -> option nat
  | T0_budget     => clus_id -> option duration
  | LJ0_reqs      => option ReqInfo
  | LJ0_held      => list res_id * time
  | LJ0_concur    => list job_id
  | LJ0_req_hist  => list ReqInfo
  | SJ0_core      => option core_id
  | SJ0_affinity  => aff_id
  | SJ0_cluster   => clus_id
  | SJ0_priority  => option nat
  | SJ0_budget    => option duration
  | TJ0_last      => option instant  
  | TJ0_budget    => option duration
  | TJ0_service   => duration end.

(* 0-record lifting map: maps each record tag to a type function to
   lift associated field types *)
Definition RTag0_map (r: RTag 0) : Type -> Type :=
     match r with
     | clusT => LEnv 
     | coreT => CEnv 
     | resT => REnv 
     | taskT => TEnv 
     | lockT => JEnv 
     | schedT => JEnv 
     | timeT => JEnv end.                

Definition FTag0C_map (r: RTag 0) (K: Type -> Type) (x: FTag0 r) : Type :=
  K (FTag0_map r x).                      

(* lifted 0-field type map *)
Definition FTag0E_map (r: RTag 0) (x: FTag0 r) : Type :=
  FTag0C_map r (RTag0_map r) x.

(* alternative definition *)
Definition FTag0E'_map (r: RTag 0) (x: FTag0 r) : Type :=
  let f := RTag0_map r
  in let w := FTag0_map r x
  in f w.                      


(********************************************************************)

(* explicit type definition: expose the field tag and the concrete
   type, requires equality with mapped type *)
Inductive TField (TT: Type) (F: TT -> Type) (c: TT) (CT: Type) : Type :=
  TFLD (e: CT = F c) (x: CT).

(* generic update function for an explictly tagged field 
   (in proof mode). f is the concrete transformation. *)
Definition update_TField' (TT: Type) (X: BDT TT) (F: TT -> Type)
           (c0: TT) (CT0: Type) (e: CT0 = F c0) (f: CT0 -> CT0) 
           (c1: TT) (CT1: Type) (v: TField TT F c1 CT1) :
  TField TT F c1 CT1.
  destruct v.
  destruct X.
  specialize (T_eq_dec c0 c1).
  destruct T_eq_dec.
  rewrite <- e1 in e0.
  rewrite <- e1.
  rewrite <- e in e0.
  rewrite e0.
  rewrite e0 in x.
  exact (TFLD _ _ _ _ e (f x)).
  exact (TFLD _ _ _ _ e0 x).
Defined.  
  
Definition update_TField (TT: Type) (X: BDT TT) (F: TT -> Type)
           (c0: TT) (CT0: Type) (e: CT0 = F c0) (f: CT0 -> CT0) 
           (c1: TT) (CT1: Type) (v: TField TT F c1 CT1) :
  TField TT F c1 CT1 :=
  match v with
  | TFLD _ _ _ _ e0 x =>
         match T_eq_dec c0 c1 with
         | left e1 =>
             let e2 := eq_ind_r (fun c2 : TT => CT1 = F c2) e0 e1
             in let e3 := eq_ind_r (fun T : Type => CT1 = T) e2 e
             in let e4 := eq_rect CT1 (fun CT2 : Type => CT2) x CT0 e3 
             in let e5 := eq_rect_r (fun CT2 : Type => TField TT F c0 CT2)
                                           (TFLD TT F c0 CT0 e (f e4)) e3    
             in eq_rect c0 (fun c2 : TT => TField TT F c2 CT1) e5 c1 e1
         | right _ => TFLD TT F c1 CT1 e0 x
         end
  end.

(* generic monadic update function for an explictly tagged field (in
   proof mode). f is the concrete transformation. *)
Definition update_MTField' {M: Type -> Type} (K: Monad M)
           (TT: Type) (X: BDT TT) (F: TT -> Type)
           (c0: TT) (CT0: Type) (e: CT0 = F c0) (f: CT0 -> M CT0) 
           (c1: TT) (CT1: Type) (v: TField TT F c1 CT1) :
  M (TField TT F c1 CT1).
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
  exact (Bind _ _ (f x) (fun y => Ret _ (TFLD _ _ _ _ e y))).
  exact (Ret _ (TFLD _ _ _ _ e0 x)).
  Show Proof.
Defined.  

Definition update_MTField {M: Type -> Type} (K: Monad M)
           (TT: Type) (X: BDT TT) (F: TT -> Type)
           (c0: TT) (CT0: Type) (e: CT0 = F c0) (f: CT0 -> M CT0) 
           (c1: TT) (CT1: Type) (v: TField TT F c1 CT1) :
  M (TField TT F c1 CT1) :=
  match v with 
  | TFLD _ _ _ _ e0 x =>
    match T_eq_dec c0 c1 with
    | left e1 =>
      let e2 := eq_ind_r (fun c2 : TT => CT1 = F c2) e0 e1 
      in let e3 := eq_ind_r (fun T : Type => CT1 = T) e2 e
      in let e4 := eq_rect CT1 (fun CT2 : Type => CT2) x CT0 e3
      in let w := Bind (f e4) (fun y : CT0 => Ret (TFLD TT F c0 CT0 e y))       
      in let e5 := eq_rect_r (fun CT2 : Type => M (TField TT F c0 CT2))
                             w e3  
      in eq_rect c0 (fun c2 : TT => M (TField TT F c2 CT1)) e5 c1 e1
    | right _ => Ret (TFLD TT F c1 CT1 e0 x)
    end
  end.

(*******************************************************************)

(* 0-field explicitly tagged records *) 

(* unlifted 0-fields *)
Definition TField0 (r: RTag 0) : FTag0 r -> Type -> Type
  := TField (FTag0 r) (FTag0_map r).

Record Clus_info := L_info {
  L_cluster    : TField0 clusT L0_cluster Cluster ;
  L_active     : TField0 clusT L0_active (list task_id) ;
  L_budget     : TField0 clusT L0_budget (option duration) ;
}.

Record Core_info := C_info {
  C_cluster    : TField0 coreT C0_cluster clus_id ;
  C_task       : TField0 coreT C0_task (option task_id) ;
  C_job        : TField0 coreT C0_job (option job_id) ;
  C_service    : TField0 coreT C0_service duration ;
  C_speed      : TField0 coreT C0_speed nat ;
}.

Record Res_info := R_info {
  R_resource   : TField0 resT R0_resource Resource ;
  R_locked     : TField0 resT R0_locked (list (job_id * time)) ;
  R_hist       : TField0 resT R0_hist (list (NotMs * duration)) ;
}.                      

Record Task_info := T_info {
  T_task       : TField0 taskT T0_task Task ; 
  T_affinities : TField0 taskT T0_affinities (list aff_id) ;  
  T_priority   : TField0 taskT T0_priority (clus_id -> option nat) ; 
  T_budget     : TField0 taskT T0_budget (clus_id -> option duration) ; 
}.                       

Record Lock_info := LK_info {
  LJ_reqs     : TField0 lockT LJ0_reqs (option ReqInfo) ;
  LJ_held     : TField0 lockT LJ0_held (list res_id * time) ;
  LJ_concur   : TField0 lockT LJ0_concur (list job_id) ;
  LJ_req_hist : TField0 lockT LJ0_req_hist (list ReqInfo) ;      
}.                       

Record Sched_info := SJ_info {
  SJ_core      : TField0 schedT SJ0_core (option core_id) ;
  SJ_affinity  : TField0 schedT SJ0_affinity aff_id ;
  SJ_cluster   : TField0 schedT SJ0_cluster clus_id ;
  SJ_priority  : TField0 schedT SJ0_priority (option nat) ;
  SJ_budget    : TField0 schedT SJ0_budget (option duration) ;
}.         

Record Time_info := TM_info {
  TJ_last      : TField0 timeT TJ0_last (option instant) ;   
  TJ_budget    : TField0 timeT TJ0_budget (option duration) ; 
  TJ_service   : TField0 timeT TJ0_service duration ;
}.   


(*******************************************************************)
(* 0-field explicitly tagged records *) 

(* lifted 0-fields; NOTICE: the concrete type is not lifted *)
Definition TField0E (r: RTag 0) : FTag0 r -> Type -> Type
  := TField (FTag0 r) (FTag0E_map r).

Record Clus_envs := L_envs {
  LE_cluster    : TField0E clusT L0_cluster Cluster ;
  LE_active     : TField0E clusT L0_active (list task_id) ;
  LE_budget     : TField0E clusT L0_budget (option duration) ;
}.

Record Core_envs := C_envs {
  CE_cluster    : TField0E coreT C0_cluster clus_id ;
  CE_task       : TField0E coreT C0_task (option task_id) ;
  CE_job        : TField0E coreT C0_job (option job_id) ;
  CE_service    : TField0E coreT C0_service duration ;
  CE_speed      : TField0E coreT C0_speed nat ;
}.

Record Res_envs := R_envs {
  RE_resource   : TField0E resT R0_resource Resource ;
  RE_locked     : TField0E resT R0_locked (list (job_id * time)) ;
  RE_hist       : TField0E resT R0_hist (list (NotMs * duration)) ;
}.                      

Record Task_envs := T_envs {
  TE_task       : TField0E taskT T0_task Task ; 
  TE_affinities : TField0E taskT T0_affinities (list aff_id) ;  
  TE_priority   : TField0E taskT T0_priority (clus_id -> option nat) ; 
  TE_budget     : TField0E taskT T0_budget (clus_id -> option duration) ; 
}.                       

Record Lock_envs := LJ_envs {
  LJE_reqs     : TField0E lockT LJ0_reqs (option ReqInfo) ;
  LJE_held     : TField0E lockT LJ0_held (list res_id * time) ;
  LJE_concur   : TField0E lockT LJ0_concur (list job_id) ;
  LJE_req_hist : TField0E lockT LJ0_req_hist (list ReqInfo) ;      
}.                       

Record Sched_envs := SJ_envs {
  SJE_core      : TField0E schedT SJ0_core (option core_id) ;
  SJE_affinity  : TField0E schedT SJ0_affinity aff_id ;
  SJE_cluster   : TField0E schedT SJ0_cluster clus_id ;
  SJE_priority  : TField0E schedT SJ0_priority (option nat) ;
  SJE_budget    : TField0E schedT SJ0_budget (option duration) ;
}.         

Record Time_envs := TJ_envs {
  TJE_last      : TField0E timeT TJ0_last (option instant) ;   
  TJE_budget    : TField0E timeT TJ0_budget (option duration) ; 
  TJE_service   : TField0E timeT TJ0_service duration ;
}.   

(**************************************************************)

(* Critical section priority, used in locking protocols *)
Variant LPPS := PSNil
                | NP (s: Sched_info) (b: bool)  
                | PSBoost (s: Sched_info) (b: bool) 
                | PSInherit (s: Sched_info) (b: bool)
                | PSMigr (s: Sched_info) (b: bool).


(* 1-field tag type map (explicit): 
   maps 1-field tags to types (the corresponding concrete field type) *)
Definition FTag1_map (r: RTag 1) (x: FTag1 r) : Type :=
  match x with 
  | J1_job   => Job   
  | J1_sched => Sched_info 
  | J1_lock  => Lock_info   
  | J1_time  => Time_info   
  | J1_csec  => LPPS 
end.

Definition RTag1_map (r: RTag 1) : Type -> Type :=
  match r with
  | JobT => JEnv end.  

Definition FTag1E_map (r: RTag 1) (x: FTag1 r) : Type :=
  match x with 
  | J1_job   => JEnv Job   
  | J1_sched => Sched_envs 
  | J1_lock  => Lock_envs   
  | J1_time  => Time_envs   
  | J1_csec  => JEnv LPPS 
end.

(*******************************************************************)

(* unlifted 1-field explicitly tagged records *) 
Definition TField1 (r: RTag 1) := TField (FTag1 r) (FTag1_map r).

Record Job_info := J_info {
  J_job       : TField1 jobT J1_job Job ; 
  J_sched     : TField1 jobT J1_sched Sched_info ; 
  J_lock      : TField1 jobT J1_lock Lock_info ; 
  J_time      : TField1 jobT J1_time Time_info ; 
  J_csec      : TField1 jobT J1_csec LPPS ; 
}.

(* lifted 1-field explicitly tagged records; 
   NOTICE: the concrete type is lifted *) 
Definition TField1E (r: RTag 1) := TField (FTag1 r) (FTag1E_map r).

Record Job_envs := J_envs {
  JE_job       : TField1E jobT J1_job (JEnv Job) ; 
  JE_sched     : TField1E jobT J1_sched Sched_envs ; 
  JE_lock      : TField1E jobT J1_lock Lock_envs ; 
  JE_time      : TField1E jobT J1_time Time_envs ; 
  JE_csec      : TField1E jobT J1_csec (JEnv LPPS) ; 
}.

(**************************************************************)

(* 2-field tag type map: maps 2-field tags to types (the corresponding
   concrete field type) *)
Definition FTag2_map (r: RTag 2) (x: FTag2 r) : Type :=
  match x with 
  | ST2_tenv   => Task_envs 
  | ST2_jenv   => Job_envs  
  | ST2_cenv   => Core_envs 
  | ST2_lenv   => Clus_envs  
  | ST2_renv   => Res_envs   
  | ST2_tm  => TimeMod
end.

(*******************************************************************)

(* 2-field explicitly tagged records *) 
Definition TField2 (r: RTag 2) := TField (FTag2 r) (FTag2_map r).

Record State_rcd := ST_rcd {
  ST_tenv   : TField2 stateT ST2_tenv Task_envs ;  
  ST_jenv   : TField2 stateT ST2_jenv Job_envs ; 
  ST_cenv   : TField2 stateT ST2_cenv Core_envs ; 
  ST_lenv   : TField2 stateT ST2_lenv Clus_envs ;  
  ST_renv   : TField2 stateT ST2_renv Res_envs ;  
  ST_tm     : TField2 stateT ST2_tm TimeMod ;
}.

(*******************************************************************)

(* unlifted 0-record map *)
Definition TR0_info_map (r: RTag 0) : Type :=
  match r with
  | clusT  => Clus_info
  | coreT  => Core_info
  | resT   => Res_info
  | taskT  => Task_info
  | lockT  => Lock_info
  | schedT => Sched_info
  | timeT  => Time_info
  end.

Definition TR1_info_map (r: RTag 1) : Type :=
  match r with
  | jobT => Job_info
  end.

(* lifted 0-record map *)
Definition TR0_envs_map (r: RTag 0) : Type :=
  match r with
  | clusT  => Clus_envs
  | coreT  => Core_envs
  | resT   => Res_envs
  | taskT  => Task_envs
  | lockT  => Lock_envs
  | schedT => Sched_envs
  | timeT  => Time_envs end.

Definition TR1_envs_map (r: RTag 1) : Type :=
  match r with
  | jobT => Job_envs
  end.

Definition TR2_map (r: RTag 2) : Type :=
  match r with
  | stateT => State_rcd
  end.

(*******************************************************************)

(* Generic unlifted 0-field transformation (explicit). f is the
   concrete transformation.  *)
Definition update_TField0 (r: RTag 0) (c0: FTag0 r) (CT0: Type)
  (e: CT0 = FTag0_map r c0) : 
  forall (f: CT0 -> CT0) 
         (c1: FTag0 r) (CT1: Type)
         (v: TField0 r c1 CT1), TField0 r c1 CT1 :=
  update_TField (FTag0 r) (FTag0_BDT r) (FTag0_map r) c0 CT0 e.

(* Generic unlifted 1-field transformation (explicit). f is the
   concrete transformation.  *)
Definition update_TField1 (r: RTag 1) (c0: FTag1 r) (CT0: Type)
  (e: CT0 = FTag1_map r c0) : 
  forall (f: CT0 -> CT0) 
         (c1: FTag1 r) (CT1: Type)
         (v: TField1 r c1 CT1), TField1 r c1 CT1 :=
  update_TField (FTag1 r) (FTag1_BDT r) (FTag1_map r) c0 CT0 e.

(* Generic unlifted 2-field transformation (explicit). f is the
   concrete transformation.  *)
Definition update_TField2 (r: RTag 2) (c0: FTag2 r) (CT0: Type)
  (e: CT0 = FTag2_map r c0) : 
  forall (f: CT0 -> CT0) 
         (c1: FTag2 r) (CT1: Type)
         (v: TField2 r c1 CT1), TField2 r c1 CT1 :=
  update_TField (FTag2 r) (FTag2_BDT r) (FTag2_map r) c0 CT0 e.

Definition update_TField0E' (r: RTag 0) (c0: FTag0 r) (CT0: Type)
  (e: CT0 = FTag0E_map r c0) : 
  forall (f: CT0 -> CT0) 
         (c1: FTag0 r) (CT1: Type)
         (v: TField0E r c1 CT1), TField0E r c1 CT1 :=
  update_TField (FTag0 r) (FTag0_BDT r) (FTag0E_map r) c0 CT0 e.

(* Generic lifted 0-field transformation (explicit). f is the concrete
   transformation. NOTICE: the concrete type in TField0E needs to be
   lifted by RTag0_map in update_TField *)
Definition update_TField0E (r: RTag 0) (c0: FTag0 r) (CT0: Type)
  (e: RTag0_map r CT0 = FTag0E_map r c0) : 
  forall (f: RTag0_map r CT0 -> RTag0_map r CT0) 
         (c1: FTag0 r) (CT1: Type)
         (v: TField0E r c1 CT1), TField0E r c1 CT1 :=
  update_TField (FTag0 r) (FTag0_BDT r) (FTag0E_map r) c0 (RTag0_map r CT0) e.

(* Generic lifted 1-field transformation (explicit). f is the concrete
   transformation. NOTICE: the concrete type in TField1E is already
   lifted. *)
Definition update_TField1E (r: RTag 1) (c0: FTag1 r) (CT0: Type)
  (e: CT0 = FTag1E_map r c0) : 
  forall (f: CT0 -> CT0) 
         (c1: FTag1 r) (CT1: Type)
         (v: TField1E r c1 CT1), TField1E r c1 CT1 :=
  update_TField (FTag1 r) (FTag1_BDT r) (FTag1E_map r) c0 CT0 e.

(* Heaved unlifted 0-transformation. *)
Definition Trafo0 (r: RTag 0) := forall c: FTag0 r, 
  TField0 r c (FTag0_map r c) -> TField0 r c (FTag0_map r c).

(* Heaved lifted 0-transformation; NOTICE: the concrete type is not
   lifted. *)
Definition Trafo0E (r: RTag 0) := forall c: FTag0 r, 
  TField0E r c (FTag0_map r c) -> TField0E r c (FTag0_map r c).

(* Heaved unlifted 1-transformation. *)
Definition Trafo1 (r: RTag 1) := forall c: FTag1 r, 
  TField1 r c (FTag1_map r c) -> TField1 r c (FTag1_map r c).

(* Heaved lifted 0-transformation; NOTICE: the concrete type is
   lifted. *)
Definition Trafo1E (r: RTag 1) := forall c: FTag1 r, 
  TField1E r c (FTag1E_map r c) -> TField1E r c (FTag1E_map r c).

(* Heaved 2-transformation. *)
Definition Trafo2 (r: RTag 2) := forall c: FTag2 r, 
  TField2 r c (FTag2_map r c) -> TField2 r c (FTag2_map r c).

(*******************************************************************)

(* Specialized application of heaved lifted 0-transformations *)

Definition ClusE_Map (f: Trafo0E clusT)
                    (lr: Clus_envs) : Clus_envs :=  
     match lr with
     | L_envs x1 x2 x3 =>
       L_envs (f L0_cluster x1)
             (f L0_active x2)
             (f L0_budget x3) end.

Definition CoreE_Map (f: Trafo0E coreT)
                    (lr: Core_envs) : Core_envs :=  
     match lr with
     | C_envs x1 x2 x3 x4 x5 =>
       C_envs (f C0_cluster x1)
             (f C0_task x2)
             (f C0_job x3)
             (f C0_service x4)
             (f C0_speed x5) end.

Definition TaskE_Map (f: Trafo0E taskT)
                    (lr: Task_envs) : Task_envs :=  
     match lr with
     | T_envs x1 x2 x3 x4 =>
       T_envs (f T0_task x1)
             (f T0_affinities x2)
             (f T0_priority x3)
             (f T0_budget x4) end.

Definition ResE_Map (f: Trafo0E resT)
                    (lr: Res_envs) : Res_envs :=  
     match lr with
     | R_envs x1 x2 x3 =>
       R_envs (f R0_resource x1)
             (f R0_locked x2)
             (f R0_hist x3) end.

Definition LockE_Map (f: Trafo0E lockT)
                    (lr: Lock_envs) : Lock_envs :=  
     match lr with
     | LJ_envs x1 x2 x3 x4 =>
       LJ_envs (f LJ0_reqs x1)
             (f LJ0_held x2)
             (f LJ0_concur x3)
             (f LJ0_req_hist x4) end.

Definition SchedE_Map (f: Trafo0E schedT)
                    (lr: Sched_envs) : Sched_envs :=  
     match lr with
     | SJ_envs x1 x2 x3 x4 x5 =>
       SJ_envs (f SJ0_core x1)
             (f SJ0_affinity x2)
             (f SJ0_cluster x3)
             (f SJ0_priority x4)
             (f SJ0_budget x5) end.

Definition TimeE_Map (f: Trafo0E timeT)
                    (lr: Time_envs) : Time_envs :=  
     match lr with
     | TJ_envs x1 x2 x3 =>
       TJ_envs (f TJ0_last x1)
             (f TJ0_budget x2)
             (f TJ0_service x3) end.

(* Case-generic application of heaved lifted 0-transformation *)
Definition Gen0E_Map (r: RTag 0) (f: Trafo0E r) (lr: TR0_envs_map r) :
  TR0_envs_map r :=
  match r in (RTag 0) return
        (Trafo0E r -> TR0_envs_map r -> TR0_envs_map r) with
  | clusT  => ClusE_Map 
  | coreT  => CoreE_Map 
  | resT   => ResE_Map
  | taskT  => TaskE_Map 
  | lockT  => LockE_Map 
  | schedT => SchedE_Map 
  | timeT  => TimeE_Map end f lr.

(* Applies a concrete lifted 0-transformation (f), by heaving it as f1
   and generically applying it. 
*)
Definition ApplyTrafo0E (r: RTag 0) (c0: FTag0 r)
           (f: FTag0E_map r c0 -> FTag0E_map r c0)
           (lr: TR0_envs_map r) : TR0_envs_map r :=
  let F := FTag0_map r                    
  in let f1 := fun c1 => update_TField0E r c0 (F c0) eq_refl f c1 (F c1)  
  in Gen0E_Map r f1 lr.

(* Specialize concrete lifted 0-transformation application *)

Definition Clus_TrafoE := ApplyTrafo0E clusT.

Definition Core_TrafoE := ApplyTrafo0E coreT.

Definition Res_TrafoE := ApplyTrafo0E resT.

Definition Task_TrafoE := ApplyTrafo0E taskT.

Definition Lock_TrafoE := ApplyTrafo0E lockT.

Definition Sched_TrafoE := ApplyTrafo0E schedT.

Definition Time_TrafoE := ApplyTrafo0E timeT.

(*******************************************************************)

(* Specialized application of heaved lifted 1-transformations *)

Definition JobE_Map (f: Trafo1E jobT)
                    (lr: Job_envs) : Job_envs :=  
     match lr with
     | J_envs x1 x2 x3 x4 x5 =>
       J_envs (f J1_job x1)
             (f J1_sched x2)
             (f J1_lock x3)
             (f J1_time x4)
             (f J1_csec x5) end.

(* Applies a concrete lifted 1-transformation (f), by heaving it as f1
   and applying it. 
*)
Definition Job_TrafoE (c0: FTag1 jobT)
           (f: FTag1E_map jobT c0 -> FTag1E_map jobT c0)
           (lr: TR1_envs_map jobT) : TR1_envs_map jobT :=
  let F := FTag1E_map jobT                    
  in let f1 := fun c1 => update_TField1E jobT c0 (F c0) eq_refl f c1 (F c1)  
  in JobE_Map f1 lr.


(*******************************************************************)

(* Specialized application of heaved 2-transformations *)

Definition State_Map (f: Trafo2 stateT)
                    (lr: State_rcd) : State_rcd :=  
     match lr with
     | ST_rcd x1 x2 x3 x4 x5 x6 =>
       ST_rcd (f ST2_tenv x1)
             (f ST2_jenv x2)
             (f ST2_cenv x3)
             (f ST2_lenv x4)
             (f ST2_renv x5)
             (f ST2_tm x6) end.

(* Applies a concrete lifted 2-transformation (f), by heaving it as f1
   and applying it. 
*)
Definition State_Trafo (c0: FTag2 stateT)
           (f: FTag2_map stateT c0 -> FTag2_map stateT c0)
           (lr: TR2_map stateT) : TR2_map stateT :=
  let F := FTag2_map stateT                    
  in let f1 := fun c1 => update_TField2 stateT c0 (F c0) eq_refl f c1 (F c1)  
  in State_Map f1 lr.


(*************************************************************************)

(* Generic unlifted 0-field monadic transformation *)
Definition update_MTField0 {M: Type -> Type} (K: Monad M)
           (r: RTag 0) (c0: FTag0 r) (CT0: Type)
  (e: CT0 = FTag0_map r c0) : 
  forall (f: CT0 -> M CT0) 
         (c1: FTag0 r) (CT1: Type)
         (v: TField0 r c1 CT1), M (TField0 r c1 CT1) :=
  update_MTField K (FTag0 r) (FTag0_BDT r) (FTag0_map r) c0 CT0 e.

(* Generic unlifted 1-field monadic transformation *)
Definition update_MTField1 {M: Type -> Type} (K: Monad M)
           (r: RTag 1) (c0: FTag1 r) (CT0: Type)
  (e: CT0 = FTag1_map r c0) : 
  forall (f: CT0 -> M CT0) 
         (c1: FTag1 r) (CT1: Type)
         (v: TField1 r c1 CT1), M (TField1 r c1 CT1) :=
  update_MTField K (FTag1 r) (FTag1_BDT r) (FTag1_map r) c0 CT0 e.

(* Generic unlifted 2-field monadic transformation *)
Definition update_MTField2 {M: Type -> Type} (K: Monad M)
           (r: RTag 2) (c0: FTag2 r) (CT0: Type)
  (e: CT0 = FTag2_map r c0) : 
  forall (f: CT0 -> M CT0) 
         (c1: FTag2 r) (CT1: Type)
         (v: TField2 r c1 CT1), M (TField2 r c1 CT1) :=
  update_MTField K (FTag2 r) (FTag2_BDT r) (FTag2_map r) c0 CT0 e.

Definition update_MTField0E' {M: Type -> Type} (K: Monad M)
           (r: RTag 0) (c0: FTag0 r) (CT0: Type)
  (e: CT0 = FTag0E_map r c0) : 
  forall (f: CT0 -> M CT0) 
         (c1: FTag0 r) (CT1: Type)
         (v: TField0E r c1 CT1), M (TField0E r c1 CT1) :=
  update_MTField K (FTag0 r) (FTag0_BDT r) (FTag0E_map r) c0 CT0 e.

(* Generic lifted 0-field monadic transformation. f is the concrete
   transformation. NOTICE: the concrete type needs to be
   lifted in update_MTField *)
Definition update_MTField0E {M: Type -> Type} (K: Monad M)
           (r: RTag 0) (c0: FTag0 r) (CT0: Type)
  (e: RTag0_map r CT0 = FTag0E_map r c0) : 
  forall (f: RTag0_map r CT0 -> M (RTag0_map r CT0)) 
         (c1: FTag0 r) (CT1: Type)
         (v: TField0E r c1 CT1), M (TField0E r c1 CT1) :=
  update_MTField K (FTag0 r) (FTag0_BDT r) (FTag0E_map r) c0
                 (RTag0_map r CT0) e.

(* Generic lifted 1-field monadic transformation. f is the concrete
   transformation. NOTICE: the concrete type is already lifted *)
Definition update_MTField1E {M: Type -> Type} (K: Monad M)
           (r: RTag 1) (c0: FTag1 r) (CT0: Type)
  (e: CT0 = FTag1E_map r c0) : 
  forall (f: CT0 -> M CT0) 
         (c1: FTag1 r) (CT1: Type)
         (v: TField1E r c1 CT1), M (TField1E r c1 CT1) :=
  update_MTField K (FTag1 r) (FTag1_BDT r) (FTag1E_map r) c0 CT0 e.

(* Heaved unlifted monadic 0-transformation. *)
Definition MTrafo0 {M: Type -> Type} (K: Monad M)
                    (r: RTag 0) := forall c: FTag0 r, 
  TField0 r c (FTag0_map r c) -> M (TField0 r c (FTag0_map r c)).

(* Heaved lifted monadic 0-transformation; NOTICE: the concrete type
   is not lifted. *)
Definition MTrafo0E {M: Type -> Type} (K: Monad M)
                    (r: RTag 0) := forall c: FTag0 r, 
  TField0E r c (FTag0_map r c) -> M (TField0E r c (FTag0_map r c)).

(* Heaved unlifted monadic 1-transformation. *)
Definition MTrafo1 {M: Type -> Type} (K: Monad M)
                    (r: RTag 1) := forall c: FTag1 r, 
  TField1 r c (FTag1_map r c) -> M (TField1 r c (FTag1_map r c)).

(* Heaved lifted monadic 1-transformation; NOTICE: the concrete type
   is lifted *)
Definition MTrafo1E {M: Type -> Type} (K: Monad M)
                    (r: RTag 1) := forall c: FTag1 r, 
  TField1E r c (FTag1E_map r c) -> M (TField1E r c (FTag1E_map r c)).

(* Heaved monadic 2-transformation. *)
Definition MTrafo2 {M: Type -> Type} (K: Monad M)
                    (r: RTag 2) := forall c: FTag2 r, 
  TField2 r c (FTag2_map r c) -> M (TField2 r c (FTag2_map r c)).

(*******************************************************************)

(* Specialized application of heaved lifted monadic 0-transformations *)

Definition ClusE_MMap {M: Type -> Type} (K: Monad M)
                      (f: MTrafo0E K clusT) (lr: Clus_envs) : M Clus_envs :=  
     match lr with
     | L_envs x1 x2 x3 =>
       Bind3 K L_envs
             (f L0_cluster x1)
             (f L0_active x2)
             (f L0_budget x3) end.

Definition CoreE_MMap {M: Type -> Type} (K: Monad M)
                     (f: MTrafo0E K coreT) (lr: Core_envs) : M Core_envs :=  
     match lr with
     | C_envs x1 x2 x3 x4 x5 =>
       Bind5 K C_envs
             (f C0_cluster x1)
             (f C0_task x2)
             (f C0_job x3)
             (f C0_service x4)
             (f C0_speed x5) end.

Definition TaskE_MMap {M: Type -> Type} (K: Monad M)
                      (f: MTrafo0E K taskT) (lr: Task_envs) : M Task_envs :=  
     match lr with
     | T_envs x1 x2 x3 x4 =>
       Bind4 K T_envs
             (f T0_task x1)
             (f T0_affinities x2)
             (f T0_priority x3)
             (f T0_budget x4) end.

Definition ResE_MMap {M: Type -> Type} (K: Monad M)
                     (f: MTrafo0E K resT)
                     (lr: Res_envs) : M Res_envs :=  
     match lr with
     | R_envs x1 x2 x3 =>
       Bind3 K R_envs
             (f R0_resource x1)
             (f R0_locked x2)
             (f R0_hist x3) end.

Definition LockE_MMap {M: Type -> Type} (K: Monad M)
                      (f: MTrafo0E K lockT)
                      (lr: Lock_envs) : M Lock_envs :=  
     match lr with
     | LJ_envs x1 x2 x3 x4 =>
       Bind4 K LJ_envs
             (f LJ0_reqs x1)
             (f LJ0_held x2)
             (f LJ0_concur x3)
             (f LJ0_req_hist x4) end.

Definition SchedE_MMap {M: Type -> Type} (K: Monad M)
                       (f: MTrafo0E K schedT)
                       (lr: Sched_envs) : M Sched_envs :=  
     match lr with
     | SJ_envs x1 x2 x3 x4 x5 =>
       Bind5 K SJ_envs
             (f SJ0_core x1)
             (f SJ0_affinity x2)
             (f SJ0_cluster x3)
             (f SJ0_priority x4)
             (f SJ0_budget x5) end.

Definition TimeE_MMap {M: Type -> Type} (K: Monad M)
                     (f: MTrafo0E K timeT)
                     (lr: Time_envs) : M Time_envs :=  
     match lr with
     | TJ_envs x1 x2 x3 =>
       Bind3 K TJ_envs
             (f TJ0_last x1)
             (f TJ0_budget x2)
             (f TJ0_service x3) end.

(* Case-generic application of heaved lifted monadic 0-transformation
*)
Definition Gen0E_MMap {M: Type -> Type} (K: Monad M)
           (r: RTag 0) (f: MTrafo0E K r) (lr: TR0_envs_map r) :
  M (TR0_envs_map r) :=
  match r in (RTag 0)
        return (MTrafo0E K r -> TR0_envs_map r -> M (TR0_envs_map r)) with
  | clusT  => ClusE_MMap K
  | coreT  => CoreE_MMap K
  | resT   => ResE_MMap K
  | taskT  => TaskE_MMap K
  | lockT  => LockE_MMap K
  | schedT => SchedE_MMap K
  | timeT  => TimeE_MMap K end f lr.
   
(* Applies a concrete lifted mondic 0-transformation (f), by heaving
   it as f1 and generically applying it.  *)
Definition ApplyMTrafo0E {M: Type -> Type} (K: Monad M)
           (r: RTag 0) (c0: FTag0 r)
           (f: FTag0E_map r c0 -> M (FTag0E_map r c0))
           (lr: TR0_envs_map r) : M (TR0_envs_map r) :=
  let F := FTag0_map r                    
  in let f1 := fun c1 => update_MTField0E K r c0 (F c0) eq_refl f c1 (F c1)  
  in Gen0E_MMap K r f1 lr.

(* Specialize concrete lifted monadic 0-transformation application *)

Definition Clus_MTrafoE {M: Type -> Type} (K: Monad M) :=
  ApplyMTrafo0E K clusT.

Definition Core_MTrafoE {M: Type -> Type} (K: Monad M) :=
  ApplyMTrafo0E K coreT.

Definition Res_MTrafoE {M: Type -> Type} (K: Monad M) :=
  ApplyMTrafo0E K resT.

Definition Task_MTrafoE {M: Type -> Type} (K: Monad M) :=
  ApplyMTrafo0E K taskT.

Definition Lock_MTrafoE {M: Type -> Type} (K: Monad M) :=
  ApplyMTrafo0E K lockT.

Definition Sched_MTrafoE {M: Type -> Type} (K: Monad M) :=
  ApplyMTrafo0E K schedT.

Definition Time_MTrafoE {M: Type -> Type} (K: Monad M) :=
  ApplyMTrafo0E K timeT.

(*******************************************************************)

(* Specialized application of heaved lifted monadic 1-transformations *)

Definition JobE_MMap {M: Type -> Type} (K: Monad M)
                    (f: MTrafo1E K jobT)
                    (lr: Job_envs) : M Job_envs :=  
     match lr with
     | J_envs x1 x2 x3 x4 x5 =>
       Bind5 K J_envs
             (f J1_job x1)
             (f J1_sched x2)
             (f J1_lock x3)
             (f J1_time x4)
             (f J1_csec x5) end.

(* Applies a concrete lifted 1-transformation (f), by heaving it as f1
   and applying it. 
*)
Definition Job_MTrafoE {M: Type -> Type} (K: Monad M)
           (c0: FTag1 jobT)
           (f: FTag1E_map jobT c0 -> M (FTag1E_map jobT c0))
           (lr: TR1_envs_map jobT) : M (TR1_envs_map jobT) :=
  let F := FTag1E_map jobT                    
  in let f1 := fun c1 => update_MTField1E K jobT c0 (F c0) eq_refl f c1 (F c1)  
  in JobE_MMap K f1 lr.


(*******************************************************************)

(* Specialized application of heaved 2-transformations *)

Definition State_MMap {M: Type -> Type} (K: Monad M)
                    (f: MTrafo2 K stateT)
                    (lr: State_rcd) : M State_rcd :=  
     match lr with
     | ST_rcd x1 x2 x3 x4 x5 x6 =>
       Bind6 K ST_rcd
             (f ST2_tenv x1)
             (f ST2_jenv x2)
             (f ST2_cenv x3)
             (f ST2_lenv x4)
             (f ST2_renv x5)
             (f ST2_tm x6) end.

(* Applies a concrete lifted monadic 2-transformation (f), by heaving
   it as f1 and applying it.  *)
Definition State_MTrafo {M: Type -> Type} (K: Monad M)
           (c0: FTag2 stateT)
           (f: FTag2_map stateT c0 -> M (FTag2_map stateT c0))
           (lr: TR2_map stateT) : M (TR2_map stateT) :=
  let F := FTag2_map stateT                    
  in let f1 := fun c1 => update_MTField2 K stateT
                                         c0 (F c0) eq_refl f c1 (F c1)  
  in State_MMap K f1 lr.


(*************************************************************************)
(*************************************************************************)
(*************************************************************************)


(* Generic cluster record transformation (explicit) *)
Definition Clus_Trafo' (c0: FTag0 clusT)
           (f: FTag0E_map clusT c0 -> FTag0E_map clusT c0)
           (lr: Clus_envs) : Clus_envs :=
  let R := RTag0_map clusT  
  in let F := FTag0_map clusT                    
  in let f1 := update_TField0E' clusT c0 (R (F c0)) eq_refl f 
  in match lr with
     | L_envs x1 x2 x3 =>
       L_envs (f1 L0_cluster (F L0_cluster) x1)
             (f1 L0_active (F L0_active) x2)
             (f1 L0_budget (F L0_budget) x3) end.

(* Generic cluster record transformation (explicit) *)
Definition Clus_Trafo (c0: FTag0 clusT)
           (f: FTag0E_map clusT c0 -> FTag0E_map clusT c0)
           (lr: Clus_envs) : Clus_envs :=  
  let F := FTag0_map clusT                    
  in let f1 := fun c1 => update_TField0E clusT c0 (F c0) eq_refl f c1 (F c1)
  in match lr with
     | L_envs x1 x2 x3 =>
       L_envs (f1 L0_cluster x1)
             (f1 L0_active x2)
             (f1 L0_budget x3) end.

Print Clus_Trafo.

Definition Trafo0 (r: RTag 0) := forall c: FTag0 r, 
  TField0E r c (FTag0_map r c) -> TField0E r c (FTag0_map r c).

Definition rafo (c0: FTag0 clusT)
           (f: FTag0E_map clusT c0 -> FTag0E_map clusT c0)
           (lr: Clus_envs) : Clus_envs :=
  let F := FTag0_map clusT                    
  in let f1 := fun c1 => update_TField0E clusT c0 (F c0) eq_refl f c1 (F c1)  
  in Clus_Tr f1 lr.




Definition Clus_Tr (f: Trafo0 clusT)
                    (lr: Clus_envs) : Clus_envs :=  
     match lr with
     | L_envs x1 x2 x3 =>
       L_envs (f L0_cluster x1)
             (f L0_active x2)
             (f L0_budget x3) end.


Definition Clus_Tr' (f: forall (c: FTag0 clusT) 
                              (v: TField0E clusT c (FTag0_map clusT c)),
                                     TField0E clusT c (FTag0_map clusT c))
                    (lr: Clus_envs) : Clus_envs :=  
     match lr with
     | L_envs x1 x2 x3 =>
       L_envs (f L0_cluster x1)
             (f L0_active x2)
             (f L0_budget x3) end.

Definition Clus_Trafo'' (c0: FTag0 clusT)
           (f: FTag0E_map clusT c0 -> FTag0E_map clusT c0)
           (lr: Clus_envs) : Clus_envs :=
  let F := FTag0_map clusT                    
  in let f1 := fun c1 => update_TField0E clusT c0 (F c0) eq_refl f c1 (F c1)  
  in Clus_Tr f1 lr.



  let F := FTag0_map clusT                    
  in let f1 := fun c1 => update_TField0E clusT c0 (F c0) eq_refl f c1 (F c1)
  in match lr with
     | L_envs x1 x2 x3 =>
       L_envs (f1 L0_cluster x1)
             (f1 L0_active x2)
             (f1 L0_budget x3) end.

  
Definition update_TField0E (r: RTag 0) (c0: FTag0 r) (CT0: Type)
  (e: RTag0_map r CT0 = FTag0E_map r c0) : 
  forall (f: RTag0_map r CT0 -> RTag0_map r CT0) 
         (c1: FTag0 r) (CT1: Type)
         (v: TField0E r c1 CT1), TField0E r c1 CT1 :=
  update_TField (FTag0 r) (FTag0_BDT r) (FTag0E_map r) c0
                (RTag0_map r CT0) e.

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

(* with implicitly tagged types *)
Variable chg2 : JEnv (list res_id * time) -> JEnv (list res_id * time).

Variable lck : Lock_Rec.

Definition chg2_trafo := Lock_Trafo LK0_held chg2 lck.


(**************************************************************)
(**************************************************************)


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
