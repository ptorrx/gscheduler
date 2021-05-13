Require Import Nat.
Require Import PeanoNat.
Require Import List.
Require Import ListSet. 
Require Import Equalities.

Require Import AuxLib.
Require Import ArrivalData.

Import ListNotations.


Variant cluster_id := LId (x: nat).
Variant affinity_id := AId (x: nat).
Variant core_id := CId (x: nat).
Variant res_id := RId (x: nat).
Variant task_id := TId (x: nat).
Variant job_id := JId (x: nat).
Variant section_id := SId (x: nat).

Import Nat.

Instance Logic_eq_equiv (T: Type) : Equivalence (@Logic.eq T).
  econstructor; eauto.
  unfold Transitive; intros.
  rewrite H; auto.
Qed.  

(****************************************************************)

Definition JId_eqb (x y: job_id) : bool :=
  match (x, y) with
  | (JId n1, JId n2) => eqb n1 n2 end.   

Lemma JId_eq_dec : forall (x y: job_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  generalize (eq_dec x x0); intro k.
  destruct k as [e | e].
  - inversion e; subst.
    left; auto.
  - right; congruence.
Qed.  

Lemma JId_eqb_eq : forall x y,
    JId_eqb x y = true <-> @Logic.eq job_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  - unfold JId_eqb in H.
    eapply eqb_eq in H.
    inversion H; subst; auto.
  - unfold JId_eqb.
    eapply Nat.eqb_eq.
    congruence.
Qed.  

Module JIdM <: BooleanDecidableType.
  Definition t := job_id.
  Definition eq :=  @Logic.eq t.
  Definition eq_dec := JId_eq_dec.
  Definition eqb := JId_eqb.
  Definition eqb_eq := JId_eqb_eq.
  Definition eq_equiv := Logic_eq_equiv t.
End JIdM.

(*****************************************************************)

Definition CId_eqb (x y: core_id) : bool :=
  match (x, y) with
  | (CId n1, CId n2) => eqb n1 n2 end.   

Lemma CId_eq_dec : forall (x y: core_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  generalize (eq_dec x x0); intro k.
  destruct k as [e | e].
  - inversion e; subst.
    left; auto.
  - right; congruence.
Qed.  

Lemma CId_eqb_eq : forall x y,
    CId_eqb x y = true <-> @Logic.eq core_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  - unfold CId_eqb in H.
    eapply eqb_eq in H.
    inversion H; subst; auto.
  - unfold CId_eqb.
    eapply Nat.eqb_eq.
    congruence.
Qed.  

Module CIdM <: BooleanDecidableType.
  Definition t := core_id.
  Definition eq :=  @Logic.eq t.
  Definition eq_dec := CId_eq_dec.
  Definition eqb := CId_eqb.
  Definition eqb_eq := CId_eqb_eq.
  Definition eq_equiv := Logic_eq_equiv t.
End CIdM.

(*****************************************************************)

Definition RId_eqb (x y: res_id) : bool :=
  match (x, y) with
  | (RId n1, RId n2) => eqb n1 n2 end.   

Lemma RId_eq_dec : forall (x y: res_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  generalize (eq_dec x x0); intro k.
  destruct k as [e | e].
  - inversion e; subst.
    left; auto.
  - right; congruence.
Qed.  

Lemma RId_eqb_eq : forall x y,
    RId_eqb x y = true <-> @Logic.eq res_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  - unfold RId_eqb in H.
    eapply eqb_eq in H.
    inversion H; subst; auto.
  - unfold RId_eqb.
    eapply Nat.eqb_eq.
    congruence.
Qed.  

Module RIdM <: BooleanDecidableType.
  Definition t := res_id.
  Definition eq :=  @Logic.eq t.
  Definition eq_dec := RId_eq_dec.
  Definition eqb := RId_eqb.
  Definition eqb_eq := RId_eqb_eq.
  Definition eq_equiv := Logic_eq_equiv t.
End RIdM.

(*****************************************************************)

Definition AId_eqb (x y: affinity_id) : bool :=
  match (x, y) with
  | (AId n1, AId n2) => eqb n1 n2 end.   

Lemma AId_eq_dec : forall (x y: affinity_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  generalize (eq_dec x x0); intro k.
  destruct k as [e | e].
  - inversion e; subst.
    left; auto.
  - right; congruence.
Qed.  

Lemma AId_eqb_eq : forall x y,
    AId_eqb x y = true <-> @Logic.eq affinity_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  - unfold AId_eqb in H.
    eapply eqb_eq in H.
    inversion H; subst; auto.
  - unfold AId_eqb.
    eapply Nat.eqb_eq.
    congruence.
Qed.  

Module AIdM <: BooleanDecidableType.
  Definition t := affinity_id.
  Definition eq :=  @Logic.eq t.
  Definition eq_dec := AId_eq_dec.
  Definition eqb := AId_eqb.
  Definition eqb_eq := AId_eqb_eq.
  Definition eq_equiv := Logic_eq_equiv t.
End AIdM.

(****************************************************************)

Definition LId_eqb (x y: cluster_id) : bool :=
  match (x, y) with
  | (LId n1, LId n2) => eqb n1 n2 end.   

Lemma LId_eq_dec : forall (x y: cluster_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  generalize (eq_dec x x0); intro k.
  destruct k as [e | e].
  - inversion e; subst.
    left; auto.
  - right; congruence.
Qed.  

Lemma LId_eqb_eq : forall x y,
    LId_eqb x y = true <-> @Logic.eq cluster_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  - unfold LId_eqb in H.
    eapply eqb_eq in H.
    inversion H; subst; auto.
  - unfold AId_eqb.
    eapply Nat.eqb_eq.
    congruence.
Qed.  

Module LIdM <: BooleanDecidableType.
  Definition t := cluster_id.
  Definition eq :=  @Logic.eq t.
  Definition eq_dec := LId_eq_dec.
  Definition eqb := LId_eqb.
  Definition eqb_eq := LId_eqb_eq.
  Definition eq_equiv := Logic_eq_equiv t.
End LIdM.

(****************************************************************)

Definition TId_eqb (x y: task_id) : bool :=
  match (x, y) with
  | (TId n1, TId n2) => eqb n1 n2 end.   

Lemma TId_eq_dec : forall (x y: task_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  generalize (eq_dec x x0); intro k.
  destruct k as [e | e].
  - inversion e; subst.
    left; auto.
  - right; congruence.
Qed.  

Lemma TId_eqb_eq : forall x y,
    TId_eqb x y = true <-> @Logic.eq task_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  - unfold TId_eqb in H.
    eapply eqb_eq in H.
    inversion H; subst; auto.
  - unfold TId_eqb.
    eapply Nat.eqb_eq.
    congruence.
Qed.  

Module TIdM <: BooleanDecidableType.
  Definition t := task_id.
  Definition eq :=  @Logic.eq t.
  Definition eq_dec := TId_eq_dec.
  Definition eqb := TId_eqb.
  Definition eqb_eq := TId_eqb_eq.
  Definition eq_equiv := Logic_eq_equiv t.
End TIdM.

(****************************************************************)

Definition SId_eqb (x y: section_id) : bool :=
  match (x, y) with
  | (SId n1, SId n2) => eqb n1 n2 end.   

Lemma SId_eq_dec : forall (x y: section_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  generalize (eq_dec x x0); intro k.
  destruct k as [e | e].
  - inversion e; subst.
    left; auto.
  - right; congruence.
Qed.  

Lemma SId_eqb_eq : forall x y,
    SId_eqb x y = true <-> @Logic.eq section_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  - unfold SId_eqb in H.
    eapply eqb_eq in H.
    inversion H; subst; auto.
  - unfold SId_eqb.
    eapply Nat.eqb_eq.
    congruence.
Qed.  

Module SIdM <: BooleanDecidableType.
  Definition t := section_id.
  Definition eq :=  @Logic.eq t.
  Definition eq_dec := SId_eq_dec.
  Definition eqb := SId_eqb.
  Definition eqb_eq := SId_eqb_eq.
  Definition eq_equiv := Logic_eq_equiv t.
End SIdM.

(****************************************************************)

Class BDT (T: Type) : Type := {
  T_eq_dec : forall (x y: T), {x = y} + {x <> y} ;
  T_eqb : T -> T -> bool ;
  T_eqb_eq : forall x y, T_eqb x y = true <-> @Logic.eq T x y ;
  T_eq_equiv : Equivalence (@Logic.eq T) :=
    Logic_eq_equiv T 
}.  

Definition option_T_eqb {T: Type} (X: BDT T) (x y: option T) : bool :=
  match (x, y) with
  | (Some n1, Some n2) => T_eqb n1 n2
  | (None, None) => true
  | _ => false                    
  end.   

Lemma option_T_eq_dec {T: Type} (X: BDT T) :
  forall (x y: option T), {x = y} + {x <> y}.
  intros.
  destruct x.
  - destruct y.
    + generalize (T_eq_dec t0 t1); intro k.
      destruct k as [e | e].
      {- inversion e; subst.
         left; auto. }
      {- right; congruence. }
    + right; intro; congruence.
  - destruct y.
    + right; intro; congruence.
    + auto.
Qed.      
    
Lemma option_T_eqb_eq {T: Type} (X: BDT T) : forall x y,
    option_T_eqb X x y = true <-> @Logic.eq (option T) x y.
  intros.
  destruct x.
  - destruct y.
    + intuition. 
      * unfold option_T_eqb in H.
        assert (t0 = t1) as k.
        { eapply T_eqb_eq; auto. }
        inversion k; subst; auto.
      * unfold option_T_eqb.
        inversion H; subst.
        eapply T_eqb_eq; auto.
    + intuition.
      * inversion H.
      * inversion H.
  - destruct y.
    + intuition.
      * unfold option_T_eqb in H.
        congruence.
      * congruence.
    + intuition.   
Qed.  

Instance option_T_BDT {T: Type} (X: BDT T) : BDT (option T).
  econstructor.
  eapply option_T_eq_dec; eauto.
  eapply option_T_eqb_eq; eauto.
Defined.



Fixpoint list_T_eqb {T: Type} (X: BDT T) (xs ys: list T) : bool :=
  match (xs, ys) with
  | (nil, nil) => true
  | (u :: us, v :: vs) => let b := list_T_eqb X us vs
                          in andb (T_eqb u v) b
  | (_, _) => false                                
  end.   

Lemma list_T_eq_dec {T: Type} (X: BDT T) :
  forall (x y: list T), {x = y} + {x <> y}.
  induction x; intros.
  - destruct y.
    + auto.
    + right; congruence.
  - destruct y.
    + right; congruence.
    + generalize (T_eq_dec a t0); intro k.
      specialize (IHx y).
      intuition.
      * inversion a0; subst; auto.
      * right; intro.
        inversion H; subst.
        auto.
      * right; intro.
        inversion H; subst.
        auto.
      * right; intro.
        inversion H; subst.
        auto.
Qed.

Lemma T_eqb_refl {T} (X: BDT T) (x: T) : T_eqb x x = true.
  eapply T_eqb_eq; auto.
Qed.  
  
Lemma list_T_eqb_eq {T: Type} (X: BDT T) : forall x y,
    list_T_eqb X x y = true <-> @Logic.eq (list T) x y.
  induction x; intros.
  - destruct y.
    + intuition.
    + intuition.
      * unfold list_T_eqb in H.
        congruence.
      * congruence.
  - destruct y.
    + intuition.
      * simpl in H.
        congruence.
      * congruence.
    + generalize (T_eq_dec a t0); intro k.    
      specialize (IHx y).
      intuition.
      * inversion a0; subst.
        assert (x = y) as z.
        2: { inversion z; subst; auto. }
        eapply H.
        simpl in H1.
        unfold andb in H1.
        remember (T_eqb t0 t0) as h.
        destruct h; auto.
        congruence.
      * inversion H1; subst.
        simpl.
        unfold andb.     
        remember (T_eqb t0 t0) as h.
        destruct h; auto.
        rewrite T_eqb_refl in Heqh.
        congruence.
      * simpl in H1.
        remember (T_eqb a t0) as h.
        destruct h.
        {- symmetry in Heqh.
           assert (a = t0) as k.
           { eapply T_eqb_eq; auto. }
           inversion k; subst; congruence. }
        {- simpl in H1; congruence. }
      * inversion H1; subst.
        congruence.
Qed.      
      
Instance list_T_BDT {T: Type} (X: BDT T) : BDT (list T).
  econstructor.
  eapply list_T_eq_dec; eauto.
  eapply list_T_eqb_eq; eauto.
Defined.

      
      
 
(*

Class BDT (T: Type) : Type := {
  T_eq_dec : forall (x y: T), {x = y} + {x <> y} ;
  T_eqb : T -> T -> bool ;
  T_eqb_eq : forall x y, T_eqb x y = true <-> @Logic.eq T x y ;
  T_eq_equiv : Equivalence (@Logic.eq T) :=
    Logic_eq_equiv T 
}.  

Instance JId_BDT : BDT job_id := {|
  T_eq_dec := JId_eq_dec ;
  T_eqb := JId_eqb ;
  T_eqb_eq := JId_eqb_eq 
|}.  
  
Lemma mkk {T: Type} (X: BDT T) : BDT (option T). 
  destruct X.
  econstructor.
  
  

Lemma JId_eq_dec : forall (x y: job_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  assert ({x = x0} + {x <> x0}) as k.
  eapply eq_dec.
  destruct k.
  inversion e; subst.
  left; auto.
  right; congruence.
Qed.  

Definition JId_eqb (x y: job_id) : bool :=
  match (x, y) with
  | (JId n1, JId n2) => eqb n1 n2 end.   

Lemma JId_eqb_eq : forall x y, JId_eqb x y = true <-> @Logic.eq job_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  unfold JId_eqb in H.
  eapply eqb_eq in H.
  inversion H; subst; auto.

  unfold JId_eqb.
  eapply Nat.eqb_eq.
  congruence.
Qed.  

Instance JId_eq_equiv : Equivalence (@Logic.eq job_id).
  econstructor; eauto.
  unfold Transitive; intros.
  rewrite H; auto.
Qed.  
  

Module JId9 : BooleanDecidableType.
  Definition t := job_id.
  Definition eq :=  @Logic.eq job_id.
  Definition eq_dec := JId_eq_dec.
  Definition eqb := JId_eqb.
  Definition eqb_eq := JId_eqb_eq.
  Definition eq_equiv := eq_equiv.
End JId9.

*)
(*
Lemma pp : JId5.t = job_id.
  auto.
Qed.  
(*
Lemma pp1 : JId7.t = job_id.
  auto.
Qed.  
*)

Import Nat.

Module JId7 <: HasEqb JId5.
(*  Definition t := JId5.t.
  Definition eq := JId5.eq.*)
  Definition eqb := JId_eqb.
End JId7.

Module JId5 <: Eq'.
Definition t := job_id.
Definition eq :=  @Logic.eq job_id.
End JId5.

Export JId5.

Module JId6 <: HasEqDec JId5.
(*  Definition t := JId5.t.
  Definition eq := JId5.eq.*)
  Definition eq_dec := JId_deq.
End JId6.

Export JId6.

Export JId7.

Module JId8 : EqbSpec JId5 JId5 JId7.
  Definition eqb_eq := JId_eqb_eq.
End JId8.

*)
(*
Module JId1 <: Typ.
Definition t := job_id.
End JId1.

Export JId1.

Module JId2 <: HasEq JId1.
Definition eq := @Logic.eq t. (* job_id. *)
End JId2.

Export JId2.

Module JId3 <: Eq.
   Definition t := job_id.
   Definition eq :=  @Logic.eq t. 
End JId3.

Export JId3.

Module JId4 <: EqNotation JId3.
End JId4.

Export JId4.
*)

(* OK *)
(*
Require Import FunctionalExtensionality.

Check functional_extensionality.

Lemma JId_eqb_eq1 : forall x y, JId7.eqb x y = JId_eqb x y.
  intros.
  assert (JId7.eqb = JId_eqb).
  auto.
  unfold JId7.eqb.
  
  rewrite functional_extensionality_dep.
  

Lemma JId_eqb_eq1 : forall x y, JId7.eqb x y = true <-> @Logic.eq job_id x y.
  intros.
  generalize JId_eqb_eq.
  intros.
  specialize (H x y).
  assert (eqb = JId_eqb).
  
   
  destruct x; eauto.
  destruct y; eauto.
  destruct x; eauto.
  destruct x0; eauto.
 
  
Module JId8 : EqbSpec JId1 JId2 JId7.
  Definition eqb_eq := JId_eqb_eq.
End JId8.


Module JId3 <: Eq JId1.
End JId3.

(***)

Module JId1 <: Typ.
Definition t := job_id.
End JId1.

Module JId2 <: HasEq JId1.
Definition eq :=  @Logic.eq job_id.
End JId2.

Module JId3 <: Eq.
Definition t := job_id.
Definition eq :=  @Logic.eq job_id.
End JId3.

Module JId4 <: EqNotation JId3.
End JId4.

Module JId5 <: Eq'.
Definition t := job_id.
Definition eq :=  @Logic.eq job_id.
End JId5.

Lemma JId_deq : forall (x y: job_id), {x = y} + {x <> y}.
  intros.
  destruct x.
  destruct y.
  assert ({x = x0} + {x <> x0}) as k.
  eapply eq_dec.
  destruct k.
  inversion e; subst.
  left; auto.
  right; congruence.
Qed.  

Module JId6 <: HasEqDec JId5.
  Definition eq_dec := JId_deq.
End JId6.

Definition JId_eqb (x y: job_id) : bool :=
  match (x, y) with
  | (JId n1, JId n2) => eqb n1 n2 end.   

Module JId7 : HasEqb JId1.
  Definition eqb := JId_eqb.
End JId7.

Check Nat.eqb_eq.

Export JId7.

Lemma JId_eqb_eq : forall x y, JId_eqb x y = true <-> @Logic.eq job_id x y.
  intros.
  destruct x.
  destruct y.
  intuition. 
  unfold JId_eqb in H.
  eapply eqb_eq in H.
  inversion H; subst; auto.

  unfold JId_eqb.
  eapply Nat.eqb_eq.
  congruence.
Qed.  

Lemma JId_eqb_eq1 : forall x y, JId7.eqb x y = true <-> @Logic.eq job_id x y.
  intros.
  generalize JId_eqb_eq.
  intros.
  specialize (H x y).
  assert (eqb = JId_eqb).
  
   
  destruct x; eauto.
  destruct y; eauto.
  destruct x; eauto.
  destruct x0; eauto.
 
  
Module JId8 : EqbSpec JId1 JId2 JId7.
  Definition eqb_eq := JId_eqb_eq.
End JId8.


Module JId3 <: Eq JId1.
End JId3.




Module JId2 <: HasUsualEq JId1.
Definition eq :=  @Logic.eq job_id.
End JId2.




  HasUsualEq.



Module JId_m <: UsualDecidableTypeFull.

  
End JId_m.

  
Print eqb.

Class DecEq (A: Type) := {
  Dec_eq : forall (x y: A), {x = y} + {x <> y} ;
  Bool_eq : A -> A -> bool ;
}.

*)

(***********************************************************************)

(*** DATASTRUCTURES for the mutable information managed by the
     scheduler *)

(* CORE-RELATED DATA *)

(* cluster extended with mutable data: the active tasks and the
   remaining task budget (used in task budget-based policies such as
   TDMA). The budget is meant to be the same for all the active
   tasks. In the usual TDMA, there is a single active task at each
   time. *)
Record Cluster_info : Type := CLS {
  (* 1 *)                                
  cluster : Cluster ;
  (* 2 *)
  active_tasks : list task_id ;
  (* 3 *)
  task_rem_budget : option duration ;

  (* derived *)
  cls_cores : list core_id := cluster_cores cluster ;
  affinities : list affinity_id := cluster_affinities cluster ;

  affinity_map : core_id -> option affinity_id :=
    cluster_affinity_map cluster ;
  
  cls_tasks : list task_id := cluster_tasks cluster ;
  affinity_tasks : affinity_id -> list task_id :=
    cluster_affinity_tasks cluster ;

  (* computed *)
  affinity_cores : affinity_id -> list core_id :=
    cluster_affinity_cores cluster ;
}.                            

(* Execution data: used to identify what is executing, job id and task
   id, both optional. With TDMA, the task id may be defined while the
   job id is not.  *)
Record TJ_info : Type := TJI {
   tj_job : option job_id ;
   tj_task : option task_id ;                          
 }.                            

(* mutable core data: cluster; speed; exec data; locally received 
   service *)
Record Core_info : Type := CFI {
   core_cluster : cluster_id ;            (* 1 *)
   core_speed : nat ;                     (* 2 *)                           
   tjob : TJ_info ;                       (* 3 *)
   running_service : duration ;           (* 4 *)

   (* computed *)
   ci_job : option job_id := tj_job tjob ;
   ci_task : option task_id := tj_task tjob ;
   just_scheduled : bool := match running_service with
                            | 0 => true | _ => false end ;  
 }.

(* LOCK-RELATED DATA *)

(* resource extended with mutable data. ri_locked: says whether the
   resource is locked and in case, by which job and from which time
   (lock request granting time). history (for trace consistency
   checking): list of relase notifications annotated with received
   service of the releasing job at release time. *)
Record Res_info : Type := RFI {
   ri_res : Resource ;
                              
   ri_locked : option (job_id * time) ;

   release_history : list (NotMs * duration) ;
   
   (* computed *)
   is_locked : bool := match ri_locked with
                       | Some x => true
                       | _ => false end ;
                            
   locking_job : option job_id := match ri_locked with
                                  | Some x => Some (fst x)
                                  | _ => None end ;
   locking_time : option job_id := match ri_locked with
                                  | Some x => Some (snd x)
                                  | _ => None end ;
 }.                             

(* TASK-RELATED DATA *)

(* task extended with mutable data *)
Record Task_info : Type := TKI {
  (* 1: the task *)                             
  tk_task : Task ;
                               
  (* 2: affinities associated with the task (clusters can be derived,
      and so the cores on which the task can run) *)
  task_affinities : list affinity_id ;  

  (* 3: used for task-based policies; defined for the task clusters,
    to allow for partitioned TDMA *)
  task_priority : cluster_id -> option nat ; 

  (* 4: full budget (used in TDMA); defined for all and only the
     task clusters *)
  task_budget : cluster_id -> option duration ;   
  
  (* computed *)
  blocked_task : cluster_id -> bool := fun c =>
    match (task_priority c) with
    | Some _ => false 
    | None => true end ;  
  }.


(* JOB-RELATED DATA *)

(* the type of the lock request info of a job: that is, the request,
   the request time, and received service at request time (unvaried at
   granting time) *) 
Definition ReqInfo : Type := (list ReqMs * (time * duration)).

(* lock manager info. *)
Record Lock_info : Type := LFI {
  (* 1: notice, all access requests must come at the same time *)    
  li_lock_reqs : option ReqInfo ; 

  (* 2: lock request history - needed for consistency checking *)
  li_request_history : list ReqInfo ;

  (* 3: locked resources, with granting time *) 
  li_held_locks : list (res_id * time) ;

  (* 4: concurrently blocked jobs; needed for priority inheritance
     protocols *)
  li_concur_jobs : list job_id ;
  }.                               

(* scheduling manager info *)
Record Sched_info : Type := SFI {
  (* 1: core on which the job is either arrived, or on which it needs
        to start execution; only used to forbid job-level migration *)
  si_assigned_core : option core_id ;  

  (* 2 : affinity to which the job is assigned (notice: this needs to
         be unique and exclusive; given two jobs, either they can run
         on the same set of cores, or the sets they can run on are
         disjoint) *)
  si_affinity : affinity_id ;

  (* 3: cluster to which the job is assigned *)
  si_designated_cluster : cluster_id ;
    
  (* 4: job priority, as used with job-based policies *)
  si_job_priority : option nat ;
  
  (* 5: full job budget, as used with RR *)
  si_job_budget : option duration ;  
  }.                              

(* time manager info *)
Record Time_info : Type := TMI {
  (* 1: last enqueing time (to define priority in RR) *)
  tm_last_ready : option instant ;

  (* 2: remaining budget (used in RR) *)
  tm_rem_budget : option duration ;  
  
  (* 3: received service (used to define priority in LLF) *)
  tm_service : duration ;
  }.
                               
(* default info given by the task, possibly overridden by the job; and
   event-based, preemptive sections *)
Record Task_dep_info : Type := TDI { 
  td_deadline : duration ;              (* 1 *) 
  td_cost : duration ;                  (* 2 *) 

  td_np_slices : list (time * time) ;   (* 3 *)
  td_crt_secs : list (sec_id * CSec) ;  (* 4 *)

  (* preemptive sections *)
  td_preemptive_secs : list (time * time) ; (* 5 *)
  }.

(* Critical section priority, used in locking protocols *)
Variant LPPS := PSNil
                | NP (s: Sched_info) (b: bool)  
                | PSBoost (s: Sched_info) (b: bool) 
                | PSInherit (s: Sched_info) (b: bool).


(********************************************************************)
(* Auxiliary functions *)

Definition switch_sched_info (u: Sched_info) (v: LPPS) : Sched_info :=
  match v with
  | NP x _ => x  
  | PSBoost x _ => x
  | PSInherit x _ => x   
  | PSNil => u end.

Definition mk_switched_prior (v: LPPS) : bool :=
  match v with
  | NP x _ => true  
  | PSBoost x _ => true
  | PSInherit x _ => true   
  | PSNil => false end.

Definition LPPS_on (x: LPPS) : bool :=
  match x with
  | NP _ b => b
  | PSBoost _ b => b
  | PSInherit _ b => b
  | _ => false end.                     

Definition base_switch_sched_info (u: Sched_info) (v: LPPS) :
  Sched_info := if (LPPS_on v) then (switch_sched_info u v) else u.

Definition switch_on (v: LPPS) : LPPS :=
  match v with
  | NP x b => NP x true
  | PSBoost x b => PSBoost x true
  | PSInherit x b => PSInherit x true
  | PSNil => PSNil end.                     
                                                     

(* Functions about critical sections *)

(* returns the locks required by a critical section (implicitly
   related to a job) *)
Definition csec_to_locks (css: list (sec_id * CSec)) (cc: sec_id) :
  list res_id :=
  match (findE css cc) with
  | Some x => cs_locks x
  | None => nil
  end.            

(* resources required by a list of critical sections in a job *)
Definition map_csec_to_locks (css: list (sec_id * CSec))
           (ls: list sec_id) : list res_id := 
  concat (map (csec_to_locks css) ls).

(**********************************************************************)

(* Job extended with scheduling info *)
Record Job_info : Type := JFI {
  (* 1: immutable job data *)
  job : Job ;

  (* 2: job arrival synchronised with the scheduling cycle *) 
  sync_arrival : instant ;

  (* MUTABLE *)
  (* 3: SCHEDULING MANAGER *)
  sched_info : Sched_info ;                            

  (* 4: LOCK MANAGED *)
  lock_info : Lock_info ;
 
  (* 5: TIME MANAGER *)
  time_info : Time_info ; 
  
  (* 6: INFO DEPENDING ON TASK ENVIRONMENT *)
  td_info : Task_dep_info ;

  (* 7: SCHEDULING AND LOCK MANAGER *)
  crs_sched_info : LPPS ;
  
  (** DERIVED *)
  (* scheduling manager *)
   
  current_sched_info : Sched_info :=
    switch_sched_info sched_info crs_sched_info ;

  base_sched_info : Sched_info :=
    base_switch_sched_info sched_info crs_sched_info ;

  switched_prior : bool := mk_switched_prior crs_sched_info ; 
  
  assigned_core : option core_id := si_assigned_core current_sched_info ;  
  
  affinity : affinity_id := si_affinity current_sched_info ;

  designated_cluster : cluster_id :=
    si_designated_cluster current_sched_info ;
  
  job_priority : option nat := si_job_priority current_sched_info ;

  job_budget : option duration := si_job_budget current_sched_info ;

  base_assigned_core : option core_id := si_assigned_core base_sched_info ;  
  
  base_affinity : affinity_id := si_affinity base_sched_info ;

  base_designated_cluster : cluster_id :=
    si_designated_cluster base_sched_info ;
  
  base_job_priority : option nat := si_job_priority base_sched_info ;

  base_job_budget : option duration := si_job_budget base_sched_info ;

  (* time manager *)
  last_ready : option instant := tm_last_ready time_info ;

  rem_budget : option duration := tm_rem_budget time_info ; 

  service : duration := tm_service time_info ;      

 (* task and event dependent *)
  deadline : duration := td_deadline td_info ;

  cost : duration := td_cost td_info ;

  np_slices : list (time * time) := td_np_slices td_info ;

  crt_secs : list (sec_id * CSec) := td_crt_secs td_info ; 

  preemptive_secs : list (time * time) := td_preemptive_secs td_info ;
  
  (* lock manager *)
  lock_reqs : option (list ReqMs * (time * duration)) :=
    li_lock_reqs lock_info ;
                               
  request_history : list ReqInfo := li_request_history lock_info;

  held_locks := li_held_locks lock_info ;

  concur_jobs := li_concur_jobs lock_info ;
  
  resource_reqs : list res_id :=
    map_csec_to_locks crt_secs (match lock_reqs with
                                | None => nil
                                | Some rs =>             
                                   map_ReqMs2csecs (fst rs) end) ;

  entry_locks : sec_id -> list res_id := csec_to_locks crt_secs ;

(*  lock_request_list : list res_id := let mxs := lock_reqs  
  in match mxs with
     | None => nil
     | Some xs => let ys := fst xs
                  in map_ReqMs2ress crt_secs ys end ;
*)

  lock_request_time : option time := let mxs := lock_reqs  
  in match mxs with
     | None => None
     | Some xs => Some (fst (snd xs)) end ;
  
  timed_lock_request_list : list (res_id * time) :=
    map_TimedReqMs2ress crt_secs lock_reqs ;

  missing_locks : list (res_id * time) :=
    let rs0 := timed_lock_request_list 
    in let rs1 := map fst held_locks
    in filter (fun x => negb (inList rs1 (fst x))) rs0 ;                  

  first_request_time (j: job_id) (ji: Job_info) : option time :=
    let ts := map snd missing_locks
    in min_list ts ;
  
  (* inherited job records *)
  incoming_core : core_id := arrival_core job ;

  ji_task_id : task_id := job_task (base_job job) ;
 
  (* computed *)
  blocked : bool := match (lock_reqs) with
                    | None => false
                    | Some (nil, _) => false            
                    | _ => true end ;

  abs_deadline : nat := sync_arrival + deadline ;
  
  jitter := sync_arrival - arrival_time job ; 

  remaining_cost : duration := cost - service ;

  latency : time -> duration := fun t => abs_deadline - t ;
  
  laxity : time -> duration := fun t => latency t - remaining_cost ;

  pending : bool := Nat.ltb service cost ;

  completed : bool := negb pending ;

  just_arrived : bool := Nat.eqb service 0 ;

  is_NP : bool := match crs_sched_info with
                  | NP _ _ => true
                  | _ => false end ;            
  }.

