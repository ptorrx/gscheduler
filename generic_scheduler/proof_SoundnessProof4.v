Require Import Nat.
Require Import ListSet. 
Require Import PeanoNat.
Require Import List.

Require Import utils_BaseAux4.
Require Import utils_EnvAux4.
Require Import utils_Compare4.
Require Import input_ArrivalData4.
Require Import model_DataStruct4.
Require Import model_Policies4.
Require Import lib_DataLib4.
Require Import lib_SchedAuxLib4.
Require Import lang_SchedLib4.
Require Import lang_FuncSpec4.
(*
Require Import output_Traces2.
Require Import spec_Soundness2.
*)

Import ListNotations.

Definition GeneralizeListProp {S} (P: S -> Prop) (stts: list S) : Prop :=
  (forall stts0, (forall s: S, In s stts0 -> In s stts) ->
               forall s: S, In s stts0 -> P s) ->
  (forall s: S, In s stts -> P s).

Lemma GeneralizeListProp_lemma {S} (P: S -> Prop) (ls: list S) :
  GeneralizeListProp P ls.
  unfold GeneralizeListProp.
  intros.
  eapply H; eauto.
Qed.  


Lemma InList_aux {C} {X: BDT C}
      (cs: list C) (c: C) : In c cs -> InList cs c = true.
  induction cs.
  simpl; intros.
  intuition.
  simpl; intros.
  destruct H.
  inversion H; subst.
  destruct (T_eq_dec c c); auto.
  destruct (T_eq_dec a c); auto.
Qed.  

Fixpoint prefixB {T} {X: BDT T} (ls1 ls2: list T) : bool :=
  match (ls1, ls2) with
  | (nil, _) => true
  | (x :: ys, nil) => false
  | (x1 :: ys1, x2 :: ys2) => if T_eqb x1 x2 then prefixB ys1 ys2
                              else false end.                      

Inductive prefix {T} : list T -> list T -> Prop :=
  | prefixN : forall ls, prefix nil ls
  | prefixR : forall x1 x2 ys1 ys2, prefix ys1 ys2 ->
                                    x1 = x2 ->
                                    prefix (x1 :: ys1) (x2 :: ys2).

(**********************************************************************)

Definition AbsSoundness_prefixA {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (cs0: list C)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (ws: list (J * (list R * list C)))
         (sst: (list (C * J) * (list R * list (L1 * L2) * list C))) : Prop :=
  let ls := map fst ws 
  in forall j: J, InList ls j = true ->
                   AbsSoundness R2L ff2 cs0 ls0 nps ws sst j.             

Definition AbsSoundness_prefixAN {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (cs0: list C)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (ws: list (J * (list R * list C))) 
         (sst: (list (C * J) * (list R * list (L1 * L2) * list C)))
         (n: nat) : Prop :=
  let ls := map fst ws 
  in forall j: J, InList (firstn n ls) j = true ->
                   AbsSoundness R2L ff2 cs0 ls0 nps ws sst j.             


Definition AbsSoundness_AN {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (ws: list (J * (list R * list C))) (n: nat) : Prop :=
  forall ssts,
    OK _ ssts = mk_schedule_jobs R2L LLf RRf CCf nps rs0 ls0 cs0 ws -> 
  forall sst, In sst ssts -> 
  AbsSoundness_prefixAN R2L ff2 cs0 ls0 nps ws sst n.


Definition AbsSoundness_prefixAN_step {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (cs0: list C)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (ws: list (J * (list R * list C)))
         (sst: (list (C * J) * (list R * list (L1 * L2) * list C)))
         (n: nat) : Prop :=
  let F := AbsSoundness_prefixAN R2L ff2 cs0 ls0 nps ws sst
  in F n -> F (S n).                              

Definition AbsSoundness_AN_step_1 {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (ws: list (J * (list R * list C))) (n: nat) : Prop :=
  let F := AbsSoundness_AN R2L LLf RRf CCf ff2 cs0 rs0 ls0
                           nps ws 
  in F n -> F (S n).                               

Definition AbsSoundness_AN_step_2 {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (ws: list (J * (list R * list C))) (n: nat) : Prop :=
  forall ssts,
    OK _ ssts = mk_schedule_jobs R2L LLf RRf CCf nps rs0 ls0 cs0 ws ->
  (forall sst : list (C * J) * (list R * list (L1 * L2) * list C),
   In sst ssts ->
   AbsSoundness_prefixAN R2L ff2 cs0 ls0 nps ws sst n ->
   AbsSoundness_prefixAN R2L ff2 cs0 ls0 nps ws sst (S n)).

Definition AbsSoundness_AN_step_3 {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (ws: list (J * (list R * list C)))
         (ji: (J * (list R * list C))) : Prop :=
  let j1 := fst ji
  in let ws1 := ws ++ [ji]                 
  in forall ssts,
      OK _ ssts = mk_schedule_jobs R2L LLf RRf CCf nps rs0 ls0 cs0 ws1 ->
     forall sst : list (C * J) * (list R * list (L1 * L2) * list C),
     In sst ssts ->
     (forall j : J,
       InList (map fst ws) j = true ->
       AbsSoundness R2L ff2 cs0 ls0 nps ws sst j) ->
      AbsSoundness R2L ff2 cs0 ls0 nps ws sst j1. 

Definition AbsSoundness_AN_step_4 {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (ws: list (J * (list R * list C)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C))) : Prop :=

  let j1 := fst ji
  in let ws1 := ws ++ [ji]                 
  in forall ssts,
      OK _ ssts = mk_schedule_jobs R2L LLf RRf CCf nps rs0 ls0 cs0 ws1 ->
     forall sst : list (C * J) * (list R * list (L1 * L2) * list C),
     In sst ssts ->
     (forall j : J,
       InList (map fst ws) j = true ->
       AbsSoundness R2L ff2 cs0 ls0 nps ws1 sst j) ->
      AbsSoundness R2L ff2 cs0 ls0 nps ws1 sst j1. 


(**********************************************************************)

Definition nodup_preserve_step {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (ws: list (J * (list R * list C)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C))) : Prop :=

  let j1 := fst ji
  in let ws1 := ws ++ [ji]
  in nodupECond ws1 = true ->
     (forall sst, In sst prf -> nodupECond (fst sst) = true) ->             
     forall sst0 sst1 : list (C * J) * (list R * list (L1 * L2) * list C),
        In sst0 prf ->    
       forall ssts,
         OK _ ssts = schedule_job
                       (schedule_job_aux_opt R2L LLf RRf CCf nps ls0)
                       cs0 prf ji ->
        In sst1 ssts ->
        nodupECond (fst sst1) = true. 

Definition AbsSoundness_preserve {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (nps: list (J * C))
         (ws: list (J * (list R * list C)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C))) : Prop :=
  
  let ws1 := ws ++ [ji]
  in forall sst0 sst1 : list (C * J) * (list R * list (L1 * L2) * list C),
     In sst0 prf ->    
     forall ssts,
       OK _ ssts = schedule_job
                       (schedule_job_aux_opt R2L LLf RRf CCf nps ls0)
                       cs0 prf ji ->
     In sst1 ssts ->
     forall j : J,
          InList (map fst ws) j = true ->
          AbsSoundness R2L ff2 cs0 ls0 nps ws sst0 j -> 
          AbsSoundness R2L ff2 cs0 ls0 nps ws1 sst1 j. 


Definition AbsCoreSoundness_step {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C)))  : Prop :=

     forall sst0 sst : list (C * J) * (list R * list (L1 * L2) * list C),
        In sst0 prf ->    
       forall ssts,
         OK _ ssts = schedule_job
                       (schedule_job_aux_opt R2L LLf RRf CCf nps ls0)
                       cs0 prf ji ->
        In sst ssts ->
        AbsCoreSoundness cs0 sst0 ->
        AbsCoreSoundness cs0 sst. 


Definition AbsSoundness_step {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (cs0: list C)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (ws: list (J * (list R * list C)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C))) : Prop :=
  let j1 := fst ji
  in let ws1 := ws ++ [ji]
  in nodupECond ws1 = true ->
     (forall sst, In sst prf -> nodupECond prf = true) ->             
     forall sst0 sst1 : list (C * J) * (list R * list (L1 * L2) * list C),
        In sst0 prf ->    
       forall ssts,
         OK _ ssts = schedule_job
                       (schedule_job_aux_opt R2L LLf RRf CCf nps ls0)
                       cs0 prf ji ->
        In sst1 ssts ->
        (forall j : J,
          InList (map fst ws) j = true ->
          AbsSoundness R2L ff2 cs0 ls0 nps ws1 sst1 j
          /\ AbsCoreSoundness cs0 sst0) ->
        AbsSoundness R2L ff2 cs0 ls0 nps ws1 sst1 j1. 


(******************************************************************)

Set Nested Proofs Allowed.

Definition NP_wf_state {J R L C} {X1: BDT J} {X5: BDT C}
         (nps: list (J * C))
         (sst : list (C * J) * (list R * list L * list C)) : Prop :=
  let asgs := fst sst 
  in forall c' j', findE nps j' = Some c' ->
                            findE asgs c' = Some j' \/
                            InList (map fst asgs) c' = false.

Definition Some_fst' {T1 T2} (x: option (T1 * T2)) : option T1 :=
                                  match x with
                                  | None => None
                                  | Some y => Some (fst y) end.     


Definition Some_fst {T1 T2 T3} (x: option (T1 * T2 * T3)) : option T1 :=
                                  match x with
                                  | None => None
                                  | Some y => Some (fst (fst y)) end.     

Definition Some_snd {T1 T2 T3} (x: option (T1 * T2 * T3)) : option T2 :=
                                  match x with
                                  | None => None
                                  | Some y => Some (snd (fst y)) end.     


(**************************************************************************)
  
Lemma unoptL_concat_aux_lemma {J I C S: Type}
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C) : forall (c0: C)        
  (ji: J * I) (ls: list (C * J)) (s: S), 
  let FF0 := unoptL (schedule_jtocs_intern F cs ji ls s)
  in let FF1 := unoptL (schedule_jtocs_intern F (c0 :: cs) ji ls s)  
  in FF1 = unoptL [UnpackF F ls ji s c0] ++ FF0.
  intros.
  subst FF0.
  subst FF1.
  unfold UnpackF.
  remember (F ji s c0) as k1.
  destruct k1.
  destruct p.
  unfold schedule_jtocs_intern.
  unfold UnpackF.
  simpl.
  rewrite <- Heqk1; auto.
   
  unfold schedule_jtocs_intern.
  unfold UnpackF.
  simpl.
  rewrite <- Heqk1; auto.
Qed.


Lemma unoptL_In_aux_lemma (K S: Type)    
  (ls : list (list K * S))
  (ops : list (option (list K * S))) :
      ls = unoptL ops -> 
      forall st, In st ls -> In (Some st) ops.
  revert ls.
  induction ops.
  simpl.
  intros.
  rewrite H in H0.
  simpl in H0; auto.
  
  simpl.
  intros.
  destruct a.
  destruct p.
  inversion H; subst.
  clear H1.
  simpl in H0.
  destruct H0.
  left.
  congruence.
  right.
  eapply IHops; eauto.

  right.
  eapply IHops; eauto.
Qed.  

Lemma unoptL_In_aux_lemma_rev (K S: Type)    
  (ls : list (list K * S))
  (ops : list (option (list K * S))) :
      ls = unoptL ops -> 
      forall st, In (Some st) ops -> In st ls.
  revert ls.
  induction ops.
  simpl.
  intros.
  intuition.
  
  simpl.
  intros.
  destruct a.
  inversion H; subst.
  clear H1.
  simpl.
  destruct H0.
  inversion H; subst.
  left; auto.

  right; auto.

  destruct H0.
  inversion H0.
  eapply IHops; eauto.
Qed.  
  

(*******************************************************************)

(* K is a case abstraction on F: either F does not assign, or it
assigns the given core to the given job. Lemma says: the states
(partial assignments) in the unpacking of ssts (the result of trying
to schedule ji from state st0 = (ls,s) on any of the cs cores) are
those obtained by extending st0 with each of the possible assignments
*)
(* Lemma AbsSoundness_schedule_jtocsW_intern_aux_lemma2_di {J I C S: Type} *)
Lemma Characterise_schedule_jtocs {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S)) 
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd,
        OK _ dd = F ji0 s0 c0 ->
        (neg_SRes dd = true \/ (core_SRes dd = Some c0 /\
                       job_SRes dd = fst ji0))) :   
  forall ssts, OK _ ssts =
                    schedule_jtocs F cs ji ls s -> 
      (forall st1, In st1 (Unpack_list ssts) <->
                    exists c xx, In c cs /\
                      OK _ (fst ji, SchedJob _ _ c, xx) = F ji s c /\ 
                        st1 = ((c, fst ji) :: ls, xx)).
Proof.
  unfold job_SRes in K.
  (* induction on the cores *)
  induction cs.
  
  { (* no cores, no scheduled job -> trivial *)
    simpl.
    intros.
    inversion H; subst.
    intuition.
    destruct H0.
    destruct H0.
    intuition.
  }
  
  intros.  
  
  { 
    (* cores a :: cs *)
    intros.
    rename H into ssts_Def.
    unfold schedule_jtocs in ssts_Def.
    simpl in ssts_Def.
    unfold Unpack in ssts_Def.

    remember (F ji s a) as k1.
    destruct ji as [jj1 ii1].
    (*** the last assignment attempt on a was OK *)
    destruct k1 as [p | ].

    (*** it wasn't OK *)
    Focus 2.
    simpl in *.
    inversion ssts_Def.

    (*** it was OK *)
    {-
      destruct p as [p s0].
      destruct p as [j sjust].
      simpl in *.

      generalize Heqk1.
      intro Heqk1A.
      
      (* applies case abstraction on F *)
      eapply K in Heqk1.

      unfold neg_SRes in Heqk1.
      unfold core_SRes in Heqk1.
      simpl in Heqk1.

      remember sjust as sjust1.
      
      (** check the cases of the SJust component of the result of the F
      call on core a *)
      destruct sjust1.

      (** the job has been scheduled *) 
      {+
        destruct Heqk1 as [A1 | A1].
        { inversion A1. }
      
        {
          destruct A1 as [A0 A1].
          inversion A1; subst.
          inversion A0; subst.
          clear A0 H.

          unfold RS_Bind in ssts_Def.

          remember (RS_lift_map
                 (fun c : C =>
                  match F (jj1, ii1) s c with
                  | @OK _ a => RS_Ret (fst a, (ls, snd a))
                  | @Error _ => Error (J * SJust J C * (list (C * J) * S)) 
                  end) cs) as WS.
          
          unfold RS_lift_map in HeqWS.
          simpl in HeqWS.

          unfold RS_Ret in HeqWS.
          destruct WS.
          inversion ssts_Def; subst.

          split.
     
          {
            intros.
            simpl in H.
            destruct H.
  
            econstructor 1 with (x:= a).
            econstructor 1 with (x:= s0).
            inversion H; subst.
            { split. auto. auto. }
  
            { eapply IHcs in H.

              { 
                destruct H as [c1].
                destruct H as [xx1].
                destruct H.
                destruct H0.

                econstructor 1 with (x:=c1).
                econstructor 1 with (x:=xx1).
                split.

                { right; auto. }
                { auto. }
              } 

              auto.
            }
          }

          {
            intros.
            destruct H as [cc1 H].
            destruct H as [xx1 H].
            destruct H as [A1 H].
            destruct H as [A2 A3].
            inversion A3; subst.
            simpl.
            destruct A1.
            {
              inversion H0; subst.
              rewrite <- Heqk1A in A2.
              inversion A2; subst.
              left; auto.
            }
            {
              right.
              eapply IHcs.
              { auto. }
              {
                econstructor 1 with (x:=cc1).
                econstructor 1 with (x:=xx1).
                auto.
              }
            }
          }  
          { inversion ssts_Def. }           
        }
      }
          
      (** the job has not been scheduled *) 
      {+
        unfold RS_Bind in ssts_Def.

        remember (RS_lift_map
                 (fun c : C =>
                  match F (jj1, ii1) s c with
                  | @OK _ a => RS_Ret (fst a, (ls, snd a))
                  | @Error _ =>
                    Error (J * SJust J C * (list (C * J) * S)) 
                  end) cs) as WS.

        unfold RS_Ret in ssts_Def.
        destruct WS.
        inversion ssts_Def; subst.

        split.
        
        {
          intros.
          unfold Unpack_list in H.
          simpl in H.
        
          { eapply IHcs in H.
            

            { 
              destruct H as [c1].
              destruct H as [xx1].
              destruct H.
              destruct H0.
              econstructor 1 with (x:=c1).
              econstructor 1 with (x:=xx1).
              intuition.
            }

            {
              unfold schedule_jtocs.
              rewrite HeqWS.
              reflexivity.
            }
          }  
        }    

        {
          simpl in *.
          intros.
          destruct H as [cc1 H].
          destruct H as [xx1 H].
          destruct H as [A1 H].
          destruct H as [A2 A3].
          inversion A3; subst.
          destruct A1.
          {
            inversion H0; subst.
            rewrite <- Heqk1A in A2.
            inversion A2.
          }
          {
            unfold Unpack_list.
            simpl.
            eapply IHcs.
            { auto. }
            { econstructor 1 with (x:= cc1).
              econstructor 1 with (x:=xx1).
              auto.
            }  
          }          
        }    
        { inversion ssts_Def. } 
      }
    }
}
Qed.          

(**************************************************************)


Lemma In_append_dist_di {T: Type} (v: T) xs ys:   
    (In v (xs ++ ys) <-> (In v xs \/ In v ys)).
  split.
  eapply in_app_or; eauto.
  eapply in_or_app; eauto.
Qed.  

  
Lemma concat_RS_lift_lemma1 {T1 T2: Type}
      (F: T1 -> RS (list T2))
      (G: list T2 -> list T1)
      (P: T1 -> T1 -> Prop)
      (K1: G nil = nil)
      (K2: forall x y, G (x ++ y) = G x ++ G y)
      (ssts1: list T1) (ssts2: list T2) :
  (forall (st1: T1) (ssts2x: list T2),
      OK _ ssts2x = F st1 ->
      forall st1a: T1, In st1a (G ssts2x) <-> P st1 st1a) ->
  OK _ ssts2 = RS_concat (map F ssts1) ->
  forall st1b, In st1b (G ssts2) <->
                 exists st1c: T1, In st1c ssts1 /\ P st1c st1b.
  intros.
  revert H0.
  revert ssts2.
  revert st1b.
  induction ssts1.

  simpl.
  intros.
  inversion H0; subst.
  rewrite K1.
  simpl.
  split; intros.
  intuition.
  destruct H1.
  intuition.

  simpl; intros.
  unfold RS_Bind in H0; simpl in *.

  remember (F a) as X1.
  destruct X1.

  Focus 2.
  inversion H0.

  remember (RS_concat (map F ssts1)) as YS.
  destruct YS.
  inversion H0; subst.

  Focus 2.
  inversion H0.

  clear H0.

  rewrite K2.

  assert (In st1b (G a0 ++ G a1) <-> (In st1b (G a0) \/ In st1b (G a1))) as E2.
  eapply In_append_dist_di.
  
  eapply (iff_trans E2).
  
  split; intros.

  destruct H0.
  specialize (H a a0 HeqX1 st1b).
  econstructor 1 with (x:=a).
  intuition.

  specialize (IHssts1 st1b a1 eq_refl).
  destruct IHssts1.
  eapply H1 in H0.
  destruct H0.
  econstructor 1 with (x:= x).
  intuition.

  specialize (H a a0 HeqX1 st1b).
  destruct H0.
  destruct H0.
  destruct H0.
  inversion H0; subst.
  intuition.

  specialize (IHssts1 st1b a1 eq_refl).
  destruct IHssts1.

  assert (exists st1c : T1, In st1c ssts1 /\ P st1c st1b) as E4.
  econstructor 1 with (x:= x).
  intuition.
  intuition.
Qed.  
  
Lemma unoptL_append_dist {T} (xs ys: list (option T)) :
    unoptL (xs ++ ys) = unoptL xs ++ unoptL ys.
  induction xs.
  simpl; auto.

  simpl.
  destruct a.
  simpl.
  rewrite IHxs; auto.
  rewrite IHxs; auto.
Qed.  

Lemma concat_RS_lift_lemma0 {T1 T2: Type}
      (F: T1 -> RS (list T2))
      (G: T2 -> option T1)
      (P: T1 -> T1 -> Prop) 
      (ssts1: list T1) (ssts2: list T2) :
  (forall (st1: T1) (ssts2x: list T2),
      OK _ ssts2x = F st1 ->
      forall st1a: T1, In st1a (unoptL (map G ssts2x)) <-> P st1 st1a) ->
  OK _ ssts2 = RS_concat (map F ssts1) ->
  forall st1b, In st1b (unoptL (map G ssts2)) <->
                 exists st1c: T1, In st1c ssts1 /\ P st1c st1b.
  intros.
  eapply concat_RS_lift_lemma1 with (G0:= fun x => (unoptL (map G x))); eauto.
  intros.
  rewrite map_app.
  eapply unoptL_append_dist.
Qed.

(*************************************************************)


(* Lemma AbsSoundness_schedule_jtocsW_main_aux_lemma_di2 {J I C S: Type} *)
Lemma Characterise_schedule_job {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (K: forall ji0 c0 s0 dd,
        OK _ dd = F ji0 s0 c0 ->
        (neg_SRes dd = true \/ (core_SRes dd = Some c0 /\
                                  job_SRes dd = fst ji0)))
  (ssts0: list (list (C * J) * S)) 
  (ji: J * I) : 
  (* try to schedule job ji with history ls and state
  s on the cores cs *)  
  forall ssts1, OK _ ssts1 = schedule_job F cs ssts0 ji ->
      (* can't do it: then returns input partial schedule *)       
      (ssts1 = ssts0) \/
      (* otherwise, for each partial schedule it returns, the history
      extends the input history with a new assignment *)            
      (forall st1, In st1 ssts1 <-> 
                     exists st0,
                       In st0 ssts0 /\
                       exists c xx, In c cs /\
                         OK _ (fst ji, SchedJob _ _ c, xx) =
                           F ji (snd st0) c /\ 
                             st1 = ((c, fst ji) :: (fst st0), xx)).
Proof.
  unfold schedule_job.
  intros.
  
  remember (schedule_jall F cs ssts0 ji) as ssts_k1.
  destruct ssts_k1 as [ssts_k0 | ].
  
  Focus 2.
  simpl in H.
  inversion H.
  
  simpl in H.

  remember (all_neg_answers (map snd (map fst ssts_k0))) as cond1. 
  destruct cond1.

  inversion H; subst.
  left; auto.

  right.
  inversion H; subst.
  clear H.

  intros.
  
  unfold schedule_jall in Heqssts_k1.
  unfold Unpack_list. 
  eapply @concat_RS_lift_lemma0 with
      (T1 := (list (C * J) * S)%type)
      (T2 := (J * SJust J C * (list (C * J) * S))%type)
      (F := (fun xx : list (C * J) * S =>
                     schedule_jtocs F cs ji (fst xx) (snd xx)))
      (G := (fun x : J * SJust J C * (list (C * J) * S) =>
               Unpack_base (fst (snd x)) (snd (snd x)) (fst x)))
      (ssts1 := ssts0) 
      (P := fun st0 st1 =>
    (exists (c : C) (xx : S),
     In c cs /\
     OK (J * SJust J C * S) (fst ji, SchedJob J C c, xx) = F ji (snd st0) c /\
     st1 = ((c, fst ji) :: fst st0, xx))); eauto.

  intros.
  assert (In st1a
    (unoptL
       (map
          (fun x : J * SJust J C * (list (C * J) * S) =>
             Unpack_base (fst (snd x)) (snd (snd x)) (fst x)) ssts2x)) =
             In st1a (Unpack_list ssts2x)) as Q1.
  { reflexivity. }
  
  rewrite Q1.

  eapply Characterise_schedule_jtocs; eauto.
Qed.

(*************************************************************)

  
Lemma fold_left_error_lemma1 {J I C S: Type} FF cs ws : (fold_left
       (fun (y : RS (list (list (C * J) * S))) (x : J * I) =>
        match y with
        | @OK _ z => schedule_job FF cs z x
        | @Error _ => Error (list (list (C * J) * S)) 
        end) ws (Error (list (list (C * J) * S))) =
                      Error (list (list (C * J) * S))).
  induction ws.
  simpl; auto.
  simpl.
  rewrite IHws.
  auto.
Qed.
  
(* Lemma fold_schedule_job_aux1_lemma2 {J I C S: Type} *)
Lemma Simplify_schedule_jfold {J I C S: Type}
  (FF: (J * I) -> S -> C -> RS (SRes J C S))
  (K: forall ji0 c0 s0 dd,
        OK _ dd = FF ji0 s0 c0 ->
        (neg_SRes dd = true \/ (core_SRes dd = Some c0 /\
                                  job_SRes dd = fst ji0)))
  (cs: list C) (ws: list (J * I)) (zs: list (list (C * J) * S))
  (ji: (J * I)) :

    schedule_jfold FF cs (ws ++ [ji]) zs = 
    RS_Bind (schedule_jfold FF cs ws zs)
       (fun zs1 => schedule_job FF cs zs1 ji).
(*  forall qs,
    schedule_jfoldW FF cs (ws ++ [ji]) zs = OK _ qs -> 
    RS_Bind (schedule_jfoldW FF cs ws zs)
       (fun zs1 => schedule_jobW FF cs zs1 ji) = OK _ qs. *)
Proof.
  remember (length ws) as n.
  revert zs.
  revert Heqn.
  revert cs ws ji.

  unfold schedule_jfold.
  unfold fold_leftRS.
(*  unfold RS_Bind. *)

  induction n.
  intros.

  assert (ws = nil) as W1.
  eapply length_zero_iff_nil; eauto.

  inversion W1; subst.
  simpl.
  auto.

  intros.

  destruct ws.
(*  rewrite <- H. *)
  simpl.
  reflexivity.

  simpl.

  assert (n = length ws) as L1.
  simpl in Heqn.
  inversion Heqn; subst.
  auto.

  remember (schedule_job FF cs zs p) as W1.
  destruct W1.
  
  specialize (IHn cs ws ji L1 a). 
  
  rewrite IHn.
  reflexivity.

  rewrite fold_left_error_lemma1.
  rewrite fold_left_error_lemma1.
  unfold RS_Bind.
  reflexivity.
Qed.  


(******* ADMITTED *************************************************)

Lemma findE_findER_Some_lemma1 {K V} {X1: BDT K} {X2: BDT V}
      (ls: Env K V) (x: K) (v: V) : 
  findE ls x = Some v ->
  findER ls v = Some x.
Admitted.
  
Lemma findER_findE_Some_lemma1 {K V} {X1: BDT K} {X2: BDT V}
      (ls: Env K V) (x: K) (v: V) : 
  findER ls v = Some x ->
  findE ls x = Some v.
Admitted.


(* BASE RESULT: job unscheduled *)  
(* Lemma LocAbsSoundness_job_step_U_base {J R L C} *)
Lemma Unscheduled_by_schedule_job_aux_opt {J R L C}
      {X1: BDT J} {X5: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L ->
               J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list L)
         (nps: list (J * C))
         (* the overall runqueue *)
         (* (ws: list (J * (list R * list C * B))) *)
         (* the schedule so far *)
         (asgs: list (C * J))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C))
         (* sanity condition on NP jobs and cores *)
         (K0: forall c', findE nps jX = Some c' ->
                              snd jInf = [c']) 
         (* (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c']) *)
         (* CRITICAL: depends on the partial trace (asgs) *)
         (K1: forall c' j', findE nps j' = Some c' ->
                            findE asgs c' = Some j' \/
                            InList (map fst asgs) c' = false)
(*    (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  *)
         (K4: findER asgs jX = None) 
(*    (K5: forall rs, RRf rs [] = rs) *) 
         (* (K6: nodupECond ws = true)  *)
      (* start state info: requests *)  
         (rs0: list R)
      (* ls0 - locks already assigned in the current activation *)
         (ls0: list L) 
      (* start state info: free cores *)
         (cs0: list C) :
     (* the start state *)
     let sst0 := (asgs, (rs0, ls0, cs0))
     in forall (* sst1 : list (C * J) * (list R * list L * list C) *)
              (* (xx : (C * J))
               (ww: (list R * list L * list C)) *)
               (* the jobs in rqueue that have already been processed *)
               (* (ws0: list (J * (list R * list C * B))) *)
               (cc: C),
     (* let ws1 := ws0 ++ [(jX, jInf)] *)
     (* requests of jX *)                   
     let rs_j := fst jInf
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
(*     in let dd2 := match LLf ls_j ls000 ls0 jX with
                   | inl _ => (rs_j, ls_j) | inr _ => (nil, nil) end *)
     (* cores where jX can run *)                
     in let cs_j := snd jInf                
     in forall sres sjust, 
            OK _ sres = schedule_job_aux_opt  
                   R2L LLf RRf proper_deletion
                   nps ls000 (jX, jInf) (rs0, ls0, cs0) cc ->
    sjust = snd (fst sres) ->         
    In cc cs000 ->
    LocAbsCoreSoundness cs000 sst0 cc ->
    neg_SRes sres = true -> 
    (* 1. c is not in the free set (OV 2 3) *)
    (* sjust = TakenCore cc /\ *)
    InList cs0 cc = false \/
    (* 2. jX cannot run on c (OV 1 3) *)    
    (* sjust = BadCore cc /\ *)
    (InList cs0 cc = true /\
     InList cs_j cc = false) \/
    (* 3. jX is preemptible and blocked (OV 1 2) *)            
    (forall j1, sjust = Blocking j1 -> 
                LLf ls_j ls000 ls0 jX = inr j1 /\
                InList cs0 cc = true /\
                InList cs_j cc = true /\ 
                findE nps jX = None).
Proof.
  simpl.
  unfold LocAbsCoreSoundness. 
  intros.
  
  remember jInf as jInf1.
  destruct jInf1 as [rsX csX].

  assert (InList cs000 cc = true) as J4.
  eapply InList_aux; eauto.

  specialize (H2 J4).
  simpl in H2.
  destruct H2 as [I1 I2].
 
  simpl.
  simpl in H.

  remember (InList csX cc) as acX.
  remember (findE nps jX) as jXnp.
  remember (LLf (map R2L rsX) ls000 ls0 jX) as rsatX.
  remember (proper_deletion cc cs0) as Ncs0.

  unfold neg_SRes in H3.
  
  (* is the job an NP one? *)
  destruct jXnp as [cc0 | ].

  (****** 1. jX is NP (rules 3 and 4 out) *)

  remember (T_eqb cc cc0) as eqcc0.
  
  (* is the core cc the one to which the job is pinned? *)
  destruct eqcc0.
  simpl in H.

  (* 1.1. the core is the right one for NP jX (* rules 1 and 2 out *) *)

  symmetry in Heqeqcc0.
  eapply (T_eqb_eq cc cc0) in Heqeqcc0.  
  rewrite Heqeqcc0.
  
  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.1. jX requests are satisfied *)
  
  (* is the core free? *)  
  destruct Ncs0.

  (****** 1.1.1.1. c is free *)
  inversion H; subst.
  simpl in H3.
  congruence.
  
  (****** 1.1.1.2. c is not free *)

  assert (false = InList cs0 cc) as Tmp1.
  { unfold proper_deletion in HeqNcs0.
    remember (InList cs0 cc) as Acs.
    destruct Acs.
    inversion HeqNcs0.
    auto. }

  assert (findE asgs cc0 = Some jX \/
          InList (map fst asgs) cc0 = false) as Tmp2.
  { eapply K1; eauto. }

  destruct Tmp2.
  eapply findE_findER_Some_lemma1 in H2.
  rewrite K4 in H2.
  congruence.
   
  destruct I1.
  rewrite H4 in Tmp1.
  congruence.
  
  rewrite <- Heqeqcc0 in H2.
  rewrite H4 in H2.
  congruence.
  
  (****** 1.1.2. jX requests are not satisfied *)

  simpl.
  
  (* is the core free? *)  
  destruct Ncs0.

  (****** 1.1.2.1. c is free *)
  inversion H; subst.
  simpl in H3.
  congruence.

  (****** 1.1.2.2. c is not free *)

  assert (false = InList cs0 cc) as Tmp1.
  { unfold proper_deletion in HeqNcs0.
    remember (InList cs0 cc) as Acs.
    destruct Acs.
    inversion HeqNcs0.
    auto. }

  assert (findE asgs cc0 = Some jX \/
          InList (map fst asgs) cc0 = false) as Tmp2.
  { eapply K1; eauto. }

  destruct Tmp2.
  eapply findE_findER_Some_lemma1 in H2.
  rewrite K4 in H2.
  congruence.

  destruct I1.
  rewrite H4 in Tmp1.
  congruence.

  rewrite <- Heqeqcc0 in H2.
  rewrite H4 in H2.
  congruence.
  
  (******* 1.2. the core is not the right one for NP job jX 
        (* rules 5 out, either 1 or 2 *) *)

  assert (findE asgs cc0 = Some jX \/
          InList (map fst asgs) cc0 = false) as Tmp0.
  { symmetry in HeqjXnp. 
    eapply K1; eauto. }

  specialize (K0 cc0 eq_refl).

  (* is the core free or not? *)
  destruct I1.
  
  (******** 1.2.1. the core is free   *)
  
  destruct Tmp0.
  eapply findE_findER_Some_lemma1 in H4.
  rewrite K4 in H4.
  congruence.

  simpl in K0.
  rewrite K0 in HeqacX.

  assert (InList [cc0] cc = false) as Tmp0. 
  { simpl.
    remember (T_eq_dec cc0 cc) as Ted.
    destruct Ted.
    simpl.
    rewrite e in Heqeqcc0.
    rewrite T_eqb_refl in Heqeqcc0.
    congruence.
    auto.
  }

  rewrite HeqacX; auto.
  
  remember (InList cs0 cc)  as W.
  destruct W.
  assert (False).
  { eapply I2; auto. }

  intuition.
  left; auto.
     
  (*********** 2. jX is not NP (rules 5 out) *)

(*  rewrite K2 in H. *)
  
  (* is the core good or not for the job? *)
  destruct acX.

  (****** 2.1 core is good for jX (rules 2 out) *)
  
  (* is the core free? *)
  destruct Ncs0.
  
  (****** 2.1.1. c is free (rules 1 out; so it is either 3 or 4) *)

  assert (InList cs0 cc = true) as Tmp0.
  { unfold proper_deletion in HeqNcs0.
    destruct (InList cs0 cc).
    auto.
    inversion HeqNcs0. }
    
  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 2.1.1.1. jX requests are satisfied (so it is 4) *)
  inversion H; subst.
  simpl in H3.
  congruence.

  (****** 2.1.1.2. jX requests are not satisfied (so it is 3) *)

  remember (InList cs0 cc) as W.
  destruct W.

  right.
  right.
  intros.
  inversion H; subst.
  simpl in H2.
  inversion H2; subst.
  auto.

  congruence.
  
  (****** 2.1.2. c is not free (so it is 1) *)

  left.

  assert (InList cs0 cc = false) as Tmp0.
  { unfold proper_deletion in HeqNcs0.
    destruct (InList cs0 cc).
    inversion HeqNcs0.
    auto.
  }  

  intros; auto.
  
  (****** 2.2 core is not good for jX (so it is either 1 or 2) *)

  remember (InList cs0 cc) as W.
  destruct W.

  right.
  left; auto.

  left; auto.
Qed.

(***********************************************************************)

Lemma map_lemma0 {A} (P: A -> Prop) (F: A -> A) (stlist: list A) (st: A) :
        (forall st1, P st1 -> P (F st1)) -> 
        (forall st0, In st0 stlist -> P st0) -> 
        In st (map F stlist) -> P st.
Admitted.
  
Lemma map_option_lemma0 {A} (P: A -> Prop) (F: A -> option A)
        (stlist: list A) (st: A) :
  (forall st1, P st1 ->
               match (F st1) with | Some x => P x | _ => True end) -> 
  (forall st0, In st0 stlist -> P st0) -> 
  In st (unoptL (map F stlist)) -> P st.
Admitted.

Lemma map_lemma {A} (P: A -> Prop) (F: A -> A) (stlist: list A) (st: A) :
        (forall st0 st1, In st0 stlist -> st1 = F st0 -> P st0) -> 
        (forall st, In st (map F stlist) -> P st).
Admitted.
  
Lemma map_option_lemma1 {A} (P: A -> Prop) (F: A -> option A)
        (stlist: list A) (st: A) :
  (forall st0 st1, In st0 stlist -> Some st1 = F st0 -> P st0) -> 
  (forall st, In st (unoptL (map F stlist)) -> P st).
Admitted.

Lemma map_option_lemma {A} (P: A -> Prop) (F: A -> option A)
        (stlist: list A) (st1: A) :
      In st1 (unoptL (map F stlist))
      -> (exists st0, In st0 stlist /\ Some st1 = F st0).
Admitted.

Lemma map_aux_lemma {A} (F: A -> A)
        (stlist: list A) (st1: A) :
      In st1 (map F stlist)
      -> (exists st0, In st0 stlist /\ st1 = F st0).
Admitted.

Lemma intersect_lemma_aux2 {C} {X: BDT C} (cs ls: list C) (c: C) :  
      InList cs c = true ->
      intersect cs ls = [] ->
      InList ls c = false.
Admitted.

Lemma ff_split_aux_lemma {L1 L2 J} {X: BDT J}
         (ff2: list (L1 * L2) -> J -> list (L1 * L2)) 
         (ff4: L1 -> J)
         (K8: forall xs j, ff2 xs j =
                           filter (fun x => T_eqb (ff4 (fst x)) j) xs)
         (ls1 ls2: list (L1 * L2)) (j: J) :
  ff2 (ls1 ++ ls2) j = ff2 ls1 j ++ ff2 ls2 j.
Admitted.


Lemma nodup_preserve_step_lemma {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (ws: list (J * (list R * list C)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C))) (c: C) : 
  nodup_preserve_step R2L LLf RRf CCf cs0 ls0
                      nps ws prf ji.
Admitted.   


Lemma AbsCoreSoundness_step_lemma {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C))) : 
  AbsCoreSoundness_step R2L LLf RRf CCf cs0 ls0 nps prf ji.
Admitted.  
         
(*********************************************************************)

Lemma findE_nodup_concat_aux_lemma {K V} {X: BDT K}
      (ws0 ws1: list (K * V)) (k: K) (v: V) : 
  let ls := ws0 ++ (k,v) :: ws1
  in nodupECond ls = true ->
  findE ls k = Some v.
Admitted.


Lemma proper_deletion_None_aux_lemma {C} {X: BDT C}
      (cs: list C) (c: C) :
        None = proper_deletion c cs -> InList cs c = false.
(*  induction cs.
  simpl; auto.

  unfold proper_deletion.
  simpl; intros.

  destruct (T_eq_dec a c).
  inversion H.
*)  
Admitted.

Lemma proper_deletion_Some_aux_lemma {C} {X: BDT C}
      (cs cs': list C) (c: C) :
        Some cs' = proper_deletion c cs -> InList cs c = true.
(*  induction cs.
  simpl; auto.

  unfold proper_deletion.
  simpl; intros.

  destruct (T_eq_dec a c).
  inversion H.
*)  
Admitted.

Lemma not_in_aux_lemma {C J} {X: BDT C}
      (cs: list (C * J)) (c: C) :
        findE cs c = None -> InList (map fst cs) c = false.
Admitted.


Lemma InList_empty_intersect_lemma {C: Type} {X: BDT C}
      (cs0: list C) (c: C) ls :  
  filter (InList cs0) ls = [] ->
  In c cs0 -> InList ls c = false.
Admitted.  

Lemma InList_lemma_aux1 {A B} {X1: BDT A} {X2: BDT B}
      (ls: list (A * B)) (a: A) :
  InList (map fst ls) a = true ->
  exists b, InList ls (a, b) = true.
Admitted.

Lemma InList_abs_is_running_on_core_lemma {J R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C} 
      (cjZ: list (C * J)) (rsZ: list R) (lsZ: list (L1 * L2)) csZ c (j: J) :
      InList cjZ (c, j) = true ->
      abs_is_running_on_core (cjZ, (rsZ, lsZ, csZ)) j c = true.
Admitted. 

Definition not_blocked {J B R L C}
         (ws: list (J * (list R * list C * B)))         
         (sst: (list (C * J) * (list R * list L * list C)))
         (jj: (J * (list R * list C * B))) : Prop. 
Admitted.

Lemma find_hd_lemma1 {K V} {X: BDT K} (ls: Env K V) (x: K) (v: V) :
  findE ((x,v) :: ls) x = Some v.
Admitted.
  
Lemma find_concat_lemma1 {K V} {X: BDT K} (ls1 ls2: Env K V) (x: K) :
  findE (ls1 ++ ls2) x = match (findE ls1 x) with
                         | Some v => Some v  
                         | _ => findE ls2 x end.
Admitted.
  
Lemma find_nodup_concat_lemma1 {K V} {X: BDT K}
      (ls1 ls2: Env K V) (x: K) (v: V) :
  nodupECond (ls1 ++ ls2) = true ->
  forall v, findE ls2 x = v -> findE ls1 x = None.
Admitted.
  
Lemma find_nodup_prefix_lemma1 {K V} {X: BDT K}
      (ls ls1: Env K V) (x: K) (v: V) :  
  nodupECond ls = true ->
  prefix ls1 ls ->
  nodupECond ls1 = true.
Admitted.  

Lemma concat_hd_lemma1 {A} (ls1 ls2: list A) (x: A) : 
  (ls1 ++ [x]) ++ ls2 = ls1 ++ (x :: ls2).
Admitted.  
  
Lemma find_nodup_lemma3 {K V} {X: BDT K}
      (ls1 ls2 ls: Env K V) (x: K) (v: V) :
  nodupECond ls = true ->
  prefix (ls1 ++ ((x, v) :: ls2)) ls ->
  findE (ls1 ++ ((x, v) :: ls2)) x = Some v.  

  intros.
  eapply find_nodup_prefix_lemma1 in H0; eauto.
  rewrite find_concat_lemma1.

  assert (findE ls1 x = None) as I.
  eapply find_nodup_concat_lemma1; eauto.  
  rewrite I.
  eapply find_hd_lemma1; eauto.
Qed.  

Lemma find_nodup_lemma4 {K V} {X: BDT K}
      (ls1 ls2 ls: Env K V) (x: K) (v: V) :
  nodupECond ls = true ->
  prefix ((ls1 ++ [(x, v)]) ++ ls2) ls ->
  findE ((ls1 ++ [(x, v)]) ++ ls2) x = Some v.  
  rewrite concat_hd_lemma1.
  eapply find_nodup_lemma3; eauto.
Qed.
  
Lemma find_prefix_lemma1 {K V} {X: BDT K}
      (ls1 ls: Env K V) (x: K) (v: V) :
  prefix ls1 ls ->
  findE ls1 x = Some v ->
  findE ls x = Some v.  
Admitted.

Lemma find_nodup_lemma5 {K V} {X: BDT K}
      (ls1 ls2 ls: Env K V) (x: K) (v: V) :
  nodupECond ls = true ->
  prefix (ls1 ++ ((x, v) :: ls2)) ls ->
  findE ls x = Some v.
  intros.
  eapply find_prefix_lemma1; eauto.
  eapply find_nodup_lemma3; eauto.  
Qed.



(* BASE RESULT: job scheduled *)
(* Lemma LocAbsSoundness_job_step_S_base {J R L C} *)
Lemma Scheduled_by_schedule_job_aux_opt {J R L C}
      {X1: BDT J} {X5: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L ->
               J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list L)
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C)))
         (* the schedule so far *)
         (asgs: list (C * J))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd x = [c'])
         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K5: forall rs, RRf rs [] = rs) 
         (K6: nodupECond ws = true)  
      (* start state info: requests *)  
         (rs0: list R)
      (* ls0 - locks already assigned in the current activation *)
         (ls0: list L) 
      (* start state info: free cores *)
         (cs0: list C) :
     (* the start state *)
     let sst0 := (asgs, (rs0, ls0, cs0))
     in forall (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C)))
               (cc: C),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst jInf
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     in let dd2 := match LLf ls_j ls000 ls0 jX with
                   | inl _ => (rs_j, ls_j) | inr _ => (nil, nil) end
     (* cores where jX can run *)                
     in let cs_j := snd jInf                
     in forall xx ww yy, 
            (* Some (xx, ww) *)
            OK _ (xx, SchedJob _ _ yy, ww) = schedule_job_aux_opt  
                   R2L LLf RRf proper_deletion
                   nps ls000 (jX, jInf) (rs0, ls0, cs0) cc ->
    prefix ws1 ws ->
    In cc cs000 ->
    LocAbsCoreSoundness cs000 sst0 cc ->
    (* 4. jX is preemptible, HP-schedulable on c and not blocked (OV 5) *)
    (xx, yy) = (jX, cc) /\    
    (exists ls2, LLf ls_j ls000 ls0 jX = inl ls2 /\
                 InList cs0 cc = true /\
                 InList cs_j cc = true /\
                 findE nps jX = None /\
                 ww = (RRf rs0 rs_j,
                          ls0 ++ ls2,
                          remove T_eq_dec cc cs0)) \/
    (* 5. jX is NP-schedulable on c (OV 4) *)
    (xx, yy) = (jX, cc) /\    
    (findE nps jX = Some cc /\
     InList cs_j cc = true /\   
     ww = (RRf rs0 (fst dd2), ls0 ++ (snd dd2), remove T_eq_dec cc cs0)).
Proof.
  simpl.
  unfold LocAbsCoreSoundness. 
  intros.
  
  remember jInf as jInf1.
  destruct jInf1 as [rsX csX].

  assert (InList cs000 cc = true) as J4.
  eapply InList_aux; eauto.
  
  specialize (H2 J4).
  simpl in H2.
  destruct H2 as [I1 I2].
  
  simpl.
  simpl in H.

  remember (InList csX cc) as acX.
  remember (findE nps jX) as jXnp.
  remember (LLf (map R2L rsX) ls000 ls0 jX) as rsatX.
  remember (proper_deletion cc cs0) as Ncs0.
  
  (* is the job an NP one? *)
  destruct jXnp as [cc0 | ].

  (****** 1. jX is NP (rules 3 and 4 out) *)

  remember (T_eqb cc cc0) as eqcc0.
  
  (* is the core cc the one to which the job is pinned? *)
  destruct eqcc0.

  (* 1.1. the core is the right one for NP jX (* it has to be 5 *) *)
  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [lsA | jA]. 
  
  (****** 1.1.1. jX requests are satisfied *)

  (* is the core free? *)  
  destruct Ncs0.

  (****** 1.1.1.1. c is free *)
  inversion H; subst.
  right.
  split; auto.
  
  symmetry in Heqeqcc0.
  eapply (T_eqb_eq cc cc0) in Heqeqcc0.  
  rewrite Heqeqcc0.

  split; auto.
  simpl.

  (* true, by the semantics of acX (HeqacX, cc good for jX) and HeqjXnp *)  
  assert (snd (rsX, csX) = [cc0]) as J1.
  { eapply K0; eauto.    
    eapply find_nodup_lemma5 with (ls1:=ws0) (ls2:=nil) ; eauto.
   }

  simpl in J1.
  inversion J1; subst.
  simpl.
  split.
  destruct (T_eq_dec cc0 cc0); auto.

  assert (lsA = map R2L rsX) as Tmp1.
  { eapply K3; eauto. } 
  
  assert (l = remove T_eq_dec cc0 cs0) as Tmp2.
  { unfold proper_deletion in HeqNcs0.
    destruct (InList cs0 cc0).
    inversion HeqNcs0; subst; auto.
    inversion HeqNcs0.
  }

  rewrite Tmp1.
  rewrite Tmp2.
  reflexivity.

  (****** 1.1.1.2. c is not free *)
  inversion H.

  (****** 1.1.2. jX requests are not satisfied *)
  simpl.
  
  (* is the core free? *)  
  destruct Ncs0.

  (****** 1.1.2.1. c is free *)
  inversion H; subst.

  right.
  split; auto.
  
  symmetry in Heqeqcc0.
  eapply (T_eqb_eq cc cc0) in Heqeqcc0.  
  rewrite Heqeqcc0.

  split; auto.
  simpl.

  assert (snd (rsX, csX) = [cc0]) as J1.
  { eapply K0; eauto.    
    eapply find_nodup_lemma5 with (ls1:=ws0) (ls2:=nil) ; eauto.
   }

  simpl in J1.
  inversion J1; subst.
  simpl.
  split.
  destruct (T_eq_dec cc0 cc0); auto.

  rewrite K5.
  rewrite app_nil_r.
  
  assert (l = remove T_eq_dec cc0 cs0) as Tmp1.
  { unfold proper_deletion in HeqNcs0.
    destruct (InList cs0 cc0).
    inversion HeqNcs0; subst; auto.
    inversion HeqNcs0.
  }

  rewrite Tmp1; auto.
 
  (****** 1.1.2.2. c is not free *)

  inversion H.

  (******* 1.2. the core is not the right one for NP job jX 
        (* rules 5 out, either 1 or 2 *) *)

  destruct rsatX.
  inversion H.
  inversion H.

  (*********** 2. jX is not NP (rules 5 out) *)
  
  (* is the core good or not for the job? *)
  destruct acX.

  (****** 2.1 core is good for jX (rules 2 out) *)
(*  rewrite K2 in H1. *)
  
  (* is the core free? *)
  destruct Ncs0. 

  (****** 2.1.1. c is free (rules 1 out; so it is either 3 or 4) *)

  assert (InList cs0 cc = true) as Tmp0.
  { unfold proper_deletion in HeqNcs0.
    destruct (InList cs0 cc).
    auto.
    inversion HeqNcs0. }
    
  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 2.1.1.1. jX requests are satisfied (so it is 4) *)
  inversion H; subst.

  left.
  split; auto.
  exists ls1.
  split; eauto.

  split; auto.
  split; auto.
  split; auto.

  assert (l = remove T_eq_dec cc cs0) as Tmp1.
  { unfold proper_deletion in HeqNcs0.
    rewrite Tmp0 in HeqNcs0.
    inversion HeqNcs0.
    auto.
  }  

  rewrite Tmp1; auto.

  (****** 2.1.1.2. jX requests are not satisfied (so it is 3) *)
  rewrite Tmp0.
  inversion H.

  (****** 2.1.2. c is not free (so it is 1) *)

  assert (InList cs0 cc = false) as Tmp0.
  { unfold proper_deletion in HeqNcs0.
    destruct (InList cs0 cc).
    inversion HeqNcs0.
    auto.
  }  
  
  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].
  
  (****** 2.1.2.1. jX requests are satisfied *)
  inversion H.

  (****** 2.1.2.2. jX requests are not satisfied *)
  inversion H.

  (****** 2.2 core is not good for jX (so it is either 1 or 2) *)

  destruct rsatX.
  inversion H.
  inversion H.
Qed.  



(********************************************************************)
(********************************************************************)
(*** NOT USED, SUPERSEDED *************************************)

Lemma AbsSoundness_schedule_jtocs_intern_aux_lemma2 {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S)) 
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd,
        OK _ dd = F ji0 s0 c0 ->
        (neg_SRes dd = true \/ (core_SRes dd = Some c0 /\
                       job_SRes dd = fst ji0))) :   
  forall ssts, OK _ ssts =
                    schedule_jtocs_internS F cs ji ls s -> 
      (forall sst1, In (Some sst1) ssts ->
                    exists c xx, In c cs /\
                      OK _ (fst ji, SchedJob _ _ c, xx) = F ji s c /\ 
                        sst1 = ((c, fst ji) :: ls, xx)).
Proof.
  unfold job_SRes in K.
  induction cs.
  { simpl.
    intros.
    inversion H; subst.
    intuition.
  }  

  { 
    intros.
    rename H into ssts_Def.
    unfold schedule_jtocs_internS in ssts_Def.
    simpl in ssts_Def.
    unfold UnpackS in ssts_Def.
  
    remember (F ji s a) as k1.
    destruct ji as [j1 i1].
    destruct k1 as [p | ].

    {-
      destruct p as [p s0].
      destruct p as [j sjust].
      simpl in *.

      generalize Heqk1.
      intro Heqk1A.
      eapply K in Heqk1.

      unfold neg_SRes in Heqk1.
      unfold core_SRes in Heqk1.
      simpl in Heqk1.

      remember sjust as sjust1.
      destruct sjust1.

      {+ 
        destruct Heqk1 as [A1 | A1].
        { inversion A1. }
      
        {
          destruct A1 as [A0 A1].
          inversion A1; subst.
          inversion A0; subst.
          clear A0 H.

          unfold RS_Bind in ssts_Def.
          unfold RS_lift_map in ssts_Def.
          simpl in ssts_Def.

          remember (fold_right
                 (fun (x : C) (ys : RS (list (option (list (C * J) * S)))) =>
                  RS_Bind
                    match F (j1, i1) s x with
                    | @OK _ a => RS_Ret (UnpackS_base ls a)
                    | @Error _ => Error (option (list (C * J) * S)) 
                    end
                    (fun y1 : option (list (C * J) * S) =>
                     RS_Bind ys
                       (fun y2 : list (option (list (C * J) * S)) =>
                        RS_Ret (y1 :: y2))))
                 (OK (list (option (list (C * J) * S))) []) cs) as WS.

          unfold RS_Ret in ssts_Def.
          destruct WS.
          inversion ssts_Def; subst.
          
          simpl in H0.
          destruct H0.
  
          econstructor 1 with (x:= a).
          econstructor 1 with (x:= s0).
          inversion H; subst.
          { split. auto. auto. }
  
          { eapply IHcs in H.

            { 
              destruct H as [c1].
              destruct H as [xx1].
              destruct H.
              destruct H0.

              econstructor 1 with (x:=c1).
              econstructor 1 with (x:=xx1).
              split.

              { right; auto. }
              { auto. }
            } 

            auto.
          }
          { inversion ssts_Def. } 
          
        }
      }

      {+
        unfold RS_Bind in ssts_Def.

        remember (RS_lift_map
                 (fun c : C =>
                  match F (j1, i1) s c with
                  | @OK _ a => RS_Ret (UnpackS_base ls a)
                  | @Error _ => Error (option (list (C * J) * S)) 
                  end) cs) as WS.

        unfold RS_Ret in ssts_Def.
        destruct WS.
        inversion ssts_Def; subst.
        
        simpl in H0.
        destruct H0.
        inversion H.
        
          { eapply IHcs in H.

            { 
              destruct H as [c1].
              destruct H as [xx1].
              destruct H.
              destruct H0.

              econstructor 1 with (x:=c1).
              econstructor 1 with (x:=xx1).
              split.

              { right; auto. }
              { auto. }
            } 

            auto.
          }
          { inversion ssts_Def. } 
          
      }
   }      

    {-
      simpl in *.
      inversion ssts_Def.
    }
  }
Qed.


Lemma AbsSoundness_schedule_jtocs_intern_aux_lemma2_di {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S)) 
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd,
        OK _ dd = F ji0 s0 c0 ->
        (neg_SRes dd = true \/ (core_SRes dd = Some c0 /\
                       job_SRes dd = fst ji0))) :   
  forall ssts, OK _ ssts =
                    schedule_jtocs_internS F cs ji ls s -> 
      (forall sst1, In (Some sst1) ssts <->
                    exists c xx, In c cs /\
                      OK _ (fst ji, SchedJob _ _ c, xx) = F ji s c /\ 
                        sst1 = ((c, fst ji) :: ls, xx)).
Proof.
  unfold job_SRes in K.
  induction cs.
  { simpl.
    intros.
    inversion H; subst.
    split.
    { intuition. }
    { intros.
      destruct H0.
      destruct H0.
      destruct H0.
      auto.
    }  
  }  

  { 
    intros.
    rename H into ssts_Def.
    unfold schedule_jtocs_internS in ssts_Def.
    simpl in ssts_Def.
    unfold UnpackS in ssts_Def.
  
    remember (F ji s a) as k1.
    destruct ji as [j1 i1].
    destruct k1 as [p | ].

    {-
      destruct p as [p s0].
      destruct p as [j sjust].
      simpl in *.

      generalize Heqk1.
      intro Heqk1A.
      eapply K in Heqk1.

      unfold neg_SRes in Heqk1.
      unfold core_SRes in Heqk1.
      simpl in Heqk1.

      remember sjust as sjust1.
      destruct sjust1.

      {+ 
        destruct Heqk1 as [A1 | A1].
        { inversion A1. }
      
        {
          destruct A1 as [A0 A1].
          inversion A1; subst.
          inversion A0; subst.
          clear A0 H.

          unfold RS_Bind in ssts_Def.
          unfold RS_lift_map in ssts_Def.
          simpl in ssts_Def.

          remember (fold_right
                 (fun (x : C) (ys : RS (list (option (list (C * J) * S)))) =>
                  RS_Bind
                    match F (j1, i1) s x with
                    | @OK _ a => RS_Ret (UnpackS_base ls a)
                    | @Error _ => Error (option (list (C * J) * S)) 
                    end
                    (fun y1 : option (list (C * J) * S) =>
                     RS_Bind ys
                       (fun y2 : list (option (list (C * J) * S)) =>
                        RS_Ret (y1 :: y2))))
                 (OK (list (option (list (C * J) * S))) []) cs) as WS.

          unfold RS_Ret in ssts_Def.
          destruct WS.
          inversion ssts_Def; subst.

          split.
     
          {
            intros.
            simpl in H.
            destruct H.
  
            econstructor 1 with (x:= a).
            econstructor 1 with (x:= s0).
            inversion H; subst.
            { split. auto. auto. }
  
            { eapply IHcs in H.

              { 
                destruct H as [c1].
                destruct H as [xx1].
                destruct H.
                destruct H0.

                econstructor 1 with (x:=c1).
                econstructor 1 with (x:=xx1).
                split.

                { right; auto. }
                { auto. }
              } 

              auto.
            }
          }
          {
            intros.
            destruct H as [cc1 H].
            destruct H as [xx1 H].
            destruct H as [A1 H].
            destruct H as [A2 A3].
            inversion A3; subst.
            simpl.
            destruct A1.
            {
              inversion H0; subst.
              rewrite <- Heqk1A in A2.
              inversion A2; subst.
              left; auto.
            }
            {
              right.
              eapply IHcs.
              { auto. }
              {
                econstructor 1 with (x:=cc1).
                econstructor 1 with (x:=xx1).
                auto.
              }
            }
          }  
          { inversion ssts_Def. }           
        }
      }

      {+
        unfold RS_Bind in ssts_Def.

        remember (RS_lift_map
                 (fun c : C =>
                  match F (j1, i1) s c with
                  | @OK _ a => RS_Ret (UnpackS_base ls a)
                  | @Error _ => Error (option (list (C * J) * S)) 
                  end) cs) as WS.

        unfold RS_Ret in ssts_Def.
        destruct WS.
        inversion ssts_Def; subst.

        split.
        
        {
          intros.  
          simpl in H.
          destruct H.
          inversion H.
        
          { eapply IHcs in H.

            { 
              destruct H as [c1].
              destruct H as [xx1].
              destruct H.
              destruct H0.

              econstructor 1 with (x:=c1).
              econstructor 1 with (x:=xx1).
              split.

              { right; auto. }
              { auto. }
            } 

            auto.
          }
        }
        {
          simpl in *.
          intros.
          destruct H as [cc1 H].
          destruct H as [xx1 H].
          destruct H as [A1 H].
          destruct H as [A2 A3].
          inversion A3; subst.
          destruct A1.
          {
            inversion H0; subst.
            rewrite <- Heqk1A in A2.
            inversion A2.
          }
          {
            right.
            eapply IHcs.
            { auto. }
            { econstructor 1 with (x:= cc1).
              econstructor 1 with (x:=xx1).
              auto.
            }  
          }          
        }    
        { inversion ssts_Def. } 
      }
    }      

    {-
      simpl in *.
      inversion ssts_Def.
    }
  }
Qed.




(*
Lemma AbsSoundness_schedule_jtocs_intern_aux_lemma {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S)) 
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd,
        OK _ dd = F ji0 s0 c0 ->
        (neg_SRes dd = true \/ (core_SRes dd = Some c0 /\
                       fst (fst dd) = (fst ji0)))) :   
  forall sst1 ssts, OK _ (Some sst1 :: ssts) =
                    schedule_jtocs_internS F cs ji ls s -> 
                    exists c xx, In c cs /\
                      OK _ (fst ji, SchedJob _ _ c, xx) = F ji s c /\ 
                        sst1 = ((c, fst ji) :: ls, xx).
Proof.
  induction cs.
  simpl.
  intros.
  inversion H; subst.
  intuition.

  intros.
  unfold schedule_jtocs_internS in H.
  simpl in H.
  unfold UnpackS in H.
  unfold UnpackS_base in H.
  unfold RS_lift_map in H.
  simpl in H.
  unfold RS_Bind in H.

  remember (F ji s a) as W1.
  destruct W1.
  Focus 2.
  congruence.

  destruct a1 as [a1 sA].
  destruct a1 as [j1 jstA].
  simpl in H.

  destruct cs.
  simpl in H.
  destruct jstA.
  unfold RS_Ret in H.
  inversion H; subst.
  
  
Lemma AbsSoundness_schedule_jtocs_intern_aux_lemma {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S)) 
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd,
        OK _ dd = F ji0 s0 c0 ->
        (neg_SRes dd = true \/ (core_SRes dd = Some c0 /\
                       fst (fst dd) = (fst ji0)))) :   
  forall ssts, OK _ ssts = schedule_jtocs_internS F cs ji ls s -> 
      (forall sst1, In (Some sst1) ssts ->
                    exists c xx, In c cs /\
                      OK _ (fst ji, SchedJob _ _ c, xx) = F ji s c /\ 
                        sst1 = ((c, fst ji) :: ls, xx)).
Proof.
  induction cs.
  simpl.
  intros.
  inversion H; subst.
  intuition.

  intros.
  unfold schedule_jtocs_internS in H.
  simpl in H.
  unfold UnpackS in H.
  
  remember (F ji s a) as k1.
  destruct ji as [j1 i1].
  destruct k1.
  
  destruct a0.
  destruct p.
  simpl in *.

  generalize Heqk1.
  intro Heqk1A.
  eapply K in Heqk1.
  destruct Heqk1.
  simpl in H.
  unfold neg_SRes in H1.
  simpl in H1.
  destruct s1.
  congruence.
  
  inversion H.
  unfold Some_fst in H1.
  unfold Some_snd in H1.
  simpl in H1.
  destruct H1.
  inversion H1; subst.
  inversion H2; subst.
  clear H1 H2.
  
  simpl in H0.
  destruct H0.
  
  econstructor 1 with (x:= a).
  econstructor 1 with (x:= s0).
  inversion H; subst.
  intuition.
  
  eapply IHcs in H.

  destruct H as [c1].
  destruct H as [xx1].
  destruct H.
  destruct H0.

  econstructor 1 with (x:=c1).
  econstructor 1 with (x:=xx1).
  split.
  right; auto.
  intuition.
  auto.
  
  simpl in *.
  inversion H; subst.
  simpl in H0.
  destruct H0.
  inversion H.

  eapply IHcs in H.

  destruct H as [c1].
  destruct H as [xx1].
  destruct H.
  destruct H0.

  econstructor 1 with (x:=c1).
  econstructor 1 with (x:=xx1).
  split.
  right; auto.
  intuition.
  auto.
Qed.


Lemma AbsSoundness_schedule_jtocs_intern_aux_lemma {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd,
        dd = F ji0 s0 c0 ->
        (dd = None \/ (Some_fst dd = Some c0 /\
                       Some_snd dd = Some (fst ji0)))) :   
  forall ssts, ssts = schedule_jtocs_intern F cs ji ls s -> 
      (forall sst1, In (Some sst1) ssts ->
           exists c xx, In c cs /\ Some (c, fst ji, xx) = F ji s c /\ 
                        sst1 = ((c, fst ji) :: ls, xx)).
Proof.
  induction cs.
  simpl.
  intros.
  inversion H; subst.
  intuition.

  intros.
  unfold schedule_jtocs_intern in H.
  simpl in H.
  unfold Unpack in H.
  
  remember (F ji s a) as k1.
  destruct ji as [j1 i1].
  destruct k1.
  
  destruct p.
  destruct p.
  simpl in *.

  generalize Heqk1.
  intro Heqk1A.
  eapply K in Heqk1.
  destruct Heqk1.
  inversion H1.
  unfold Some_fst in H1.
  unfold Some_snd in H1.
  simpl in H1.
  destruct H1.
  inversion H1; subst.
  inversion H2; subst.
  clear H1 H2.
  
  simpl in H0.
  destruct H0.
  
  econstructor 1 with (x:= a).
  econstructor 1 with (x:= s0).
  inversion H; subst.
  intuition.
  
  eapply IHcs in H.

  destruct H as [c1].
  destruct H as [xx1].
  destruct H.
  destruct H0.

  econstructor 1 with (x:=c1).
  econstructor 1 with (x:=xx1).
  split.
  right; auto.
  intuition.
  auto.
  
  simpl in *.
  inversion H; subst.
  simpl in H0.
  destruct H0.
  inversion H.

  eapply IHcs in H.

  destruct H as [c1].
  destruct H as [xx1].
  destruct H.
  destruct H0.

  econstructor 1 with (x:=c1).
  econstructor 1 with (x:=xx1).
  split.
  right; auto.
  intuition.
  auto.
Qed.
*)


Lemma In_schedule_jtocs_aux1 {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)
  (ji: J * I) (ls: list (C * J)) (st: S)  
  (ssts ssts0 : list (list (C * J) * S))
  (K0 : OK (list (list (C * J) * S)) ssts = schedule_jtocsS F cs ji ls st)
  (ssts_op : list (option (list (C * J) * S)))
  (sst0 : list (C * J) * S)
  (K1 : sst0 :: ssts0 = unoptL ssts_op)
  (K2 : OK (list (option (list (C * J) * S))) ssts_op =
                schedule_jtocs_internS F cs ji ls st) : 
  forall sst1, In sst1 ssts -> In (Some sst1) ssts_op.

  unfold schedule_jtocsS in K0.
  unfold RS_Ret in K0.

  rewrite <- K2 in K0.
  simpl in K0.
  rewrite <- K1 in K0.

  inversion K0; subst.
  
  intros.
  simpl in H.

  destruct H.
  inversion H; subst.
  eapply unoptL_In_aux_lemma (* with (K:= (J * I)%type) *) ; eauto.

  simpl; left; auto.
  
  eapply unoptL_In_aux_lemma (* with (K:= (J * I)%type) *) ; eauto.

  simpl; right; auto.
Qed.  


Lemma In_schedule_jtocs_aux1_rev {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)
  (ji: J * I) (ls: list (C * J)) (st: S)  
  (ssts ssts0 : list (list (C * J) * S))
  (K0 : OK (list (list (C * J) * S)) ssts = schedule_jtocsS F cs ji ls st)
  (ssts_op : list (option (list (C * J) * S)))
  (sst0 : list (C * J) * S)
  (K1 : sst0 :: ssts0 = unoptL ssts_op)
  (K2 : OK (list (option (list (C * J) * S))) ssts_op =
                schedule_jtocs_internS F cs ji ls st) : 
  forall sst1, In (Some sst1) ssts_op -> In sst1 ssts.

  unfold schedule_jtocsS in K0.
  unfold RS_Ret in K0.

  rewrite <- K2 in K0.
  simpl in K0.
  rewrite <- K1 in K0.

  inversion K0; subst.
  
  intros.
  simpl.

  destruct ssts_op.
  simpl in H.
  intuition.

  destruct o.
  simpl in K1.
  inversion K1; subst.
  simpl in H.
  destruct H.
  inversion H; subst.
  left; auto.

  right.
  eapply unoptL_In_aux_lemma_rev (* with (K:= (J * I)%type) *) ; eauto.
  
  simpl in H.
  destruct H.
  inversion H.

  simpl in K1.
  eapply unoptL_In_aux_lemma_rev in H.
  instantiate (1:=  sst0 :: ssts0) in H; auto.
  auto.
Qed.


(** GOOD *)  
Lemma AbsSoundness_schedule_jtocs_main_aux_lemma {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (K: forall ji0 c0 s0 dd,
        OK _ dd = F ji0 s0 c0 ->
        (neg_SRes dd = true \/ (core_SRes dd = Some c0 /\
                                job_SRes dd = fst ji0)))
    (ji: J * I) (ls: list (C * J)) (s: S) : 
                   (*  /\  Some_fst' (Unpack F ls0 ji0 s0 c0) =
                       Some ((c0, fst ji0) :: ls)))) : *)  
  forall ssts, OK _ ssts = schedule_jtocsS F cs ji ls s -> 
      (ssts = [(ls, s)]) \/
      (forall sst1, In sst1 ssts -> 
                    exists c xx, In c cs /\
                           OK _ (fst ji, SchedJob _ _ c, xx) = F ji s c /\ 
                             sst1 = ((c, fst ji) :: ls, xx)).
Proof.
  unfold schedule_jtocsS.
  intros.
  remember (schedule_jtocs_internS F cs ji ls s) as ssts_k1.
  destruct ssts_k1 as [ssts_k0 | ].
 
  Focus 2.
  simpl in H.
  inversion H.
 
(*  assert (forall sst1, In sst1 ssts -> In (Some sst1) ssts_k0) as A2. *)
  
  assert (forall sst1, In (Some sst1) ssts_k0 ->
                       exists c xx, In c cs /\
                          OK _ (fst ji, SchedJob _ _ c, xx) = F ji s c /\ 
                             sst1 = ((c, fst ji) :: ls, xx)) as A1. 
  
  eapply AbsSoundness_schedule_jtocs_intern_aux_lemma2.
  auto.
  auto.

  remember (unoptL ssts_k0) as sstsK.
  destruct sstsK.
  left; auto.
  simpl in H.
  rewrite <- HeqsstsK in H.
  unfold RS_Ret in H.
  inversion H; subst.
  auto.
  
  assert (forall sst1, In sst1 ssts -> In (Some sst1) ssts_k0) as A2.
  {
    eapply In_schedule_jtocs_aux1; eauto.
    unfold schedule_jtocsS.
    rewrite <- Heqssts_k1.
    auto.    
  }

  right.
  intros.
  eapply A2 in H0.
  eapply A1; eauto.
Qed.


(*
Lemma In_schedule_jtocs_aux1 {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)
  (ji: J * I) (ls: list (C * J)) (s: S)  
  (ssts : list (list (C * J) * S))
  (H : OK (list (list (C * J) * S)) ssts = schedule_jtocsS F cs ji ls s)
  (ssts_k0 : list (option (list (C * J) * S)))
  (Heqssts_k1 : OK (list (option (list (C * J) * S))) ssts_k0 =
                schedule_jtocs_internS F cs ji ls s) : 
  forall sst1, In sst1 ssts <-> In (Some sst1) ssts_k0.

  unfold schedule_jtocsS in H.
  unfold schedule_jtocs_internS in H.
  unfold RS_Ret in H.
  unfold RS_Bind in H.
  unfold RS_lift_map in H.
  
  simpl in H.
    rewrite <- Heqssts_k1 in H.
    simpl in H.
    inversion H; subst.
    intros.

    remember (unoptL ssts_k0) as sstsK.
    destruct sstsK.
    simpl.
    split.
    intro.
    destruct H0.
    inversion H0; subst.
    

    split.
    { intro.
      eapply unoptL_In_aux_lemma (* with (K:= (J * I)%type) *) ; eauto.
      rewrite <- HeqsstsK in H0.
      auto.
    }
    {
      intro.
      rewrite <- HeqsstsK. 
  }
*)  

(* VERY GOOD *)
Lemma AbsSoundness_schedule_jtocs_main_aux_lemma_di {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (K: forall ji0 c0 s0 dd,
        OK _ dd = F ji0 s0 c0 ->
        (neg_SRes dd = true \/ (core_SRes dd = Some c0 /\
                                job_SRes dd = fst ji0)))
    (ji: J * I) (ls: list (C * J)) (s: S) : 
  (* try to schedule job ji with history ls and state
  s on the cores cs *)  
  forall ssts, OK _ ssts = schedule_jtocsS F cs ji ls s ->
      (* can't do it: then returns input partial schedule *)       
      (ssts = [(ls, s)]) \/
      (* otherwise, for each partial schedule it returns, the history
      extends the input history with a new assignment *)            
      (forall sst1, In sst1 ssts <-> 
                    exists c xx, In c cs /\
                           OK _ (fst ji, SchedJob _ _ c, xx) = F ji s c /\ 
                             sst1 = ((c, fst ji) :: ls, xx)).
Proof.
  unfold schedule_jtocsS. 
  intros.
  remember (schedule_jtocs_internS F cs ji ls s) as ssts_k1.

  destruct ssts_k1 as [ssts_k0 | ].
  
  Focus 2.
  simpl in H.
  inversion H.
  
  assert (forall sst1, In (Some sst1) ssts_k0 <->
                       exists c xx, In c cs /\
                          OK _ (fst ji, SchedJob _ _ c, xx) = F ji s c /\ 
                             sst1 = ((c, fst ji) :: ls, xx)) as A1. 
  {
    eapply AbsSoundness_schedule_jtocs_intern_aux_lemma2_di.
    auto.
    auto.
  }
  
  remember (unoptL ssts_k0) as sstsK.
  destruct sstsK.
  left; auto.
  simpl in H.
  rewrite <- HeqsstsK in H.
  unfold RS_Ret in H.
  inversion H; subst.
  auto.
  
  assert (forall sst1, In sst1 ssts <-> In (Some sst1) ssts_k0) as A2.
  {
    split.
    eapply In_schedule_jtocs_aux1; eauto.
    unfold schedule_jtocsS.
    rewrite <- Heqssts_k1.
    auto.    
    eapply In_schedule_jtocs_aux1_rev; eauto.
    unfold schedule_jtocsS.
    rewrite <- Heqssts_k1.
    auto.    
  }    

  right.
  intros.
  split.
  intro.
  eapply A2 in H0.
  eapply A1; eauto.
  
  intro.
  simpl in *.
  rewrite <- HeqsstsK in H.
  unfold RS_Ret in H.
  inversion H; subst.
  clear H.
  eapply A2; eauto.

  eapply A1; eauto.
Qed.  




Lemma concat_RS_lift_lemma {T1 T2: Type}
      (F: T1 -> RS (list T2))
      (G: T2 -> option T1)
      (P: T1 -> list T1 -> Prop) 
      (ssts1: list T1) (ssts2: list T2) :
  (forall st1: T1,       
  (forall ssts2x: list T2, OK _ ssts2x = F st1 ->
     forall st1a: T1,
         In st1a (unoptL (map G ssts2x)) <-> P st1a [st1])) ->
  OK _ ssts2 = RS_concat (map F ssts1) ->
                 forall st1b, In st1b (unoptL (map G ssts2)) <-> P st1b ssts1.
Admitted.

(*
Lemma concat_RS_lift_lemma0 {T1 T2: Type}
      (F: T1 -> RS (list T2))
      (G: T2 -> option T1)
      (P: T1 -> T1 -> Prop) 
      (ssts1: list T1) (ssts2: list T2) :
  (forall (st1: T1) (ssts2x: list T2),
      OK _ ssts2x = F st1 ->
      forall st1a: T1, In st1a (unoptL (map G ssts2x)) <-> P st1 st1a) ->
  OK _ ssts2 = RS_concat (map F ssts1) ->
  forall st1b, In st1b (unoptL (map G ssts2)) <->
                 exists st1c: T1, In st1c ssts1 /\ P st1c st1b.
*)
(*
  intros.
  revert H0.
  revert ssts2.
  revert st1b.
  induction ssts1.

  simpl.
  intros.
  inversion H0; subst.
  simpl.
  split; intros.
  intuition.
  destruct H1.
  intuition.

  destruct ssts2.
  simpl; intros.
  split.
  intuition.
  unfold RS_Bind in H0.

  remember (F a) as X1.
  destruct X1.

  remember (RS_concat (map F ssts1)) as YS.
  destruct YS.
  inversion H0; subst.

  assert (a0 = []) as P0.
  admit.
  assert (a1 = []) as P1.
  admit.

  intro.
  destruct H1 as [st1c].
  destruct H1.
  destruct H1.
  inversion H1; subst.

  specialize (H st1c nil HeqX1 st1b).
  destruct H.
  specialize (H1 H3).
  simpl in H1; auto.

  inversion P1; subst.
  specialize (IHssts1 st1b nil eq_refl).
  destruct IHssts1.
  
  assert (exists st1c : T1, In st1c ssts1 /\ P st1c st1b) as Q3.
  econstructor 1 with (x:=st1c).
  intuition.

  specialize (H6 Q3).
  simpl in H6; auto.

  inversion H0.

  inversion H0.

  (***)

  rename a into aa.
  simpl.
  intros.

  remember (F aa) as X1.
  destruct X1.

  simpl in H0.
  unfold RS_Bind in H0.
  
  remember (RS_concat (map F ssts1)) as YS.
  destruct YS.
  inversion H0; subst.

  Focus 2.
  inversion H0.

  Focus 2.
  simpl in *.
  inversion H0.

  rename a into a1.
  specialize (H aa a1 HeqX1).

  remember (G t) as X2.
  destruct X2.
  simpl.

  Focus 2.
  split.
  intros.
*)


(*
Lemma concat_RS_lift_lemma1 {T1 T2: Type} (P1: T1 -> Prop) (P2: T2 -> Prop)
      (F: T1 -> RS (list T2)) (G1: T2 -> option T2) (G2: T2 -> option T1)
      (ssts0: list T1)
  (ssts2: list T2) :
  (forall st0,       
  (forall ssts1, OK _ ssts1 = F st0 ->
                 forall st1, In st1 (unoptL (map G1 ssts1)) <-> P2 st1)) ->
  OK _ ssts2 = RS_concat (map F ssts0) ->
                 forall st2, In st2 (unoptL (map G2 ssts2)) <-> P1 st2.
Admitted.
*)


Lemma AbsSoundness_schedule_jtocsW_main_aux_lemma_di {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (K: forall ji0 c0 s0 dd,
        OK _ dd = F ji0 s0 c0 ->
        (neg_SRes dd = true \/ (core_SRes dd = Some c0 /\
                                  job_SRes dd = fst ji0)))
  (ssts0: list (list (C * J) * S)) 
  (ji: J * I) : 
  (* try to schedule job ji with history ls and state
  s on the cores cs *)  
  forall ssts1, OK _ ssts1 = schedule_job F cs ssts0 ji ->
      (* can't do it: then returns input partial schedule *)       
      (ssts1 = ssts0) \/
      (* otherwise, for each partial schedule it returns, the history
      extends the input history with a new assignment *)            
      (forall st1, In st1 ssts1 <-> 
                     exists st0 c xx,
                       In st0 ssts0 /\
                       In c cs /\
                         OK _ (fst ji, SchedJob _ _ c, xx) =
                           F ji (snd st0) c /\ 
                             st1 = ((c, fst ji) :: (fst st0), xx)).
Proof.
  unfold schedule_job.
  intros.
  
  remember (schedule_jall F cs ssts0 ji) as ssts_k1.
  destruct ssts_k1 as [ssts_k0 | ].
  
  Focus 2.
  simpl in H.
  inversion H.
  
  simpl in H.

  remember (all_neg_answers (map snd (map fst ssts_k0))) as cond1. 
  destruct cond1.

  inversion H; subst.
  left; auto.

  right.
  inversion H; subst.
  clear H.

  intros.
  
  unfold schedule_jall in Heqssts_k1.
  unfold Unpack_list. 
  eapply @concat_RS_lift_lemma with
      (T1 := (list (C * J) * S)%type)
      (T2 := (J * SJust J C * (list (C * J) * S))%type)
      (F := (fun xx : list (C * J) * S =>
                     schedule_jtocs F cs ji (fst xx) (snd xx)))
      (G := (fun x : J * SJust J C * (list (C * J) * S) =>
               Unpack_base (fst (snd x)) (snd (snd x)) (fst x)))
      (ssts1 := ssts0) 
      (P := fun st1 ssts0 =>
    (exists (st0 : list (C * J) * S) (c : C) (xx : S),
     In st0 ssts0 /\
     In c cs /\
     OK (J * SJust J C * S) (fst ji, SchedJob J C c, xx) = F ji (snd st0) c /\
     st1 = ((c, fst ji) :: fst st0, xx))); eauto.

  intros.
  assert (In st1a
    (unoptL
       (map
          (fun x : J * SJust J C * (list (C * J) * S) =>
             Unpack_base (fst (snd x)) (snd (snd x)) (fst x)) ssts2x)) =
             In st1a (Unpack_list ssts2x)) as Q1.
  { reflexivity. }
  
  rewrite Q1.

  assert ((exists (st2 : list (C * J) * S) (c : C) (xx : S),
     In st2 [st0] /\
     In c cs /\
     OK (J * SJust J C * S) (fst ji, SchedJob J C c, xx) = F ji (snd st2) c /\
       st1a = ((c, fst ji) :: fst st2, xx)) <->
         (exists (c : C) (xx : S),
     In c cs /\
     OK (J * SJust J C * S) (fst ji, SchedJob J C c, xx) = F ji (snd st0) c /\
     st1a = ((c, fst ji) :: fst st0, xx))) as Q2.
  { split; intro.
    destruct H0 as [yy H0].
    destruct H0 as [cc H0].
    destruct H0 as [xx H0].
    destruct H0 as [H0 H1].
    simpl in H0.
    destruct H0.
    inversion H0; subst.
    econstructor 1 with (x:= cc).
    econstructor 1 with (x:= xx).
    intuition.
    intuition.
    destruct H0 as [cc H0].
    destruct H0 as [xx H0].
    destruct H0 as [H0 H1].
    destruct H1 as [H1 H2].
    econstructor 1 with (x:= st0).
    econstructor 1 with (x:= cc).
    econstructor 1 with (x:= xx).
    intuition.
  }

  eapply iff_sym.
  eapply (iff_trans Q2).
  eapply iff_sym.
  eapply Characterise_schedule_jtocs; eauto.
Qed.  
  


(*
  assert ((exists (st2 : list (C * J) * S) (c : C) (xx : S),
     In st2 [st0] /\
     In c cs /\
     OK (J * SJust J C * S) (fst ji, SchedJob J C c, xx) = F ji (snd st2) c /\
       st1a = ((c, fst ji) :: fst st2, xx)) <->
         (exists (c : C) (xx : S),
     In c cs /\
     OK (J * SJust J C * S) (fst ji, SchedJob J C c, xx) = F ji (snd st0) c /\
     st1a = ((c, fst ji) :: fst st0, xx))) as Q2.
  { split; intro.
    destruct H0 as [yy H0].
    destruct H0 as [cc H0].
    destruct H0 as [xx H0].
    destruct H0 as [H0 H1].
    simpl in H0.
    destruct H0.
    inversion H0; subst.
    econstructor 1 with (x:= cc).
    econstructor 1 with (x:= xx).
    intuition.
    intuition.
    destruct H0 as [cc H0].
    destruct H0 as [xx H0].
    destruct H0 as [H0 H1].
    destruct H1 as [H1 H2].
    econstructor 1 with (x:= st0).
    econstructor 1 with (x:= cc).
    econstructor 1 with (x:= xx).
    intuition.
  }

  eapply iff_sym.
  eapply (iff_trans Q2).
  eapply iff_sym.
  eapply AbsSoundness_schedule_jtocsW_intern_aux_lemma2_di; eauto.
Qed.  
*)  

(*************************************************************************)
(***************************************************************************)

(*** GARBAGE ************************************)
(*
        split.
        intros.
        eapply IHcs in H.
        destruct H.
        destruct H.
        destruct H.
        destruct H0.
        econstructor 1 with (x:=x).
        econstructor 1 with (x:=x0).
        intuition.

        unfold schedule_jtocsW.
        rewrite ssts_Def.
        unfold UnpackW.
        unfold RS_lift_map.
        simpl.
        unfold RS_Bind.
        simpl.
        
        unfold RS_Ret in ssts_Def.
        destruct WS.
        inversion ssts_Def; subst.

        unfold UnpackW1_list.
        simpl.
        unfold UnpackW_base.

        
        
        split.
        
        {
          intros.  
          simpl in H.
          destruct H.
          inversion H.
        
          { eapply IHcs in H.

            { 
              destruct H as [c1].
              destruct H as [xx1].
              destruct H.
              destruct H0.

              econstructor 1 with (x:=c1).
              econstructor 1 with (x:=xx1).
              split.

              { right; auto. }
              { auto. }
            } 

            auto.
          }
        }
        {
          simpl in *.
          intros.
          destruct H as [cc1 H].
          destruct H as [xx1 H].
          destruct H as [A1 H].
          destruct H as [A2 A3].
          inversion A3; subst.
          destruct A1.
          {
            inversion H0; subst.
            rewrite <- Heqk1A in A2.
            inversion A2.
          }
          {
            right.
            eapply IHcs.
            { auto. }
            { econstructor 1 with (x:= cc1).
              econstructor 1 with (x:=xx1).
              auto.
            }  
          }          
        }    
        { inversion ssts_Def. } 
      }
    }      




    
    destruct ji as [jj ii].
    simpl in *.

  clear Heqcond1.

  revert Heqssts_k1.
  revert ssts_k0.
  induction ssts0.

  intros.
  simpl in *.
  inversion Heqssts_k1; subst.
  simpl.
  intuition.
  destruct H.
  destruct H.
  destruct H.
  destruct H.
  auto.

  intros.
  simpl in *.
  destruct a as [lst0 s0].
  simpl in *.
  unfold RS_Bind in Heqssts_k1.

  remember (schedule_jtocsW F cs (jj, ii) lst0 s0) as sched0.

  destruct sched0.
  Focus 2.
  inversion Heqssts_k1.

  remember (RS_concat
                   (map
                      (fun xx : list (C * J) * S =>
               schedule_jtocsW F cs (jj, ii) (fst xx) (snd xx)) ssts0))
    as sched2.

  destruct sched2.
  Focus 2.
  inversion Heqssts_k1.

  inversion Heqssts_k1; subst.
  clear Heqssts_k1.
  split.

  intros.
  econstructor 1 with (x:=(lst0, s0)).
  
  
  
  unfold schedule_jtocsW in Heqssts_k1.
  unfold UnpackW in Heqssts_k1.
  
    
  
  unfold all_neg_SJust in H.
  


  unfold schedule_jtocsW.
  unfold UnpackW.
  intros.

  
  
  remember (schedule_jtocs_internS F cs ji ls s) as ssts_k1.
   
*)
(*
Lemma AbsSoundness_schedule_jtocs_intern_aux_lemma2_di {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S)) 
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd,
        OK _ dd = F ji0 s0 c0 ->
        (neg_SRes dd = true \/ (core_SRes dd = Some c0 /\
                       job_SRes dd = fst ji0))) :   
  forall ssts, OK _ ssts =
                    schedule_jtocs_internS F cs ji ls s -> 
      (forall sst1, In (Some sst1) ssts <->
                    exists c xx, In c cs /\
                      OK _ (fst ji, SchedJob _ _ c, xx) = F ji s c /\ 
                        sst1 = ((c, fst ji) :: ls, xx)).
Proof.

*)  
  
(*  
  destruct H0 as [cc1 H0].
  destruct H0 as [xx1 H0].
  destruct H0 as [B1 H0].
  destruct H0 as [B2 B3].
  destruct ji as [j1 i1].

  simpl in *.

  specialize (K (j1, i1) cc1 s (j1, SchedJob J C cc1, xx1) B2).
  destruct K.
  unfold neg_SRes in H.
  simpl in H.
  inversion H.

  simpl in H.
  unfold core_SRes in H.
  unfold job_SRes in H.
  simpl in H.
  destruct H.
  
  unfold schedule_jtocs_internS in Heqssts_k1.
  unfold UnpackS in Heqssts_k1.
  unfold UnpackS_base in Heqssts_k1.
Qed.
*)



(*
(** GOOD *)  
Lemma AbsSoundness_schedule_jtocs_main_aux_lemma {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd,
        dd = F ji0 s0 c0 ->
        (dd = None \/ (Some_fst dd = Some c0 /\
                       Some_snd dd = Some (fst ji0)))) : 
                   (*  /\  Some_fst' (Unpack F ls0 ji0 s0 c0) =
                       Some ((c0, fst ji0) :: ls)))) : *)  
  forall ssts, ssts = schedule_jtocs F cs ji ls s -> 
      (ssts = [(ls, s)]) \/
      (forall sst1, In sst1 ssts -> 
          exists c xx, In c cs /\ Some (c, fst ji, xx) = F ji s c /\ 
                                          sst1 = ((c, fst ji) :: ls, xx)).
Proof.
  unfold schedule_jtocs.
  intros.
  remember (schedule_jtocs_intern F cs ji ls s) as ssts_k0.

  assert (forall sst1, In (Some sst1) ssts_k0 ->
           exists c xx, In c cs /\ Some (c, fst ji, xx) = F ji s c /\ 
                        sst1 = ((c, fst ji) :: ls, xx)) as A1. 
  
  eapply AbsSoundness_schedule_jtocs_intern_aux_lemma.
  auto.
  auto.

  remember (unoptL ssts_k0) as sstsK.
  destruct sstsK.
  left; auto.
  rewrite HeqsstsK in H.
  
  assert (forall sst1, In sst1 ssts -> In (Some sst1) ssts_k0) as A2.
  { rewrite H.
    intros.
    eapply unoptL_In_aux_lemma (* with (K:= (J * I)%type) *) ; eauto.
    rewrite H; auto.
  }

  right.
  intros.
  eapply A2 in H0.
  eapply A1; eauto.
Qed.
*)


(*********************************************************************)

Lemma abs_is_running_simpl_lemma_Old {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
(*  (K: forall ji0 c0 s0 dd,
        dd = F ji0 s0 c0 ->
        (dd = None \/ (Some_fst dd = Some c0 /\
                       Some_snd dd = Some (fst ji0)))) *) :   
  forall ssts, ssts = schedule_jtocsF F cs ji ls s ->
  forall sst1, In sst1 ssts ->  
   (exists c xx, In c cs /\ Some (c, fst ji, xx) = F ji s c /\ 
                                          sst1 = ((c, fst ji) :: ls, xx)) ->
   abs_is_running sst1 (fst ji) = true.                            
Proof.
  unfold abs_is_running.
  intros.
  destruct H1 as [cc0].
  destruct H1 as [xx0].
  destruct H1 as [H1 H2].
  destruct H2 as [H2 H3].
  destruct ji as [j1 i1].
  inversion H3; subst.
  simpl in *.
  clear H4.
  destruct (T_eq_dec j1 j1).
  auto.
  intuition.
Qed.  

Lemma abs_is_running_simpl_lemma2 {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
(*  (K: forall ji0 c0 s0 dd,
        dd = F ji0 s0 c0 ->
        (dd = None \/ (Some_fst dd = Some c0 /\
                       Some_snd dd = Some (fst ji0)))) *) :   
  forall ssts, OK _ ssts = schedule_jtocsS F cs ji ls s ->
  forall sst1, In sst1 ssts ->  
   (exists c xx, In c cs /\ OK _ (fst ji, SchedJob _ _ c, xx) = F ji s c /\ 
                               sst1 = ((c, fst ji) :: ls, xx)) ->
   abs_is_running sst1 (fst ji) = true.                            
Proof.
  unfold abs_is_running.
  intros.
  destruct H1 as [cc0].
  destruct H1 as [xx0].
  destruct H1 as [H1 H2].
  destruct H2 as [H2 H3].
  destruct ji as [j1 i1].
  inversion H3; subst.
  simpl in *.
  clear H4.
  destruct (T_eq_dec j1 j1).
  auto.
  intuition.
Qed.  


(*
Lemma abs_is_running_simpl_lemma2_di {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
(*  (K: forall ji0 c0 s0 dd,
        dd = F ji0 s0 c0 ->
        (dd = None \/ (Some_fst dd = Some c0 /\
                       Some_snd dd = Some (fst ji0)))) *) :   
  forall ssts, OK _ ssts = schedule_jtocsS F cs ji ls s ->
  forall sst1, In sst1 ssts ->  
   ((exists c xx, In c cs /\ OK _ (fst ji, SchedJob _ _ c, xx) = F ji s c /\ 
                               sst1 = ((c, fst ji) :: ls, xx)) <->
    abs_is_running sst1 (fst ji) = true).                            
Proof.
  unfold abs_is_running.
  intros.
  split.
  intros.
  destruct H1 as [cc0].
  destruct H1 as [xx0].
  destruct H1 as [H1 H2].
  destruct H2 as [H2 H3].
  destruct ji as [j1 i1].
  inversion H3; subst.
  simpl in *.
  clear H4.
  destruct (T_eq_dec j1 j1).
  auto.
  intuition.

  intros.
  destruct sst1.
  simpl in H1.
Qed.  
*)


Lemma AbsSoundness_schedule_jtocs_top_aux_lemma {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (K: forall ji0 c0 s0 dd,
        OK _ dd = F ji0 s0 c0 ->
        (neg_SRes dd = true \/ (core_SRes dd = Some c0 /\
                                job_SRes dd = fst ji0)))
    (ji: J * I) (ls: list (C * J)) (s: S) :  
  forall ssts, OK _ ssts = schedule_jtocsS F cs ji ls s -> 
      (ssts = [(ls, s)]) \/
      (forall sst1, In sst1 ssts ->
                    abs_is_running sst1 (fst ji) = true).
  intros.
  generalize H.
  intro A.
  eapply AbsSoundness_schedule_jtocs_main_aux_lemma in H; eauto.

  destruct H.
  left; auto.
  right; intros.
  eapply abs_is_running_simpl_lemma2; eauto. 
Qed.  
  

Lemma map_sst_lemma2 (S0 S1: Type) (P: S0 -> S1 -> Prop)
      (ssched: S0 -> (RS (list S1)))
      (J: forall sts0 sts1 st0 st1, In st0 sts0 -> OK _ sts1 = ssched st0 -> 
                               In st1 sts1 -> P st0 st1)
      (sts0a: list S0)
      (sts1a: list S1)
      (J0: OK _ sts1a = RS_concat (map ssched sts0a))
      (st1a: S1)
      (J1: In st1a sts1a) :
  exists st0a, In st0a sts0a /\ P st0a st1a.
Admitted.

(* MODIFY? *)
Lemma map_sst_lemma3 (S0 S1: Type) (R: list S0 -> list S1 -> Prop)
      (P: S0 -> S1 -> Prop)
      (ssched: S0 -> (RS (list S1)))
      (J: forall sts0 sts1 st0, In st0 sts0 -> OK _ sts1 = ssched st0 -> 
                       R sts0 sts1 \/ forall st1, In st1 sts1 <-> P st0 st1)
      (sts0a: list S0)
      (sts1a: list S1)
      (J0: OK _ sts1a = RS_concat (map ssched sts0a)) :
  R sts0a sts1a \/ 
  forall (st1a: S1) (J1: In st1a sts1a),
  exists st0a, In st0a sts0a /\ P st0a st1a.
Admitted.


(* WITH -> IN *** IT DOES NOT GUARANTEE THAT ALL THE POSSIBILITIES ARE
   EXPLORED.  WITH <-> IT SHOULD WORK. 
   use 
      map_sst_lemma3
      AbsSoundness_schedule_jtocs_main_aux_lemma_di
*)
(*
Lemma AbsSoundness_job_step_lemma {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)
  (K: forall ji0 c0 s0 dd,
        OK _ dd = F ji0 s0 c0 ->
        (neg_SRes dd = true \/ (core_SRes dd = Some c0 /\
                                job_SRes dd = fst ji0)))
  (zs: list (list (C * J) * S))
  (ji: J * I) : 
  forall ssts, OK _ ssts = schedule_jallAS F cs zs ji -> 
      (ssts = zs) \/
      (forall sst1, In sst1 ssts <->   (* *** *)
                    exists sst0, In sst0 zs /\
                     forall ls s,
                       ls = fst sst0 ->
                       s = snd sst0 -> 
                    exists c xx, In c cs /\
                           OK _ (fst ji, SchedJob _ _ c, xx) = F ji s c /\ 
                             sst1 = ((c, fst ji) :: ls, xx)).
Proof.
  unfold schedule_jallAS.
  intros.
  eapply 
  
*)  

(*****************************************************************************)

Lemma map_sst_lemma1 (S: Type) (P: S -> S -> Prop)
      (ssched: S -> (RS (list S)))
      (ks: list S)
      (J: forall k1 sst ssts0, In k1 ks -> OK _ ssts0 = ssched k1 -> 
                               In sst ssts0 -> P k1 sst)
      (ssts: list S)
      (J0: OK _ ssts = RS_concat (map ssched ks))
      (sst: S)
      (J1: In sst ssts) :
  exists k, In k ks /\ P k sst.
Admitted.

Lemma map_sst_lemma (K S: Type) (P: K -> Prop) (ssched: K -> (RS (list S)))
      (ks: list K)
      (J: forall k1, In k1 ks -> P k1)
      (ssts: list S)
      (sst: S)
      (J0: OK _ ssts = RS_concat (map ssched ks))
      (J1: In sst ssts) :
  forall k, In k ks -> P k.
Admitted.

(*  
Lemma AbsSoundness_schedule_jtocs_main_aux_lemma {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd,
        OK _ dd = F ji0 s0 c0 ->
        (neg_SRes dd = true \/ (core_SRes dd = Some c0 /\
                       job_SRes dd = fst ji0))) : 
                   (*  /\  Some_fst' (Unpack F ls0 ji0 s0 c0) =
                       Some ((c0, fst ji0) :: ls)))) : *)  
  forall ssts, OK _ ssts = schedule_jtocsS F cs ji ls s -> 
      (ssts = [(ls, s)]) \/
      (forall sst1, In sst1 ssts -> 
                    exists c xx, In c cs /\
                           OK _ (fst ji, SchedJob _ _ c, xx) = F ji s c /\ 
                             sst1 = ((c, fst ji) :: ls, xx)).
Proof.
*)

(*********************************************************************)







