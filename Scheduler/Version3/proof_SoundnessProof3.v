Require Import Nat.
Require Import ListSet. 
Require Import PeanoNat.
Require Import List.

Require Import utils_BaseAux2.
Require Import utils_EnvAux2.
Require Import utils_Compare2.
Require Import input_ArrivalData2.
Require Import model_DataStruct2.
Require Import model_Policies2.
Require Import lib_DataLib2.
Require Import lib_SchedAuxLib2.
Require Import lang_SchedLib2.
Require Import lang_FuncSpec3.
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
    OK _ ssts = mk_schedule_jobsS R2L LLf RRf CCf nps rs0 ls0 cs0 ws -> 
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
    OK _ ssts = mk_schedule_jobsS R2L LLf RRf CCf nps rs0 ls0 cs0 ws ->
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
      OK _ ssts = mk_schedule_jobsS R2L LLf RRf CCf nps rs0 ls0 cs0 ws1 ->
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
      OK _ ssts = mk_schedule_jobsS R2L LLf RRf CCf nps rs0 ls0 cs0 ws1 ->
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
         OK _ ssts = schedule_job_allSC R2L LLf RRf CCf nps ls0 cs0 prf ji ->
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
         OK _ ssts = schedule_job_allSC R2L LLf RRf CCf nps ls0 cs0 prf ji ->
     In sst1 ssts ->
     forall j : J,
          InList (map fst ws) j = true ->
          AbsSoundness R2L ff2 cs0 ls0 nps ws sst0 j -> 
          AbsSoundness R2L ff2 cs0 ls0 nps ws1 sst1 j. 

(*
Definition LocAbsSoundness_preserve {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) (c: C) : Prop :=

  let ws1 := ws ++ [ji]
  in forall sst0 sst1 : list (C * J) * (list R * list (L1 * L2) * list C),
     In sst0 prf ->    
     In sst1 (schedule_job_on_core
                R2L LLf RRf CCf BBf nps ls0 prf ji c) ->
     forall j : J,
          InList (map fst ws) j = true ->
          LocAbsSoundness R2L ls0 ff2 ff4 nps ws sst0 j c -> 
          LocAbsSoundness R2L ls0 ff2 ff4 nps ws1 sst1 j c.
*)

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
         OK _ ssts = schedule_job_allSC R2L LLf RRf CCf nps ls0 cs0 prf ji ->
        In sst ssts ->
        AbsCoreSoundness cs0 sst0 ->
        AbsCoreSoundness cs0 sst. 

(*
Definition LocAbsCoreSoundness_step {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) (c: C) : Prop :=

     forall sst0 sst : list (C * J) * (list R * list (L1 * L2) * list C),
        In sst0 prf ->    
        In sst (schedule_job_on_core
                  R2L LLf RRf CCf BBf nps ls0 prf ji c) ->
        LocAbsCoreSoundness cs0 sst0 c ->
        LocAbsCoreSoundness cs0 sst c. 


Definition LocAbsCoreSoundness_point {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) (c: C) : Prop :=

     forall sst : list (C * J) * (list R * list (L1 * L2) * list C), 
        In sst (schedule_job_on_core
                  R2L LLf RRf CCf BBf nps ls0 prf ji c) ->
        LocAbsCoreSoundness cs0 sst c. 
*)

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
         OK _ ssts = schedule_job_allSC R2L LLf RRf CCf nps ls0 cs0 prf ji ->
        In sst1 ssts ->
        (forall j : J,
          InList (map fst ws) j = true ->
          AbsSoundness R2L ff2 cs0 ls0 nps ws1 sst1 j
          /\ AbsCoreSoundness cs0 sst0) ->
        AbsSoundness R2L ff2 cs0 ls0 nps ws1 sst1 j1. 
  
(*
Definition LocAbsSoundness_step {J B R L1 L2 C}
           {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (j1: J) (jx: (list R * list C * B)) (c: C) : Prop :=

                (*  in let ws1 := ws ++ [ji] *)              
     findE ws j1 = Some jx -> 
     nodupECond ws = true ->
     (forall sst, In sst prf -> nodupECond prf = true) ->
     In c cs0 -> 
     forall sst1 : list (C * J) * (list R * list (L1 * L2) * list C),    
        In sst1 (schedule_job_on_core
                   R2L LLf RRf CCf BBf nps ls0 prf (j1, jx) c) ->
        (forall j : J,
          InList (map fst ws) j = true ->
          LocAbsSoundness R2L ls0 ff2 ff4 nps ws sst1 j c) ->
        LocAbsSoundness R2L ls0 ff2 ff4 nps ws sst1 j1 c. 
*)

(**********************************************************************)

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

(*
Lemma LocAbsSoundness_preserve_lemma {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) (c: C) : 
  LocAbsSoundness_preserve R2L LLf RRf CCf BBf ls0
                         ff2 ff4 nps ws prf ji c.
Admitted.  

Lemma LocAbsCoreSoundness_step_lemma {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) (c: C) : 
  LocAbsCoreSoundness_step R2L LLf RRf CCf BBf cs0 ls0 nps prf ji c.
Admitted.  

Lemma LocAbsCoreSoundness_point_lemma {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) (c: C) : 
  LocAbsCoreSoundness_point R2L LLf RRf CCf BBf cs0 ls0 nps prf ji c.
Admitted.  
*)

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
         

Lemma fold_schedule_job_aux1_lemma {J R L1 L2 C}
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
         (ji: (J * (list R * list C)))  :
  
  (schedule_job_foldSC R2L LLf RRf CCf nps ls0 cs0 (ws ++ [ji]) prf) =
  RS_Bind (schedule_job_foldSC R2L LLf RRf CCf nps ls0 cs0 ws prf)
  (fun F => schedule_job_allSC R2L LLf RRf CCf nps ls0 cs0 
     F ji).
Admitted.

Lemma findE_nodup_concat_aux_lemma {K V} {X: BDT K}
      (ws0 ws1: list (K * V)) (k: K) (v: V) : 
  let ls := ws0 ++ (k,v) :: ws1
  in nodupECond ls = true ->
  findE ls k = Some v.
Admitted.

(***********************************************)
(*
Lemma small_step_lemma {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X2: BDT C}
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (ls000: list (L1 * L2)) 
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B))) 
         (****)
         (w: (J * (list R * list C * B)))
         (c: C)         
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (asgs: list (C * J)) :
  let sst0 := (asgs, (rs0, ls0, cs0))
  in let P := LocAbsSoundness R2L ls0 ff2 ff4 nps ws                
  in let sst1 := 
         schedule_job_aux_opt R2L LLf RRf CCf BBf nps ls000 w c asgs
                               (rs0, ls0, cs0)
  in let j := fst w
  in P sst0 j c -> P sst1 j c.
  unfold LocAbsSoundness.
  intros.
  unfold schedule_job_aux_list in H0.
  unfold schedule_job_aux_opt in H0.
  destruct w as [j1 pp].
  destruct pp as [pp b1].
  destruct pp as [rs1 cs1].
  
  remember (InList cs1 c) as ac1.
  remember (findE nps j1) as j1np.
  remember (LLf (map R2L rs1) ls000 ls0 j1) as allc1.
  
  destruct ac1.
  destruct j1np.
  simpl in H0, H1.
  admit.

  destruct allc1.
  admit.

  simpl in H0, H1.
  admit.

  simpl in H, H0, H1.
  unfold abs_can_run_on_core in H1.

  admit.
Admitted.
*)  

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

(***********************************************************************)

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

(*
(* the dependency on prf is slightly odd, but apparently not
  problematic. notice in the definition of LocAbsSoundness prf is the
  complete state, not an incremental one.  the fact that the
  dependency is not problematic is down to abs_is_not_preemptible and
  abs_has_been_blocked_by not depending on the state in
  LocAbsSoundness *)
(* MAIN LEMMA STATEMENT *)
Definition LocAbsSoundness_new_step {J B R L1 L2 C}
           {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (j1: J) (jx: (list R * list C * B)) (c: C) : Prop :=

     findE ws j1 = Some jx -> 
     In c cs0 -> 
     forall sst1 : list (C * J) * (list R * list (L1 * L2) * list C),    
        In sst1 (schedule_job_on_core
                   R2L LLf RRf CCf BBf nps ls0 prf (j1, jx) c) ->
        LocAbsSoundness R2L ls0 ff2 ff4 nps ws sst1 j1 c. 
*)
(*
Lemma small_step_lemma_2 {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X2: BDT C}
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (ls000: list (L1 * L2)) 
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B))) 
         (****)
         (w: (J * (list R * list C * B)))
         (c: C)         
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (asgs: list (C * J)) :
  let sst0 := (asgs, (rs0, ls0, cs0))
  in let P := AbsSoundPrefix nps ws 
  in let sst1 := 
         schedule_job_aux_list R2L LLf RRf CCf BBf nps ls000 w c asgs
                               (rs0, ls0, cs0)
  in let j := fst w
  in P sst0 j -> P sst1 j.
Admitted.
*)  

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

(*
Lemma LocAbsSoundness_job_step_lemmaE4_prelim {J B R L C}
      {X1: BDT J} {X5: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L ->
               J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list L)
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the schedule so far *)
         (asgs: list (C * J))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K4: findER asgs jX = None) 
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
     in forall (sst1 : list (C * J) * (list R * list L * list C))
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B)))
               (cc: C),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     in let dd2 := match LLf ls_j ls000 ls0 jX with
                   | inl _ => (rs_j, ls_j) | inr _ => (nil, nil) end
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in prefix ws1 ws ->
        In cc cs000 ->
        sst1 = (schedule_job_aux_list 
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 (jX, jInf) cc asgs (rs0, ls0, cs0)) ->

    LocAbsCoreSoundness cs000 sst0 cc ->    
         (* CRITICAL: depends on the partial trace (asgs) *)
    forall c' j', findE nps j' = Some c' ->
                            findE asgs c' = Some j' \/
                            InList (map fst asgs) c' = false. 


    Proof.
*)

(* BASE RESULT, general (was LocAbsSoundness_job_step_lemmaE4) *)  
(*
Lemma LocAbsSoundness_job_step_gen_base {J B R L C}
      {X1: BDT J} {X5: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L ->
               J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list L)
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the schedule so far *)
         (asgs: list (C * J))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
         (* CRITICAL: depends on the partial trace (asgs) *)
         (K1: forall c' j', findE nps j' = Some c' ->
                            findE asgs c' = Some j' \/
                            InList (map fst asgs) c' = false)
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K4: findER asgs jX = None) 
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
     in forall (sst1 : list (C * J) * (list R * list L * list C))
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B)))
               (cc: C),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     in let dd2 := match LLf ls_j ls000 ls0 jX with
                   | inl _ => (rs_j, ls_j) | inr _ => (nil, nil) end
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in prefix ws1 ws ->
        In cc cs000 ->
        sst1 = (schedule_job_aux_list 
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 (jX, jInf) cc asgs (rs0, ls0, cs0)) ->

    LocAbsCoreSoundness cs000 sst0 cc ->    
    (* 1. c is not in the free set (OV 2 3) *)
    (InList cs0 cc = false /\
     sst1 = sst0) \/
    (* 2. jX cannot run on c (OV 1 3) *)    
    (InList cs0 cc = true /\
     InList cs_j cc = false /\
     sst1 = sst0) \/
    (* 3. jX is preemptible and blocked (OV 1 2) *)            
    (exists j1, LLf ls_j ls000 ls0 jX = inr j1 /\
                InList cs0 cc = true /\
                InList cs_j cc = true /\ 
                findE nps jX = None /\
                sst1 = sst0) \/
    (* 4. jX is preemptible, HP-schedulable on c and not blocked (OV 5) *)
    (exists ls2, LLf ls_j ls000 ls0 jX = inl ls2 /\
                 InList cs0 cc = true /\
                 InList cs_j cc = true /\
                 findE nps jX = None /\
                 sst1 = ((cc, jX) :: asgs,
                         (RRf rs0 rs_j,
                          ls0 ++ ls2,
                          remove T_eq_dec cc cs0))) \/
    (* 5. jX is NP-schedulable on c (OV 4) *)
    (findE nps jX = Some cc /\
     InList cs_j cc = true /\   
     sst1 = ((cc, jX) :: asgs,
             (RRf rs0 (fst dd2), ls0 ++ (snd dd2), remove T_eq_dec cc cs0))).
Proof.
  simpl.
  unfold LocAbsCoreSoundness. 
  intros.
  
  remember jInf as jInf1.
  destruct jInf1 as [qqX bX].
  destruct qqX as [rsX csX].

  assert (InList cs000 cc = true) as J4.
  eapply InList_aux; eauto.

  rename sst1 into sst.
  remember sst as sst1.
  destruct sst1 as [cj3 pp3].
  destruct pp3 as [pp3 cs3].
  destruct pp3 as [req3 lock3].
  
  specialize (H2 J4).
  simpl in H2.
  destruct H2 as [I1 I2].
  
  unfold schedule_job_aux_list in H1.
  unfold schedule_jtr in H1.
  unfold schedule_job_aux_opt in H1.
  unfold cond_opt_sched_output3 in H1.
  simpl.
  simpl in H1.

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

  (* 1.1. the core is the right one for NP jX (* rules 1 and 2 out, 
     it has to be 5 *) *)
  right.
  right.
  right.
  right.
  simpl.

  symmetry in Heqeqcc0.
  eapply (T_eqb_eq cc cc0) in Heqeqcc0.  
  rewrite Heqeqcc0.

  split. auto.
  split.
  
  (* true, by the semantics of acX (HeqacX, cc good for jX) and HeqjXnp *)  
  assert (snd (fst (rsX, csX, bX)) = [cc0]) as J1.
  { eapply K0; eauto.
    eapply find_nodup_lemma5 with (ls1:=ws0) (ls2:=nil) ; eauto.
   }

  simpl in J1.
  inversion J1; subst.
  simpl.
  destruct (T_eq_dec cc0 cc0); auto.
  
  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].
  
  (****** 1.1.1. jX requests are satisfied *)

  (* is the core free? *)  
  destruct Ncs0.

  (****** 1.1.1.1. c is free *)
  simpl in H1.
  inversion H1; subst.
  simpl.

  assert (ls1 = map R2L rsX) as Tmp1.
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
  rewrite H3 in Tmp1.
  congruence.

  rewrite <- Heqeqcc0 in H2.
  rewrite H3 in H2.
  congruence.
  
  (****** 1.1.2. jX requests are not satisfied *)

  simpl.
  
  (* is the core free? *)  
  destruct Ncs0.

  (****** 1.1.2.1. c is free *)
  inversion H1; subst.
  simpl.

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
  rewrite H3 in Tmp1.
  congruence.

  rewrite <- Heqeqcc0 in H2.
  rewrite H3 in H2.
  congruence.

  (******* 1.2. the core is not the right one for NP job jX 
        (* rules 5 out, either 1 or 2 *) *)

  assert (InList cs0 cc = false /\ (cj3, (req3, lock3, cs3)) =
                                   (asgs, (rs0, ls0, cs0)) \/
  InList cs0 cc = true /\
  acX = false /\ (cj3, (req3, lock3, cs3)) = (asgs, (rs0, ls0, cs0))) as Tmp.

  Focus 2.
  intuition.

(********************************************)

  assert (findE asgs cc0 = Some jX \/
          InList (map fst asgs) cc0 = false) as Tmp0.
  { symmetry in HeqjXnp. 
    eapply K1; eauto. }

  assert (snd (fst (rsX, csX, bX)) = [cc0]) as J1.
  { eapply K0; eauto. 
    eapply find_nodup_lemma5 with (ls1:=ws0) (ls2:=nil) ; eauto.
  }

  (* is the core free or not? *)
  destruct I1.
  
  (******** 1.2.1. the core is free   *)
  
  destruct Tmp0.
  eapply findE_findER_Some_lemma1 in H3.
  rewrite K4 in H3.
  congruence.

  simpl in J1.
  rewrite J1 in HeqacX.

  right.
  split; auto.
  split; simpl.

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
  
  destruct rsatX.
  inversion H1; subst.
  auto.
  inversion H1; subst.
  auto.
  
  remember (InList cs0 cc) as Acs2.
  destruct Acs2.
  intuition.
  left.
  split; auto.

  destruct rsatX.
  inversion H1; subst.
  auto.
  inversion H1; subst.
  auto.
     
  (*********** 2. jX is not NP (rules 5 out) *)
  
  (* is the core good or not for the job? *)
  destruct acX.

  (****** 2.1 core is good for jX (rules 2 out) *)
  rewrite K2 in H1.
  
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
  inversion H1; subst.

  right.
  right.
  right.
  left.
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
  inversion H1; subst.

  right.
  right.
  left.

  exists j1.
  auto.
  
  (****** 2.1.2. c is not free (so it is 1) *)

  left.

  assert (InList cs0 cc = false) as Tmp0.
  { unfold proper_deletion in HeqNcs0.
    destruct (InList cs0 cc).
    inversion HeqNcs0.
    auto.
  }  
  
  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].
  
  (****** 2.1.2.1. jX requests are satisfied *)
  inversion H1; subst.
  split; auto.

  (****** 2.1.2.2. jX requests are not satisfied *)
  inversion H1; subst.
  split; auto.

  (****** 2.2 core is not good for jX (so it is either 1 or 2) *)

  assert ( InList cs0 cc = false /\ (cj3, (req3, lock3, cs3)) =
                                    (asgs, (rs0, ls0, cs0)) \/
  InList cs0 cc = true /\
  false = false /\ (cj3, (req3, lock3, cs3)) = (asgs, (rs0, ls0, cs0))) as Tmp.
  
  Focus 2.
  intuition.
  
  destruct Ncs0.

  (******* 2.2.1. core is free (so it is 2) *) 
  
  assert (InList cs0 cc = true) as Tmp0.
  { unfold proper_deletion in HeqNcs0.
    destruct (InList cs0 cc).
    auto.
    inversion HeqNcs0.  
  }

  right.
  split; auto.
  split; auto.

  destruct rsatX; auto.
  
  (******* 2.2.1. core is not free (so it is 1) *) 
  
  assert (InList cs0 cc = false) as Tmp0.
  { unfold proper_deletion in HeqNcs0.
    destruct (InList cs0 cc).
    inversion HeqNcs0.
    auto.
  }

  left.
  split; auto.
  destruct rsatX; auto.
Qed.  
*)

(* BASE RESULT: job unscheduled *)  
Lemma LocAbsSoundness_job_step_U_base {J R L C}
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
    (forall cc1, sjust = TakenCore cc1 ->
    InList cs0 cc = false) \/
    (* 2. jX cannot run on c (OV 1 3) *)    
    (forall cc1, sjust = BadCore cc1 ->
    (InList cs0 cc = true /\
     InList cs_j cc = false)) \/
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

(*  
  rename sst1 into sst.
  remember sst as sst1.
  destruct sst1 as [cj3 pp3].
  destruct pp3 as [pp3 cs3].
  destruct pp3 as [req3 lock3].
*)  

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

(*  
  assert (InList cs0 cc = false /\ (cj3, (req3, lock3, cs3)) =
                                   (asgs, (rs0, ls0, cs0)) \/
  InList cs0 cc = true /\
  acX = false /\ (cj3, (req3, lock3, cs3)) = (asgs, (rs0, ls0, cs0))) as Tmp.

  Focus 2.
  intuition.
*)
(********************************************)

  assert (findE asgs cc0 = Some jX \/
          InList (map fst asgs) cc0 = false) as Tmp0.
  { symmetry in HeqjXnp. 
    eapply K1; eauto. }

  specialize (K0 cc0 eq_refl).

(*  
  assert (snd (fst (rsX, csX, bX)) = [cc0]) as J1.
  { eapply K0; eauto. 
    eapply find_nodup_lemma5 with (ls1:=ws0) (ls2:=nil) ; eauto.
  }
*)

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

(*  
  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].
  
  (****** 2.1.2.1. jX requests are satisfied *)
  auto.

  (****** 2.1.2.2. jX requests are not satisfied *)
  auto.
*)

  (****** 2.2 core is not good for jX (so it is either 1 or 2) *)

  remember (InList cs0 cc) as W.
  destruct W.

  right.
  left; auto.

  left; auto.
Qed.


(* BASE RESULT: job scheduled *)
Lemma LocAbsSoundness_job_step_S_base {J R L C}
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
         (* CRITICAL: depends on the partial trace (asgs) *)
(*         (K1: forall c' j', findE nps j' = Some c' ->
                            findE asgs c' = Some j' \/
                            InList (map fst asgs) c' = false) *)
         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
 (*        (K4: findER asgs jX = None) *)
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
     in forall (* (sst1 : list (C * J) * (list R * list L * list C)) *)
             (*  (xx : (C * J)) *)
             (*  (ww: (list R * list L * list C)) *)
               (* the jobs in rqueue that have already been processed *)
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

(*
Lemma AbsSoundness_schedule_jtocs_intern_aux_lemma2 {J I C S: Type}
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
*)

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
                    | @Error _ n => Error (option (list (C * J) * S)) n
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
                  | @Error _ n => Error (option (list (C * J) * S)) n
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
                    | @Error _ n => Error (option (list (C * J) * S)) n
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
                  | @Error _ n => Error (option (list (C * J) * S)) n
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

(************************************************************************)
  
Lemma unoptL_concat_aux_lemma {J I C S: Type}
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C) : forall (c0: C)        
  (ji: J * I) (ls: list (C * J)) (s: S), 
  let FF0 := unoptL (schedule_jtocs_intern F cs ji ls s)
  in let FF1 := unoptL (schedule_jtocs_intern F (c0 :: cs) ji ls s)  
  in FF1 = unoptL [Unpack F ls ji s c0] ++ FF0.
  intros.
  subst FF0.
  subst FF1.
  unfold Unpack.
  remember (F ji s c0) as k1.
  destruct k1.
  destruct p.
  unfold schedule_jtocs_intern.
  unfold Unpack.
  simpl.
  rewrite <- Heqk1; auto.
   
  unfold schedule_jtocs_intern.
  unfold Unpack.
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


(* K is a case abstraction on F: either F does not assign, or it
assigns the given core to the given job. Lemma says: the states
(partial assignments) in the unpacking of ssts (the result of trying
to schedule ji from state st0 = (ls,s) on any of the cs cores) are
those obtained by extending st0 with each of the possible assignments
*)
Lemma AbsSoundness_schedule_jtocsW_intern_aux_lemma2_di {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> RS (SRes J C S)) 
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd,
        OK _ dd = F ji0 s0 c0 ->
        (neg_SRes dd = true \/ (core_SRes dd = Some c0 /\
                       job_SRes dd = fst ji0))) :   
  forall ssts, OK _ ssts =
                    schedule_jtocsW F cs ji ls s -> 
      (forall st1, In st1 (UnpackW1_list ssts) <->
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
    unfold schedule_jtocsW in ssts_Def.
    simpl in ssts_Def.
    unfold UnpackW in ssts_Def.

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
                  | @Error _ n => Error (J * SJust J C * (list (C * J) * S)) n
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
                  | @Error _ n =>
                    Error (J * SJust J C * (list (C * J) * S)) n
                  end) cs) as WS.

        unfold RS_Ret in ssts_Def.
        destruct WS.
        inversion ssts_Def; subst.

        split.
        
        {
          intros.
          unfold UnpackW1_list in H.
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
              unfold schedule_jtocsW.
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
            unfold UnpackW1_list.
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
  forall ssts1, OK _ ssts1 = schedule_jobW F cs ssts0 ji ->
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
  unfold schedule_jobW.
  intros.
  
  remember (schedule_jallW F cs ssts0 ji) as ssts_k1.
  destruct ssts_k1 as [ssts_k0 | ].
  
  Focus 2.
  simpl in H.
  inversion H.
  
  simpl in H.

  remember (all_neg_SJust (map snd (map fst ssts_k0))) as cond1. 
  destruct cond1.

  inversion H; subst.
  left; auto.

  right.
  inversion H; subst.
  clear H.

  intros.
  
  unfold schedule_jallW in Heqssts_k1.
  unfold UnpackW1_list. 
  eapply @concat_RS_lift_lemma with
      (T1 := (list (C * J) * S)%type)
      (T2 := (J * SJust J C * (list (C * J) * S))%type)
      (F := (fun xx : list (C * J) * S =>
                     schedule_jtocsW F cs ji (fst xx) (snd xx)))
      (G := (fun x : J * SJust J C * (list (C * J) * S) =>
               UnpackW_base (fst (snd x)) (snd (snd x)) (fst x)))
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
             UnpackW_base (fst (snd x)) (snd (snd x)) (fst x)) ssts2x)) =
             In st1a (UnpackW1_list ssts2x)) as Q1.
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
  eapply AbsSoundness_schedule_jtocsW_intern_aux_lemma2_di; eauto.
Qed.  
  


Lemma AbsSoundness_schedule_jtocsW_main_aux_lemma_di2 {J I C S: Type}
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
  forall ssts1, OK _ ssts1 = schedule_jobW F cs ssts0 ji ->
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
  unfold schedule_jobW.
  intros.
  
  remember (schedule_jallW F cs ssts0 ji) as ssts_k1.
  destruct ssts_k1 as [ssts_k0 | ].
  
  Focus 2.
  simpl in H.
  inversion H.
  
  simpl in H.

  remember (all_neg_SJust (map snd (map fst ssts_k0))) as cond1. 
  destruct cond1.

  inversion H; subst.
  left; auto.

  right.
  inversion H; subst.
  clear H.

  intros.
  
  unfold schedule_jallW in Heqssts_k1.
  unfold UnpackW1_list. 
  eapply @concat_RS_lift_lemma0 with
      (T1 := (list (C * J) * S)%type)
      (T2 := (J * SJust J C * (list (C * J) * S))%type)
      (F := (fun xx : list (C * J) * S =>
                     schedule_jtocsW F cs ji (fst xx) (snd xx)))
      (G := (fun x : J * SJust J C * (list (C * J) * S) =>
               UnpackW_base (fst (snd x)) (snd (snd x)) (fst x)))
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
             UnpackW_base (fst (snd x)) (snd (snd x)) (fst x)) ssts2x)) =
             In st1a (UnpackW1_list ssts2x)) as Q1.
  { reflexivity. }
  
  rewrite Q1.

  eapply AbsSoundness_schedule_jtocsW_intern_aux_lemma2_di; eauto.
Qed.


Lemma fold_left_error_lemma1 {J I C S: Type} FF cs ws s : (fold_left
       (fun (y : RS (list (list (C * J) * S))) (x : J * I) =>
        match y with
        | @OK _ z => schedule_jobW FF cs z x
        | @Error _ _ => Error (list (list (C * J) * S)) None
        end) ws (Error (list (list (C * J) * S)) s) =
                      Error (list (list (C * J) * S)) s).
  induction ws.
  simpl; auto.
  simpl.
  rewrite <- IHws.
  f_equal.
Admitted.
  


Lemma fold_schedule_job_aux1_lemma2 {J I C S: Type}
  (FF: (J * I) -> S -> C -> RS (SRes J C S))
  (K: forall ji0 c0 s0 dd,
        OK _ dd = FF ji0 s0 c0 ->
        (neg_SRes dd = true \/ (core_SRes dd = Some c0 /\
                                  job_SRes dd = fst ji0)))
  (cs: list C) (ws: list (J * I)) (zs: list (list (C * J) * S))
  (ji: (J * I)) :

    schedule_jfoldW FF cs (ws ++ [ji]) zs = 
    RS_Bind (schedule_jfoldW FF cs ws zs)
       (fun zs1 => schedule_jobW FF cs zs1 ji).
(*  forall qs,
    schedule_jfoldW FF cs (ws ++ [ji]) zs = OK _ qs -> 
    RS_Bind (schedule_jfoldW FF cs ws zs)
       (fun zs1 => schedule_jobW FF cs zs1 ji) = OK _ qs. *)
Proof.
  remember (length ws) as n.
  revert zs.
  revert Heqn.
  revert cs ws ji.

  unfold schedule_jfoldW.
  unfold fold_leftRS.
(*  unfold RS_Bind. *)

  induction n.
  intros.
  admit.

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

  remember (schedule_jobW FF cs zs p) as W1.
  destruct W1.
  
  specialize (IHn cs ws ji L1 a). 
  
  rewrite IHn.
  reflexivity.

  rewrite fold_left_error_lemma1.
  rewrite fold_left_error_lemma1.
  unfold RS_Bind.
  reflexivity.
Admitted.
  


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


(***************************************************************************)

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
  forall ssts, ssts = schedule_jtocs F cs ji ls s ->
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


(*********************************************************************)
  
Lemma schedule_job_aux_opt_main_prop {J B R L1 L2 C}
      {X1: BDT J} {X5: BDT C} {X4: BDT L1} 
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (K2: forall x, BBf x = true)
         (**)
         (ji : J * (list R * list C * B))
         (jInf : list R * list (L1 * L2) * list C)
         (c0 : C)
         (dd : option (C * J * (list R * list (L1 * L2) * list C))) :
  dd = schedule_job_aux_opt R2L LLf RRf proper_deletion BBf nps ls000
                            ji jInf c0 -> 
  dd = None \/ Some_fst dd = Some c0 /\ Some_snd dd = Some (fst ji).
Proof.
  intros.
  destruct dd; try intuition.
  right.
  unfold schedule_job_aux_opt in H.
  destruct ji as [ji i1].
  destruct i1.
  destruct p0.
  destruct p.
  destruct p.
  destruct jInf.
  destruct p.
  simpl in *.
  unfold cond_opt_sched_output3 in H.
  remember (findE nps ji) as w1.
  destruct w1.
  remember (T_eqb c0 c1) as b1.
  destruct b1.
  remember (LLf (map R2L l) ls000 l3 ji) as rs1.
  destruct rs1.
  remember (proper_deletion c0 l1) as cs1.
  destruct cs1.

  inversion H; subst.
  auto.
  inversion H.
  
  remember (proper_deletion c0 l1) as cs1.
  destruct cs1.
  
  inversion H; subst.
  auto.
  inversion H.
   
  remember (LLf (map R2L l) ls000 l3 ji) as rs1.
  destruct rs1.

  inversion H.
  inversion H.

  remember (LLf (map R2L l) ls000 l3 ji) as rs1.
  destruct rs1.

  destruct (InList l0 c0).
  rewrite K2 in H.
  
  remember (proper_deletion c0 l1) as cs1.
  destruct cs1.

  inversion H; subst.
  auto.
  inversion H.
  inversion H.

  destruct (InList l0 c0).
  rewrite K2 in H.

  inversion H.
  inversion H.
Qed.
  
(**** IMPORTANT **)
Lemma AbsSoundness_job_step_lemma {J B R L1 L2 C}
      {X1: BDT J} {X5: BDT C} {X4: BDT L1}  
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
(*         (ws: list (J * (list R * list C * B))) *)
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
       (* there is no spinning *)
         (K2: forall x, BBf x = true) :
(*  forall (* the jobs in rqueue that have already been processed *)
         (ws0: list (J * (list R * list C * B))),
     let ws1 := ws0 ++ [(jX, jInf)] *)
     (* requests of jX *)                   
     let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in forall asgs rs0 ls0 cs0 ssts,
        let sst0 := (asgs, (rs0, ls0, cs0))                   
        in (* prefix ws1 ws -> *)
           ssts = schedule_job_to_cores  
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 cs000 sst0 (jX, jInf) ->

           (ssts = [sst0] \/
            forall sst1, In sst1 ssts -> abs_is_running sst1 jX = true).
Proof.
  unfold schedule_job_to_cores.
  simpl; intros.
  eapply AbsSoundness_schedule_jtocs_top_aux_lemma with (ji:=(jX,jInf)); eauto.

  intros.
  eapply schedule_job_aux_opt_main_prop; eauto.
Qed.  


(***********************************************************)
(* 
Prove the AbsSoundness property for schedule_job_to_cores. Need to prove 
LocAbsSoundness for schedule_job_aux_opt. Need a veriant of 
LocAbsSoundness_job_step_lemmaE50 for that.
*)

(* new... *)
Lemma LocAbsSoundness_job_step_lemmaE51 {J B R L1 L2 C}
      {X1: BDT J} {X5: BDT C} {X4: BDT L1} 
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K5: forall rs, RRf rs [] = rs)  
         (K6: nodupECond ws = true) 
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J) 
         (W1: forall ls0 ls1 j, LLf ls1 ls000 ls0 jX = inr j ->
                                In j (map ff4 (map fst ls0))
                                \/ In j (map ff4 (map fst ls000)))
         (W2: forall ls0 j, In j (map ff4 (map fst ls0)) ->
              abs_is_blocked_by_hpj R2L ls000 ls0 ff2 ff4 ws jX j = true)
         (W3: forall j, In j (map ff4 (map fst ls000)) ->
              abs_has_been_blocked_by R2L ls000 ff2 ws jX j = true) : 
     forall (* (sst1 : list (C * J) * (list R * list (L1 * L2) * list C)) *)
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B)))
               (cc: C),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in forall asgs rs0 ls0 cs0,
        let sst0 := (asgs, (rs0, ls0, cs0))                   
        in prefix ws1 ws ->
           In cc cs000 ->
           None = (schedule_job_aux_opt 
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 (jX, jInf) (rs0, ls0, cs0) cc) ->

          (* sanity condition on NP jobs and cores *)
          NP_wf_state nps sst0 /\
          (findER asgs jX = None) /\
          (InList cs0 cc = false ->
                 exists j' : J,
                    abs_is_running_on_core sst0 j' cc = true /\
                    abs_has_gteq_priority ws j' jX = true) /\
          LocAbsCoreSoundness cs000 sst0 cc ->    
          LocAbsSoundness R2L ls000 ff2 ff4 nps ws sst0 jX cc. 
Proof.
  unfold LocAbsSoundness.
  intros.
  unfold NP_wf_state in H2.
  destruct H2 as [I1 I2].
  destruct I2 as [I2 I3].
  destruct I3 as [I3 I4].
  simpl in I1.
  eapply LocAbsSoundness_job_step_U_base in H1; eauto.
  
  Focus 2.
  intros.
  eapply K0; eauto.
  eapply find_nodup_lemma5 with (ls1:=ws0) (ls2:=nil) ; eauto.

  destruct H1 as [LRES1 | LRES ].

  {
    destruct LRES1 as [LR1 LR2].
    left.
  
    assert (exists j' : J,
       abs_is_running_on_core (asgs, (rs0, ls0, cs0)) j' cc = true /\
       abs_has_gteq_priority ws j' jX = true ) as LR3.
    eapply I3; eauto.

    destruct LR3 as [j1 LR3].
    destruct LR3 as [LR3 LR4].
    econstructor 1 with (x:=j1).
    split; auto.
  }

  destruct LRES as [LRES2 | LRES ].
  {
    destruct LRES2 as [LR1 LR2].
    unfold abs_can_run_on_core in H4.
    assert (findE ws jX = Some jInf) as A1.
      eapply find_nodup_lemma5; eauto.
    
    rewrite A1 in H4.
    rewrite H4 in LR2.
    congruence.
  }  

  {
    destruct LRES as [j1 LRES3].
    destruct LRES3 as [LR1 LRES3].
    destruct LRES3 as [LR2 LRES3].
    destruct LRES3 as [LR3 LR4].
  (*  destruct LRES3 as [LR4 LR5]. *)
    
    right.
    econstructor 1 with (x:=j1).

    eapply W1 in LR1.
    destruct LR1 as [LR1hp | LR1ar].
    { 
      left.
      simpl.
      eapply W2; eauto.
    }
    {
      right.
      eapply W3; eauto.
    }
  }
Qed.



Lemma LocAbsSoundness_job_step_lemmaE61 {J B R L1 L2 C}
      {X1: BDT J} {X5: BDT C} {X4: BDT L1} 
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K5: forall rs, RRf rs [] = rs)  
         (K6: nodupECond ws = true) 
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J) 
         (W1: forall ls0 ls1 j, LLf ls1 ls000 ls0 jX = inr j ->
                                In j (map ff4 (map fst ls0))
                                \/ In j (map ff4 (map fst ls000)))
         (W2: forall ls0 j, In j (map ff4 (map fst ls0)) ->
              abs_is_blocked_by_hpj R2L ls000 ls0 ff2 ff4 ws jX j = true)
         (W3: forall j, In j (map ff4 (map fst ls000)) ->
              abs_has_been_blocked_by R2L ls000 ff2 ws jX j = true) : 
     forall (* (sst1 : list (C * J) * (list R * list (L1 * L2) * list C)) *)
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B))),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in forall asgs rs0 ls0 cs0 ssts,
        let sst0 := (asgs, (rs0, ls0, cs0))                   
        in prefix ws1 ws ->
           ssts = schedule_job_to_cores 
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 cs000 sst0 (jX, jInf) ->

          (* sanity condition on NP jobs and cores *)
          NP_wf_state nps sst0 /\
          (findER asgs jX = None) /\
          (forall cc, InList cs0 cc = false ->
                 exists j' : J,
                    abs_is_running_on_core sst0 j' cc = true /\
                    abs_has_gteq_priority ws j' jX = true) /\
          forall sst1,
           In sst1 ssts -> 
           AbsCoreSoundness cs000 sst0 ->
           AbsSoundness R2L cs000 ls000 ff2 ff4 nps ws sst1 jX. 
Proof.


(* apply a map_SST... lemma to LocAbsSoundness_job_step_lemmaE51 *)


(********** NOT USED ***********************************************)
(*******************************************************)
Print abs_can_run_on_core.

(* BAD *)
Lemma deep_spec_to_high_spec_1 {J B R L1 L2 C}
      {X1: BDT J} {X5: BDT C} {X4: BDT L1} 
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the schedule so far *)
         (asgs: list (C * J))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
         (K1: forall c' j', findE nps j' = Some c' ->
                            findE asgs c' = Some j' \/
                            InList (map fst asgs) c' = false)
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
(*    (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1) *) 
         (K4: findER asgs jX = None) 
(*         (K5: forall rs, RRf rs [] = rs)  *)
         (K6: nodupECond ws = true)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J) 
       (* start state info: requests *)  
         (rs0: list R)
       (* ls0 - locks already assigned in the current activation *)
         (ls0: list (L1 * L2))          
       (* start state info: free cores *)
         (cs0: list C) :
     (* the start state *)
     let sst0 := (asgs, (rs0, ls0, cs0))
     in forall (sst1 : list (C * J) * (list R * list (L1 * L2) * list C))
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B)))
               (cc: C),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in prefix ws1 ws ->
        In cc cs000 ->
        sst1 = (schedule_job_aux_list 
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 (jX, jInf) cc asgs (rs0, ls0, cs0)) ->

  LocAbsCoreSoundness cs000 sst0 cc ->    
  InList cs0 cc = false ->
  exists j' : J,
     abs_is_running_on_core sst1 j' cc = true /\
     abs_has_gteq_priority ws j' jX = true. 
Admitted.

(* Not useful? *)
Lemma LocAbsSoundness_job_step_lemmaE50 {J B R L1 L2 C}
      {X1: BDT J} {X5: BDT C} {X4: BDT L1} 
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K5: forall rs, RRf rs [] = rs)  
         (K6: nodupECond ws = true)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)  
         (W1: forall ls0 ls1 j, LLf ls1 ls000 ls0 jX = inr j ->
                                In j (map ff4 (map fst ls0))
                                \/ In j (map ff4 (map fst ls000)))
         (W2: forall ls0 j, In j (map ff4 (map fst ls0)) ->
              abs_is_blocked_by_hpj R2L ls000 ls0 ff2 ff4 ws jX j = true)
         (W3: forall j, In j (map ff4 (map fst ls000)) ->
              abs_has_been_blocked_by R2L ls000 ff2 ws jX j = true) :      
     forall (sst1 : list (C * J) * (list R * list (L1 * L2) * list C))
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B)))
               (cc: C),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in forall asgs rs0 ls0 cs0,
        let sst0 := (asgs, (rs0, ls0, cs0))                   
        in prefix ws1 ws ->
           In cc cs000 ->
           sst1 = (schedule_job_aux_list 
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 (jX, jInf) cc asgs (rs0, ls0, cs0)) ->

          (* sanity condition on NP jobs and cores *)
          NP_wf_state nps sst0 /\
        (*  (forall c' j', findE nps j' = Some c' ->
                            findE asgs c' = Some j' \/
                            InList (map fst asgs) c' = false) /\ *)
          (findER asgs jX = None) /\     
          LocAbsCoreSoundness cs000 sst0 cc ->    
          LocAbsSoundness R2L ls000 ff2 ff4 nps ws sst1 jX cc. 

Proof.  
  unfold LocAbsSoundness.
  intros.
  destruct H2 as [K1 H2].
  destruct H2 as [K4 H2].
  
  assert (let sst0 := (asgs, (rs0, ls0, cs0)) 
          in let rs_j := fst (fst jInf)
          in let cs_j := snd (fst jInf)      
          in let ls_j := map R2L rs_j
          in let dd2 := match LLf ls_j ls000 ls0 jX with
                   | inl _ => (rs_j, ls_j) | inr _ => (nil, nil) end    
          in let cs_j := snd (fst jInf) in                
      (* 1. c is not in the free set (OV 2 3) *)
    (InList cs0 cc = false /\
     sst1 = sst0) \/
    (* 2. jX cannot run on c (OV 1 3) *)    
    (InList cs0 cc = true /\
     InList cs_j cc = false /\
     sst1 = sst0) \/
    (* 3. jX is preemptible and blocked (OV 1 2) *)            
    (exists j1, LLf ls_j ls000 ls0 jX = inr j1 /\
                InList cs0 cc = true /\
                InList cs_j cc = true /\ 
                findE nps jX = None /\
                sst1 = sst0) \/
    (* 4. jX is preemptible, HP-schedulable on c and not blocked (OV 5) *)
    (exists ls2, LLf ls_j ls000 ls0 jX = inl ls2 /\
                 InList cs0 cc = true /\
                 InList cs_j cc = true /\
                 findE nps jX = None /\
                 sst1 = ((cc, jX) :: asgs,
                         (RRf rs0 rs_j,
                          ls0 ++ ls2,
                          remove T_eq_dec cc cs0))) \/
    (* 5. jX is NP-schedulable on c (OV 4) *)
    (findE nps jX = Some cc /\
     InList cs_j cc = true /\   
     sst1 = ((cc, jX) :: asgs,
             (RRf rs0 (fst dd2), ls0 ++ (snd dd2), remove T_eq_dec cc cs0))))
       as LRES.

  eapply LocAbsSoundness_job_step_gen_base; eauto.

  destruct LRES as [LRES1 | LRES ].

  {
    destruct LRES1 as [LR1 LR2].
    left.
  
    assert (  exists j' : J,
       abs_is_running_on_core sst1 j' cc = true /\
       abs_has_gteq_priority ws j' jX = true ) as LR3.
    eapply deep_spec_to_high_spec_1; eauto.

    destruct LR3 as [j1 LR3].
    destruct LR3 as [LR3 LR4].
    econstructor 1 with (x:=j1).
    split; auto.
  }
  
  destruct LRES as [LRES2 | LRES ].
  {
    destruct LRES2 as [LR1 LRES2].
    destruct LRES2 as [LR2 LR3].
    unfold abs_can_run_on_core in H4.
    assert (findE ws jX = Some jInf) as A1.
      eapply find_nodup_lemma5; eauto.
    
    rewrite A1 in H4.
    rewrite H4 in LR2.
    congruence.
  }  

  destruct LRES as [LRES3 | LRES ].

  {
    destruct LRES3 as [j1 LRES3].
    destruct LRES3 as [LR1 LRES3].
    destruct LRES3 as [LR2 LRES3].
    destruct LRES3 as [LR3 LRES3].
    destruct LRES3 as [LR4 LR5].
    
    right.
    econstructor 1 with (x:=j1).

    eapply W1 in LR1.
    destruct LR1 as [LR1hp | LR1ar].
    { 
      left.
      rewrite LR5.
      simpl.
      eapply W2; eauto.
    }
    {
      right.
      eapply W3; eauto.
    }
  }

  unfold abs_is_running in H3.
  destruct LRES as [LRES4 | LRES5].
  {
    destruct LRES4 as [ls2 LRES4].
    destruct LRES4 as [LR1 LRES4].
    destruct LRES4 as [LR2 LRES4].
    destruct LRES4 as [LR3 LRES4].
    destruct LRES4 as [LR4 LR5].
    rewrite LR5 in H3.
    simpl in H3.
    destruct (T_eq_dec jX jX).
    congruence.
    congruence.
  }

  {
    destruct LRES5 as [LR1 LRES5].
    destruct LRES5 as [LR2 LR3].
    rewrite LR3 in H3.
    simpl in H3.
    destruct (T_eq_dec jX jX).
    congruence.
    congruence.
  }
Qed.   



  

(******** NOT USED ************************************************)
(*********************************************************************)
(*********************************************************************)

Lemma schedule_jtocs_simpl0_lemma {J I C S: Type}
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C) : forall (c0: C)        
  (ji: J * I) (ls: list (C * J)) (s: S), 
  let FF0 := schedule_jtocs_intern F cs ji ls s
  in let FF1 := schedule_jtocs_intern F (c0 :: cs) ji ls s  
  in match F ji s c0 with
     | Some (xx, s1) => FF1 = (Some (xx :: ls, s1)) :: FF0
     | None => FF1 = None :: FF0 end.
Proof.
  intros.
  subst FF0.
  subst FF1.
  remember (F ji s c0) as k1.
  destruct k1.
  destruct p.
  unfold schedule_jtocs_intern.
  unfold Unpack.
  simpl.
  rewrite <- Heqk1; auto.

  unfold schedule_jtocs_intern.
  unfold Unpack.
  simpl.
  rewrite <- Heqk1; auto.
Qed.


Lemma schedule_jtocs_simpl_lemma {J I C S: Type}
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C) : forall (c0: C)        
  (ji: J * I) (ls: list (C * J)) (s: S), 
  let FF0 := schedule_jtocs_intern F cs ji ls s
  in let FF1 := schedule_jtocs_intern F (c0 :: cs) ji ls s  
  in FF1 = match F ji s c0 with
     | Some (xx, s1) => (Some (xx :: ls, s1)) :: FF0
     | None => None :: FF0 end.
Proof.
  intros.
  subst FF0.
  subst FF1.
  remember (F ji s c0) as k1.
  destruct k1.
  destruct p.
  unfold schedule_jtocs_intern.
  unfold Unpack.
  simpl.
  rewrite <- Heqk1; auto.

  unfold schedule_jtocs_intern.
  unfold Unpack.
  simpl.
  rewrite <- Heqk1; auto.
Qed.


(********************************************************************)

(* Require Import Coq.Program.Equality. *)
  
Lemma LocAbsSoundness_job_step_lemmaE5_aux_abs1a {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd, dd = F ji0 s0 c0 ->
        (dd = None \/ (Some_fst dd = Some c0 /\
                       Some_snd dd = Some (fst ji0)))) :   
  forall ssts, ssts = schedule_jtocs F cs ji ls s -> 
      (forall sst1, In sst1 ssts ->
           sst1 = (ls, s) \/ exists c xx, Some xx = F ji s c /\ 
                                          sst1 = (fst xx :: ls, snd xx)).
Proof.
  induction cs.
  simpl.
  intros.
  inversion H; subst.
  simpl in H0.
  destruct H0.
  intuition.
  intuition.

  intros.
  unfold schedule_jtocs in H.
  unfold unoptL in H.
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
  unfold Some_snd in H1.
  simpl in H1.
  inversion H1; subst.

  simpl in H0.
  destruct H0.

  right.
  econstructor 1 with (x:=a).
  econstructor 1 with (x:=(c, j1, s0)).
  inversion H2; subst.
  inversion H3; subst.
  simpl.
  intuition.

  eapply IHcs in H.

  destruct H.
  intuition.

  right.
  inversion H2; subst.
  inversion H3; subst.
  intuition.
  
  simpl in *.
  unfold schedule_jtocs.
  unfold schedule_jtocs_intern.
  unfold schedule_jtocs_intern in H.
  unfold unoptL.

  revert H.
  remember (fold_right
      (fun (x : option (list (C * J) * S)) (k : list (list (C * J) * S)) =>
       match x with
       | Some y => y :: k
       | None => k
       end) []  (map (Unpack F ls (j1, i1) s) cs)) as k2. 
  intros.

  destruct k2.
  {
     remember (map (Unpack F ls (j1, i1) s) cs) as k3.
     destruct k3.
     simpl in *.
     intuition.
     simpl in *.
     intuition.
  }
  
  auto.

  inversion H; subst.
  simpl in *.
  eapply IHcs in H0.
  auto.
  auto.
Qed.


(*******************************************************************)

Lemma LocAbsSoundness_job_step_lemmaE5_aux_abs1 {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd,
        dd = F ji0 s0 c0 ->
        (dd = None \/ (Some_fst dd = Some c0 /\
                       Some_snd dd = Some (fst ji0)))) :   
  forall ssts, ssts = schedule_jtocs F cs ji ls s -> 
      (forall sst1, In sst1 ssts ->
           sst1 = (ls, s) \/ exists c xx, In c cs /\ Some xx = F ji s c /\ 
                                          sst1 = (fst xx :: ls, snd xx)).
Proof.
  induction cs.
  simpl.
  intros.
  inversion H; subst.
  simpl in H0.
  destruct H0.
  intuition.
  intuition.

  intros.
  unfold schedule_jtocs in H.
  unfold unoptL in H.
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
  unfold Some_snd in H1.
  simpl in H1.
  inversion H1; subst.

  simpl in H0.
  destruct H0.

  right.
  econstructor 1 with (x:=a).
  econstructor 1 with (x:=(c, j1, s0)).
  inversion H2; subst.
  inversion H3; subst.                
  simpl.
  intuition.

  eapply IHcs in H.

  destruct H.
  intuition.

  right.
  destruct H as [c1].
  destruct H as [xx1].
  destruct H.
  destruct H0.

  econstructor 1 with (x:=c1).
  econstructor 1 with (x:=xx1).
  split.
  right; auto.
  intuition.

  simpl in *.
  unfold schedule_jtocs.
  unfold schedule_jtocs_intern.
  unfold schedule_jtocs_intern in H.
  unfold unoptL.

  revert H.
  remember (fold_right
      (fun (x : option (list (C * J) * S)) (k : list (list (C * J) * S)) =>
       match x with
       | Some y => y :: k
       | None => k
       end) [] (map (Unpack F ls (j1, i1) s) cs)) as k2. 
  intros.

  destruct k2.
  {
     remember (map (Unpack F ls (j1, i1) s) cs) as k3.
     destruct k3.
     simpl in *.
     intuition.
     simpl in *.
     intuition.
  }
  
  auto.

  inversion H; subst.
  simpl in *.
  eapply IHcs in H0.
  destruct H0.
  intuition.
  right.
  destruct H as [c1].
  destruct H as [xx1].
  intuition.
  econstructor 1 with (x:=c1).
  econstructor 1 with (x:=xx1).
  split.
  right; auto.
  intuition.
  auto.
Qed.


(******************************************************************)

Lemma transit_lemma1a {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd, dd = F ji0 s0 c0 ->
             (dd = None \/ Some_snd dd = Some (fst ji0))) :   
  forall ssts, ssts = schedule_jtocs F cs ji ls s -> 
  forall sst1, In sst1 ssts ->  
   (exists c xx, Some xx = F ji s c /\ sst1 = (fst xx :: ls, snd xx)) -> 
   abs_is_running sst1 (fst ji) = true.             
  intros.
  unfold abs_is_running.
  destruct sst1.
  destruct H1.
  destruct H1.
  destruct H1.
  simpl.
  inversion H2; subst.
  simpl in *.
  eapply K in H1.
  destruct H1.
  inversion H.
  unfold Some_snd in H.
  inversion H; subst.
  destruct x0.
  simpl.
  destruct (T_eq_dec (snd p) (snd p)).
  auto.
  congruence.
Qed.  


Lemma transit_lemma1 {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd, dd = F ji0 s0 c0 ->
             (dd = None \/ Some_snd dd = Some (fst ji0))) :   
  forall ssts, ssts = schedule_jtocs F cs ji ls s -> 
  forall sst1, In sst1 ssts ->  
   (exists c xx, Some xx = F ji s c /\ sst1 = (fst xx :: ls, snd xx)) -> 
   abs_is_running sst1 (fst ji) = true.             
  intros.
  unfold abs_is_running.
  destruct sst1.
  destruct H1.
  destruct H1.
  destruct H1.
  simpl.
  inversion H2; subst.
  simpl in *.
  eapply K in H1.
  destruct H1.
  inversion H.
  unfold Some_snd in H.
  inversion H; subst.
  destruct x0.
  simpl.
  destruct (T_eq_dec (snd p) (snd p)).
  auto.
  congruence.
Qed.  


Lemma transit_lemma1b {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd, dd = F ji0 s0 c0 ->
             (dd = None \/ Some_snd dd = Some (fst ji0))) :   
  forall ssts, ssts = schedule_jtocs F cs ji ls s -> 
  forall sst1, In sst1 ssts ->  
   (exists c xx, Some xx = F ji s c /\ sst1 = (fst xx :: ls, snd xx)) -> 
   abs_is_running sst1 (fst ji) = true.             
  intros.
  unfold abs_is_running.
  destruct sst1.
  destruct H1.
  destruct H1.
  destruct H1.
  simpl.
  inversion H2; subst.
  simpl in *.
  eapply K in H1.
  destruct H1.
  inversion H.
  unfold Some_snd in H.
  inversion H; subst.
  destruct x0.
  simpl.
  destruct (T_eq_dec (snd p) (snd p)).
  auto.
  congruence.
Qed.





(*********************************************************************)
(**** IMPORTANT ********)
Lemma LocAbsSoundness_job_step_lemmaE5_aux {J B R L1 L2 C}
      {X1: BDT J} {X5: BDT C} {X4: BDT L1} 
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
(*         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K5: forall rs, RRf rs [] = rs)  *)
         (K6: nodupECond ws = true)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)  
         (W1: forall ls0 ls1 j, LLf ls1 ls000 ls0 jX = inr j ->
                                In j (map ff4 (map fst ls0))
                                \/ In j (map ff4 (map fst ls000)))
         (W2: forall ls0 j, In j (map ff4 (map fst ls0)) ->
              abs_is_blocked_by_hpj R2L ls000 ls0 ff2 ff4 ws jX j = true)
         (W3: forall j, In j (map ff4 (map fst ls000)) ->
              abs_has_been_blocked_by R2L ls000 ff2 ws jX j = true) :      
  forall (* (sst1 : list (C * J) * (list R * list (L1 * L2) * list C)) *)
               (xx : (C * J))
               (ww: (list R * list (L1 * L2) * list C))  
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B))),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in forall asgs rs0 ls0 cs0 ssts,
        let sst0 := (asgs, (rs0, ls0, cs0))                   
        in prefix ws1 ws ->
           ssts = schedule_job_to_cores  
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 cs000 sst0 (jX, jInf) ->

           (forall sst1, In sst1 ssts -> abs_is_running sst1 jX = true)
           \/ ssts = [sst0].
Proof.
   unfold schedule_job_to_cores.   
   unfold schedule_jtocs.
   simpl; intros.
   
Print abs_is_running.



(**********************************************************************)

(* No good *)
Lemma LocAbsSoundness_job_step_lemmaE5_aux_abs222 {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd,
        dd = F ji0 s0 c0 ->
        (dd = None \/ (Some_fst dd = Some c0 /\
                       Some_snd dd = Some (fst ji0)))) :   
  forall ssts, ssts = schedule_jtocs F cs ji ls s -> 
      (ssts = [(ls, s)]) \/
      (forall sst1, In sst1 ssts -> 
          exists c xx, In c cs /\ Some (c, fst ji, xx) = F ji s c /\ 
                                          sst1 = ((c, fst ji) :: ls, xx)).
Proof.
  induction cs.
  unfold schedule_jtocs.
  unfold unoptL.
  simpl.
  intros.
  left.
  intros.
  inversion H; subst.
  simpl in H0.
  destruct H0; intuition.
  
  remember (schedule_jtocs_intern F cs ji ls s) as k1.
  intros.
  unfold schedule_jtocs in H.
(*  unfold schedule_jtocs in IHcs. *)

  remember (schedule_jtocs F cs ji ls s) as k0. 
  specialize (IHcs k0 eq_refl). 
  
  rewrite schedule_jtocs_simpl_lemma in H.

  (* DELAY !!!!!!!!!!!!!!!!! *)

  generalize H.
  intro K1.
  
  unfold unoptL in H.
  unfold unoptL in IHcs.
  
  remember (F ji s a) as k2.
  destruct k2.

  remember (fold_right
          (fun (x : option (list (C * J) * S)) (k : list (list (C * J) * S))
           => match x with
              | Some y => y :: k
              | None => k
              end) []
          (let (xx, s1) := p in
           Some (xx :: ls, s1) :: schedule_jtocs_intern F cs ji ls s)) as k3.
  destruct p.
  destruct p.
  simpl in *.
  destruct k3.
  left; auto.
(*  admit. (* from Heqk3 *) *)

  revert Heqk0.
  inversion Heqk3; subst.
  clear Heqk3.
  intro Heqk0.

  remember (fold_right
           (fun (x : option (list (C * J) * S)) (k : list (list (C * J) * S))
            => match x with
               | Some y => y :: k
               | None => k
               end) [] (schedule_jtocs_intern F cs ji ls s)) as k4.

  generalize Heqk2.
  intro Heqk2a.

  eapply K in Heqk2a.
  destruct Heqk2a.
  inversion H.

  destruct H.
  unfold Some_fst in H.
  unfold Some_snd in H0.

  revert Heqk4.
  inversion H; subst.
  inversion H0; subst.
  clear H H0.
  intro Heqk4.

  destruct k4.

  right. 
  simpl; intros.

  destruct H.
  econstructor 1 with (x:= a).
  econstructor 1 with (x:=s0).
  
  split.
  left; auto.
  intuition.
  intuition.

  destruct IHcs.
  unfold schedule_jtocs in H.
Admitted.
(*  
  specialize (IHcs (p :: k4) eq_refl).

  destruct IHcs.
  inversion H; subst.
*)  

  
Lemma LocAbsSoundness_job_step_lemmaE5_aux_abs2222 {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd ls0,
        dd = F ji0 s0 c0 ->
        (dd = None \/ (Some_fst dd = Some c0 /\
                       Some_snd dd = Some (fst ji0))) /\
                       Some_fst' (Unpack F ls0 ji0 s0 c0) =
                       Some ((c0, fst ji0) :: ls)) :   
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
  
  eapply LocAbsSoundness_job_step_lemmaE5_aux_abs2.
  admit.
  auto.

  remember (unoptL ssts_k0) as sstsK.
  destruct sstsK.
  left; auto.
  rewrite HeqsstsK in H.
  
  assert (forall sst1, In sst1 ssts -> In (Some sst1) ssts_k0) as A2.
  { rewrite H.
    intros.
    admit.
  }

  right.
  intros.
  eapply A2 in H0.
  eapply A1; eauto.
Admitted.





  (*
  unfold schedule_jtocs.

  remember (unoptL (schedule_jtocs_intern F cs ji ls s)) as k0.
  destruct k0.
  left; auto.

  intros.
  right.
  intros.
*)  

  induction cs.
  unfold schedule_jtocs.
  unfold unoptL.
  simpl.
  intros.
  left.
  intros.
  inversion H; subst.
  simpl in H0.
  destruct H0; intuition.

  remember (schedule_jtocs F cs ji ls s) as KH0. 
  specialize (IHcs KH0 eq_refl). 

  unfold schedule_jtocs.
  rewrite unoptL_concat_aux_lemma.
  
  unfold Unpack.
  remember (F ji s a) as k2.
  destruct k2.
  destruct p.
  simpl.

(**)
  generalize Heqk2.
  intro Heqk2a.
  eapply K in Heqk2a.
  destruct Heqk2a.
  inversion H.
  instantiate (1 := ls) in H.
  unfold Some_fst in H.
  unfold Some_snd in H.
  unfold Some_fst' in H.
  unfold Unpack in H.
  rewrite <- Heqk2 in H.
  destruct H.
  destruct H0.
  
  inversion H; subst.
  inversion H1; subst.
  destruct p.
  destruct ji.
  simpl in *.
  inversion H3; subst.
  clear H H3 H1 H0.

  intros.
  
  
  simpl in H3.
  inversion H3; subst.
  clear H.
  intro HeqKH0.

  
(**)
  
(*  unfold schedule_jtocs in HeqKH0. *)

  remember (unoptL (schedule_jtocs_intern F cs ji ls s)) as k1. 
  destruct k1.

  intros.
  right; intros.
  admit.

  unfold schedule_jtocs in HeqKH0.
  
(* PROBLEM: at this point, from Heqk1 we knwo that the job can be
scheduled.  this should rule out 'KH0 = [(ls, s)]'. Unfortunately,
nothing prevents 'p0 :: k1' to match '[(ls, s)]'. In order to rule
this out, we need to abstract at a further level, to include in the
condition K the requirement that we get a longer list. This means that
instead of the current F we need to parametrise by 'schedule_jtr F'.
As an alternative to the condition on the length, we could use an
ad-hoc datatype rather than a list, to contrast progress with absence
of it. It would also seem useful to include the error case in
shcedule_job_aux_opt.

FIXED: by adding additional condition on K, including Unpack.

Yet: not clear how to apply this. 

Alternative: try to make use of LocAbsSoundness_job_step_lemmaE5_aux_abs2 

*)

  

  revert HeqKH0.
  inversion H; subst.
  clear H0.
  intro HeqKH0.

  destruct IHcs.
  inversion H; subst.

  
  right.
  simpl. intros.
  destruct H.

  revert HeqKH0.
  inversion H; subst.

  generalize Heqk2.
  intro Heqk2a.
  eapply K in Heqk2a.
  destruct Heqk2a.
  inversion H.
  destruct H.
  unfold Some_fst in H.
  unfold Some_snd in H1.
  inversion H; subst.
  inversion H1; subst.
  clear H H1.
  destruct p.
  destruct ji.
  simpl in H3.
  inversion H3; subst.
  clear H.
  intro HeqKH0.

  econstructor 1 with (x:=c).
  econstructor 1 with (x:=s0).
  
  split.
  left; auto.
  intuition.
  
  destruct IHcs.
  Focus 2.
  specialize (H0 sst1).
  inversion HeqKH0; subst.
  unfold schedule_jtocs in H0.


  
  
  remember (schedule_jtocs_intern F cs ji ls s) as k1.
  intros.
  unfold schedule_jtocs in H.
(*  unfold schedule_jtocs in IHcs. *)

  
  rewrite schedule_jtocs_simpl_lemma in H.

  (* DELAY !!!!!!!!!!!!!!!!! *)

  generalize H.
  intro K1.
  
  unfold unoptL in H.
  unfold unoptL in IHcs.
  
  remember (F ji s a) as k2.
  destruct k2.

  remember (fold_right
          (fun (x : option (list (C * J) * S)) (k : list (list (C * J) * S))
           => match x with
              | Some y => y :: k
              | None => k
              end) []
          (let (xx, s1) := p in
           Some (xx :: ls, s1) :: schedule_jtocs_intern F cs ji ls s)) as k3.
  destruct p.
  destruct p.
  simpl in *.
  destruct k3.
  admit. (* from Heqk3 *)

  revert Heqk0.
  inversion Heqk3; subst.
  clear Heqk3.
  intro Heqk0.

  remember (fold_right
           (fun (x : option (list (C * J) * S)) (k : list (list (C * J) * S))
            => match x with
               | Some y => y :: k
               | None => k
               end) [] (schedule_jtocs_intern F cs ji ls s)) as k4.

  generalize Heqk2.
  intro Heqk2a.

  eapply K in Heqk2a.
  destruct Heqk2a.
  inversion H.

  destruct H.
  unfold Some_fst in H.
  unfold Some_snd in H0.

  revert Heqk4.
  inversion H; subst.
  inversion H0; subst.
  clear H H0.
  intro Heqk4.

  destruct k4.

  right. 
  simpl; intros.

  destruct H.
  econstructor 1 with (x:= a).
  econstructor 1 with (x:=s0).
  
  split.
  left; auto.
  intuition.
  intuition.

  destruct IHcs.
  unfold schedule_jtocs in H.
  
  specialize (IHcs (p :: k4) eq_refl).

  destruct IHcs.
  inversion H; subst.
  


  
Lemma LocAbsSoundness_job_step_lemmaE5_aux_abs222 {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd,
        dd = F ji0 s0 c0 ->
        (dd = None \/ (Some_fst dd = Some c0 /\
                       Some_snd dd = Some (fst ji0)))) :   
  forall ssts, ssts = schedule_jtocs F cs ji ls s -> 
      (forall sst1, In sst1 ssts ->
                    sst1 = (ls, s)) \/
      (forall sst1, In sst1 ssts -> 
          exists c xx, In c cs /\ Some (c, fst ji, xx) = F ji s c /\ 
                                          sst1 = ((c, fst ji) :: ls, xx)).
Proof.
  induction cs.
  unfold schedule_jtocs.
  unfold unoptL.
  simpl.
  intros.
  left.
  intros.
  inversion H; subst.
  simpl in H0.
  destruct H0; intuition.
  
  remember (schedule_jtocs_intern F cs ji ls s) as k1.
  intros.
  unfold schedule_jtocs in H.
  unfold schedule_jtocs in IHcs.
  
  rewrite schedule_jtocs_simpl_lemma in H.
  unfold unoptL in H.
  unfold unoptL in IHcs.
  
  remember (F ji s a) as k2.
  destruct k2.

  remember (fold_right
          (fun (x : option (list (C * J) * S)) (k : list (list (C * J) * S))
           => match x with
              | Some y => y :: k
              | None => k
              end) []
          (let (xx, s1) := p in
           Some (xx :: ls, s1) :: schedule_jtocs_intern F cs ji ls s)) as k3.
  destruct p.
  destruct p.
  simpl in *.
  destruct k3.
  admit.

  inversion Heqk3; subst.
  clear Heqk3.

  remember (fold_right
           (fun (x : option (list (C * J) * S)) (k : list (list (C * J) * S))
            => match x with
               | Some y => y :: k
               | None => k
               end) [] (schedule_jtocs_intern F cs ji ls s)) as k4.

  generalize Heqk2.
  intro Heqk2a.

  eapply K in Heqk2a.
  destruct Heqk2a.
  inversion H.

  destruct H.
  unfold Some_fst in H.
  unfold Some_snd in H0.

  revert Heqk4.
  inversion H; subst.
  inversion H0; subst.
  clear H H0.
  intro Heqk4.

  destruct k4.
  
(*
  unfold schedule_jtocs in Heqk4.
  unfold unoptL in Heqk4.

  remember (fold_right
             (fun (x : option (list (C * J) * S))
                (k : list (list (C * J) * S)) =>
              match x with
              | Some y => y :: k
              | None => k
              end) [] (schedule_jtocs_intern F cs ji ls s)) as k4.
  destruct k4.
*)

  right. 
  simpl; intros.

  destruct H.
  econstructor 1 with (x:= a).
  econstructor 1 with (x:=s0).
  
  split.
  left; auto.
  intuition.
  intuition.

  specialize (IHcs (p :: k4) eq_refl).

  right.
  intros.
  
  
  destruct IHcs.
  left.
  intuition.
  
  
  
  simpl in H.
  intuition.


  
  right. 
  simpl; intros.
  
  destruct H.
  econstructor 1 with (x:= a).
  econstructor 1 with (x:=s0).

  split.
  left; auto.
  intuition.


  destruct IHcs.
  
  
  assert ((forall sst1 : list (C * J) * S, In sst1 (p :: k4) ->
                                            sst1 = (ls, s)) \/
         (forall sst1 : list (C * J) * S,
          In sst1 (p :: k4) ->
          exists (c : C) (xx : S),
            In c cs /\
            Some (c, fst ji, xx) = F ji s c /\
            sst1 = ((c, fst ji) :: ls, xx))) as W1.
  left.

  
  eapply IHcs in H.
  
  
  eapply IHcs in H.
  
  destruct k1.
  simpl in *.
  left; intros.
  inversion H; subst.
  simpl in H0.
  destruct H0; intuition.

  
  
  




  unfold schedule_jtocs.
  unfold schedule_jtocs_intern.
  unfold schedule_jtocs_intern in H.
  unfold unoptL.

  revert H.
  remember (fold_right
      (fun (x : option (list (C * J) * S)) (k : list (list (C * J) * S)) =>
       match x with
       | Some y => y :: k
       | None => k
       end) []
      (map
         (fun c0 : C =>
          match F (j1, i1) s c0 with
          | Some (xx, s1) => Some (xx :: ls, s1)
          | None => None
          end) cs)) as k2. 
  intros.

  destruct k2.
  {
     remember ((map
               (fun c0 : C =>
                match F (j1, i1) s c0 with
                | Some (xx, s1) => Some (xx :: ls, s1)
                | None => None
                end) cs)) as k3.
     destruct k3.
     simpl in *.
     intuition.
     simpl in *.
     intuition.
  }
  
  auto.

  inversion H; subst.
  simpl in *.
  eapply IHcs in H0.
  destruct H0.
  intuition.
  right.
  destruct H as [c1].
  destruct H as [xx1].
  intuition.
  econstructor 1 with (x:=c1).
  econstructor 1 with (x:=xx1).
  split.
  right; auto.
  intuition.
  auto.
Qed.


  
  destruct k1.
  subst FF0.
  subst FF1.
  destruct p.
  unfold schedule_jtocs.
  unfold unoptL.
  simpl.
  rewrite <- Heqk1.
  f_equal.

  remember (fold_right
    (fun (x : option (list (C * J) * S)) (k : list (list (C * J) * S)) =>
     match x with
     | Some y => y :: k
     | None => k
     end) []
    (map
       (fun c : C =>
        match F ji s c with
        | Some (xx, s1) => Some (xx :: ls, s1)
        | None => None
        end) cs)) as k2.
  destruct k2.
  
  
(*
Definition schedule_jtocs3 {J I C S: Type}
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C) (c0: C)        
  (ji: J * I) (ls: list (C * J)) (s: S) :
  match cs with
  | nil => [(ls,s)]
  | c0 :: cs0 =>            
  
  let FF0 := schedule_jtocs F cs ji ls s
  in let FF1 := schedule_jtocs F (c0 :: cs) ji ls s                        
  in match F ji s c0 with
     | Some (xx, s1) => FF1 = (xx :: ls, s1) :: FF0
     | None => FF1 = FF0 end.
*)     
    


Lemma LocAbsSoundness_job_step_lemmaE5_aux_abs222 {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd,
        dd = F ji0 s0 c0 ->
        (dd = None \/ (Some_fst dd = Some c0 /\
                       Some_snd dd = Some (fst ji0)))) :   
  forall ssts, ssts = schedule_jtocs F cs ji ls s -> 
      (forall sst1, In sst1 ssts ->
                    sst1 = (ls, s)) \/
      (forall sst1, In sst1 ssts -> 
          exists c xx, In c cs /\ Some xx = F ji s c /\ 
                                          sst1 = (fst xx :: ls, snd xx)).
Proof.
  induction cs.
  unfold schedule_jtocs.
  simpl.
  intros.
  inversion H; subst.
  left.
  intros.
  simpl in H.
  intuition.
  
  intros.

  assert (exists ll, schedule_jtocs F (a :: cs) ji ls s =
         ll ++ schedule_jtocs F cs ji ls s) as W.
  admit.
  destruct W as [ll W].
  rewrite W in H.

  


  
  generalize H.
  intro Hspec.
  unfold schedule_jtocs in H.
  unfold unoptL in H.
  simpl in H.
  
  remember (F ji s a) as k1.
  destruct ji as [j1 i1].
  destruct k1.
  
  destruct p.
  destruct p.
  simpl in *.

  right.
  
  generalize Heqk1.
  intro Heqk1A.
  eapply K in Heqk1.
  destruct Heqk1.
  inversion H0.
  unfold Some_snd in H0.
  simpl in H0.
  destruct H0.
  revert H.
  inversion H0; subst.
  inversion H1; subst.
  clear H1 H0.

  intros.

  rewrite H in H0.
  destruct H0.

  inversion H0; subst.
  econstructor 1 with (x:=a).
  econstructor 1 with (x:=(a, j1, s0)).
  simpl.
  split. left; auto.
  intuition.

  symmetry in H.


  destruct W as [ll W].
  rewrite W in H.
  unfold schedule_jtocs in H.
  simpl in H.

  remember (fold_right
           (fun (x : option (list (C * J) * S)) (k : list (list (C * J) * S))
            => match x with
               | Some y => y :: k
               | None => k
               end) []
           (map
              (fun c : C =>
               match F (j1, i1) s c with
               | Some (xx, s1) => Some (xx :: ls, s1)
               | None => None
               end) cs)) as ssts2.
   
  specialize (IHcs ssts2).

  
  eapply IHcs in H0.
  
  
  
  
  inversion H2; subst.
  inversion H3; subst.                
  simpl.
  intuition.

  eapply IHcs in H.

  destruct H.
  intuition.

  right.
  destruct H as [c1].
  destruct H as [xx1].
  destruct H.
  destruct H0.

  econstructor 1 with (x:=c1).
  econstructor 1 with (x:=xx1).
  split.
  right; auto.
  intuition.

  simpl in *.
  unfold schedule_jtocs.
  unfold unoptL.

  revert H.
  remember (fold_right
      (fun (x : option (list (C * J) * S)) (k : list (list (C * J) * S)) =>
       match x with
       | Some y => y :: k
       | None => k
       end) []
      (map
         (fun c0 : C =>
          match F (j1, i1) s c0 with
          | Some (xx, s1) => Some (xx :: ls, s1)
          | None => None
          end) cs)) as k2. 
  intros.

  destruct k2.
  {
     remember ((map
               (fun c0 : C =>
                match F (j1, i1) s c0 with
                | Some (xx, s1) => Some (xx :: ls, s1)
                | None => None
                end) cs)) as k3.
     destruct k3.
     simpl in *.
     intuition.
     simpl in *.
     intuition.
  }
  
  auto.

  inversion H; subst.
  simpl in *.
  eapply IHcs in H0.
  destruct H0.
  intuition.
  right.
  destruct H as [c1].
  destruct H as [xx1].
  intuition.
  econstructor 1 with (x:=c1).
  econstructor 1 with (x:=xx1).
  split.
  right; auto.
  intuition.
  auto.
Qed.


Lemma transit_lemma1 {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd, dd = F ji0 s0 c0 ->
             (dd = None \/ Some_snd dd = Some (fst ji0))) :   
  forall ssts, ssts = schedule_jtocs F cs ji ls s -> 
  forall sst1, In sst1 ssts ->  
   (exists c xx, Some xx = F ji s c /\ sst1 = (fst xx :: ls, snd xx)) -> 
   abs_is_running sst1 (fst ji) = true.             
  intros.
  unfold abs_is_running.
  destruct sst1.
  destruct H1.
  destruct H1.
  destruct H1.
  simpl.
  inversion H2; subst.
  simpl in *.
  eapply K in H1.
  destruct H1.
  inversion H.
  unfold Some_snd in H.
  inversion H; subst.
  destruct x0.
  simpl.
  destruct (T_eq_dec (snd p) (snd p)).
  auto.
  congruence.
Qed.  



Lemma transit_lemma1 {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd, dd = F ji0 s0 c0 ->
             (dd = None \/ Some_snd dd = Some (fst ji0))) :   
  forall ssts, ssts = schedule_jtocs F cs ji ls s -> 
  forall sst1, In sst1 ssts ->  
   (exists c xx, Some xx = F ji s c /\ sst1 = (fst xx :: ls, snd xx)) -> 
   abs_is_running sst1 (fst ji) = true.             



Lemma transit_lemma2 {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd,
        dd = F ji0 s0 c0 ->
        (dd = None \/ (Some_fst dd = Some c0 /\
                       Some_snd dd = Some (fst ji0)))) :   
  forall ssts, ssts = schedule_jtocs F cs ji ls s ->
(*   (exists c xx, In c cs /\ Some (c, fst ji, xx) = F ji s c /\ 
                                          sst1 = ((c, fst ji) :: ls, xx)) ->
*)               
      (forall sst1, In sst1 ssts -> 
                    sst1 = (ls, s) ->
                    ssts = [sst1]).
Proof.  
  unfold schedule_jtocs.
  unfold unoptL.
  intros.

  remember (fold_right
             (fun (x : option (list (C * J) * S))
                (k : list (list (C * J) * S)) =>
              match x with
              | Some y => y :: k
              | None => k
              end) []
             (map
                (fun c : C =>
                 match F ji s c with
                 | Some (xx, s1) => Some (xx :: ls, s1)
                 | None => None
                 end) cs)) as k2.
  destruct k2.
  inversion H; subst.
  auto.

  induction cs.
  simpl in *.
  congruence.

  simpl in Heqk2.
  
  remember (F ji s a) as k3.
  destruct k3.
  destruct p0.
  simpl in *.
  inversion Heqk2; subst.
  clear Heqk2.

  
  
  simpl in Heqk2.

  destruct cs.
  simpl in *.
  congruence.

  simpl in *.

  remember (F ji s c) as k3.
  destruct k3.
  destruct p0.
  simpl in *.

  inversion Heqk2.
  inversion H1; subst.
  clear H.
  clear Heqk2.
  
  destruct H0.
  admit.

  

  
  
  
  induction cs.
  simpl.
  intros.
  inversion H; subst.
  auto.

  simpl.
  intros.
  revert H.
  revert IHcs.
  remember (unoptL
                 (map
                    (fun c : C =>
                     match F ji s c with
                     | Some (xx, s1) => Some (xx :: ls, s1)
                     | None => None
                     end) cs)) as k2.
  intros.
  remember (F ji s a) as k3.
  destruct k3.
  destruct p.
  inversion H; subst.
  simpl in H0.

  destruct H0.
  admit.  (* from H *)

  clear H2.
  
  
  eapply IHcs.
  clear H2.
  unfold unoptL.
  destruct cs.
  simpl.
  
  
  unfold unoptL in H.

  remember (map
             (fun c : C =>
              match F ji s c with
              | Some (xx, s1) => Some (xx :: ls, s1)
              | None => None
              end) cs) as k1.
  destruct k1.
  simpl in *.
  inversion H; subst.
  auto.

  simpl in *.
  destruct o.
  destruct k1.
  simpl in *.
  admit.

  


  forall ssts, ssts = schedule_jtocs F cs ji ls s -> 
  forall sst1, In sst1 ssts ->  
   (exists c xx, Some xx = F ji s c /\ sst1 = (fst xx :: ls, snd xx)) -> 
   abs_is_running sst1 (fst ji) = true.             


(* BAD *)
Lemma deep_spec_to_high_spec_1 {J B R L1 L2 C}
      {X1: BDT J} {X5: BDT C} {X4: BDT L1} 
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the schedule so far *)
         (asgs: list (C * J))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
         (K1: forall c' j', findE nps j' = Some c' ->
                            findE asgs c' = Some j' \/
                            InList (map fst asgs) c' = false)
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
(*    (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1) *) 
         (K4: findER asgs jX = None) 
(*         (K5: forall rs, RRf rs [] = rs)  *)
         (K6: nodupECond ws = true)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J) 
       (* start state info: requests *)  
         (rs0: list R)
       (* ls0 - locks already assigned in the current activation *)
         (ls0: list (L1 * L2))          
       (* start state info: free cores *)
         (cs0: list C) :
     (* the start state *)
     let sst0 := (asgs, (rs0, ls0, cs0))
     in forall (sst1 : list (C * J) * (list R * list (L1 * L2) * list C))
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B)))
               (cc: C),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in prefix ws1 ws ->
        In cc cs000 ->
        sst1 = (schedule_job_aux_list 
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 (jX, jInf) cc asgs (rs0, ls0, cs0)) ->

  LocAbsCoreSoundness cs000 sst0 cc ->    
  InList cs0 cc = false ->
  exists j' : J,
     abs_is_running_on_core sst1 j' cc = true /\
     abs_has_gteq_priority ws j' jX = true. 
Admitted.

(* Not useful? *)
Lemma LocAbsSoundness_job_step_lemmaE50 {J B R L1 L2 C}
      {X1: BDT J} {X5: BDT C} {X4: BDT L1} 
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K5: forall rs, RRf rs [] = rs)  
         (K6: nodupECond ws = true)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)  
         (W1: forall ls0 ls1 j, LLf ls1 ls000 ls0 jX = inr j ->
                                In j (map ff4 (map fst ls0))
                                \/ In j (map ff4 (map fst ls000)))
         (W2: forall ls0 j, In j (map ff4 (map fst ls0)) ->
              abs_is_blocked_by_hpj R2L ls000 ls0 ff2 ff4 ws jX j = true)
         (W3: forall j, In j (map ff4 (map fst ls000)) ->
              abs_has_been_blocked_by R2L ls000 ff2 ws jX j = true) :      
     forall (sst1 : list (C * J) * (list R * list (L1 * L2) * list C))
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B)))
               (cc: C),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in forall asgs rs0 ls0 cs0,
        let sst0 := (asgs, (rs0, ls0, cs0))                   
        in prefix ws1 ws ->
           In cc cs000 ->
           sst1 = (schedule_job_aux_list 
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 (jX, jInf) cc asgs (rs0, ls0, cs0)) ->

          (* sanity condition on NP jobs and cores *)
          NP_wf_state nps sst0 /\
        (*  (forall c' j', findE nps j' = Some c' ->
                            findE asgs c' = Some j' \/
                            InList (map fst asgs) c' = false) /\ *)
          (findER asgs jX = None) /\     
          LocAbsCoreSoundness cs000 sst0 cc ->    
          LocAbsSoundness R2L ls000 ff2 ff4 nps ws sst1 jX cc. 

Proof.  
  unfold LocAbsSoundness.
  intros.
  destruct H2 as [K1 H2].
  destruct H2 as [K4 H2].
  
  assert (let sst0 := (asgs, (rs0, ls0, cs0)) 
          in let rs_j := fst (fst jInf)
          in let cs_j := snd (fst jInf)      
          in let ls_j := map R2L rs_j
          in let dd2 := match LLf ls_j ls000 ls0 jX with
                   | inl _ => (rs_j, ls_j) | inr _ => (nil, nil) end    
          in let cs_j := snd (fst jInf) in                
      (* 1. c is not in the free set (OV 2 3) *)
    (InList cs0 cc = false /\
     sst1 = sst0) \/
    (* 2. jX cannot run on c (OV 1 3) *)    
    (InList cs0 cc = true /\
     InList cs_j cc = false /\
     sst1 = sst0) \/
    (* 3. jX is preemptible and blocked (OV 1 2) *)            
    (exists j1, LLf ls_j ls000 ls0 jX = inr j1 /\
                InList cs0 cc = true /\
                InList cs_j cc = true /\ 
                findE nps jX = None /\
                sst1 = sst0) \/
    (* 4. jX is preemptible, HP-schedulable on c and not blocked (OV 5) *)
    (exists ls2, LLf ls_j ls000 ls0 jX = inl ls2 /\
                 InList cs0 cc = true /\
                 InList cs_j cc = true /\
                 findE nps jX = None /\
                 sst1 = ((cc, jX) :: asgs,
                         (RRf rs0 rs_j,
                          ls0 ++ ls2,
                          remove T_eq_dec cc cs0))) \/
    (* 5. jX is NP-schedulable on c (OV 4) *)
    (findE nps jX = Some cc /\
     InList cs_j cc = true /\   
     sst1 = ((cc, jX) :: asgs,
             (RRf rs0 (fst dd2), ls0 ++ (snd dd2), remove T_eq_dec cc cs0))))
       as LRES.

  eapply LocAbsSoundness_job_step_gen_base; eauto.

  destruct LRES as [LRES1 | LRES ].

  {
    destruct LRES1 as [LR1 LR2].
    left.
  
    assert (  exists j' : J,
       abs_is_running_on_core sst1 j' cc = true /\
       abs_has_gteq_priority ws j' jX = true ) as LR3.
    eapply deep_spec_to_high_spec_1; eauto.

    destruct LR3 as [j1 LR3].
    destruct LR3 as [LR3 LR4].
    econstructor 1 with (x:=j1).
    split; auto.
  }
  
  destruct LRES as [LRES2 | LRES ].
  {
    destruct LRES2 as [LR1 LRES2].
    destruct LRES2 as [LR2 LR3].
    unfold abs_can_run_on_core in H4.
    assert (findE ws jX = Some jInf) as A1.
      eapply find_nodup_lemma5; eauto.
    
    rewrite A1 in H4.
    rewrite H4 in LR2.
    congruence.
  }  

  destruct LRES as [LRES3 | LRES ].

  {
    destruct LRES3 as [j1 LRES3].
    destruct LRES3 as [LR1 LRES3].
    destruct LRES3 as [LR2 LRES3].
    destruct LRES3 as [LR3 LRES3].
    destruct LRES3 as [LR4 LR5].
    
    right.
    econstructor 1 with (x:=j1).

    eapply W1 in LR1.
    destruct LR1 as [LR1hp | LR1ar].
    { 
      left.
      rewrite LR5.
      simpl.
      eapply W2; eauto.
    }
    {
      right.
      eapply W3; eauto.
    }
  }

  unfold abs_is_running in H3.
  destruct LRES as [LRES4 | LRES5].
  {
    destruct LRES4 as [ls2 LRES4].
    destruct LRES4 as [LR1 LRES4].
    destruct LRES4 as [LR2 LRES4].
    destruct LRES4 as [LR3 LRES4].
    destruct LRES4 as [LR4 LR5].
    rewrite LR5 in H3.
    simpl in H3.
    destruct (T_eq_dec jX jX).
    congruence.
    congruence.
  }

  {
    destruct LRES5 as [LR1 LRES5].
    destruct LRES5 as [LR2 LR3].
    rewrite LR3 in H3.
    simpl in H3.
    destruct (T_eq_dec jX jX).
    congruence.
    congruence.
  }
Qed.   

(**********************************************************************)


Lemma LocAbsSoundness_job_step_lemmaE5_aux_abs {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> S -> C -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c0 s0 dd, dd = F ji0 s0 c0 ->
             (dd = None \/ Some_snd dd = Some (fst ji0))) :   
  forall ssts, ssts = schedule_jtocs F cs ji ls s -> 
    (forall sst1, In sst1 ssts ->
         abs_is_running sst1 (fst ji) = true \/ ssts = [sst1]).             
Proof.
  unfold schedule_jtocs.
  unfold abs_is_running.
  induction cs.
  simpl in *.
  intros.
  inversion H; subst.
  simpl in H0.
  destruct H0.
  inversion H; subst.
  simpl.
  intuition.
  intuition.

  intros.
  unfold unoptL in H.
  simpl in H.
  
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
  unfold Some_snd in H1.
  simpl in H1.
  inversion H1; subst.

  simpl in H0.
  destruct H0.

  right.
  econstructor 1 with (x:=a).
  econstructor 1 with (x:=(c, j1, s0)).
  simpl.
  intuition.

  eapply IHcs in H.

  destruct H.
  intuition.

  right.
  exact H.

  simpl in *.
  unfold schedule_jtocs.
  unfold unoptL.






  unfold abs_is_running.
  destruct ssts.
  intros.
  intuition.
  destruct sst1 as [ls0 s0].
  destruct ji as [j1 i1].
  simpl in *.
  
  


(*
  clear H1.
  unfold schedule_jtocs.
  unfold unoptL.

  revert H0.

  remember (match
      fold_right
        (fun (x : option (list (C * J) * S)) (k : list (list (C * J) * S)) =>
         match x with
         | Some y => y :: k
         | None => k
         end) []
        (map
           (fun c : C =>
            match F (j1, i1) s c with
            | Some (xx, s1) => Some (xx :: ls, s1)
            | None => None
            end) cs)
    with
    | [] => [(ls, s)]
    | p :: l => p :: l
             end) as k2.

  intros; auto.
  
  
  intros.
  remember (unoptL
             (map
                (fun c : C =>
                 match F ji s c with
                 | Some (xx, s1) => Some (xx :: ls, s1)
                 | None => None
                 end) cs)) as k1.
  destruct k1.
  inversion H; subst.
  simpl in H0.
  destruct H0.
  intuition.
  intuition.

  inversion H; subst.
  simpl in H0.
  unfold unoptL in Heqk1.
*)  
  
  

  
         abs_is_running sst1 (fst ji) = true \/ ssts = [sst1]).             

  forall ssts : list (list (C * J) * S),
  ssts = schedule_jtocs F cs ji ls s ->
  forall sst1 : list (C * J) * S,
  In sst1 ssts -> abs_is_running sst1 (fst ji) = true \/ ssts = [sst1]

  
(*
  intros.
  inversion H; subst.
  clear H1.
  unfold schedule_jtocs in H0.
  
  remember (unoptL
             (map
                (fun c : C =>
                 match F ji s c with
                 | Some (xx, s1) => Some (xx :: ls, s1)
                 | None => None
                 end) cs)) as k1.
  destruct k1.
  simpl in H0.
  destruct H0.
  inversion H; subst.
  right; auto.
  unfold schedule_jtocs.
  rewrite <- Heqk1.
  auto.
  intuition.

  simpl in H0.
  destruct H0.
  inversion H; subst.
  clear H0.
  admit.
*)
  

(***)
  
  unfold schedule_jtocs.
  induction cs.
  simpl.
  intros.
  inversion H; subst.
  simpl in H0.
  destruct H0.
  inversion H; subst.
  right; auto.
  intuition.

  simpl; intros.
  remember (F ji s a) as k1.
  destruct k1.
  destruct p.
  inversion H; subst.
  simpl in H0.

  destruct H0.
  inversion H; subst.
  clear H0.
  eapply K in Heqk1.
  destruct Heqk1.
  { inversion H. }
  { unfold Some_snd in H.
    destruct p.
    inversion H; subst.
    left.
    unfold abs_is_running.
    simpl.
    destruct (T_eq_dec (fst ji) (fst ji)); auto. }

  eapply K in Heqk1.
  destruct Heqk1.
  inversion H0.
  destruct p.
  inversion H0; subst.
  simpl in H0.
  clear H0.
  clear H1.
  
  eapply IHcs in H.
  destruct H.
  left; auto.
  rewrite H.
  
  left.
  unfold unoptL in H.
  
  

    


Lemma LocAbsSoundness_job_step_lemmaE5_aux_abs {J I C S: Type}
  {X: BDT J}    
  (F: (J * I) -> C -> S -> option ((C * J) * S))
  (cs: list C)         
  (ji: J * I) (ls: list (C * J)) (s: S) 
  (K: forall ji0 c s0 dd, dd = F ji0 c s0 ->
             (dd = None \/ dd = Some (c, fst ji0, s0))) :   
  forall ssts, ssts = schedule_jtocs F cs ji ls s -> 
    (forall sst1, In sst1 ssts -> abs_is_running sst1 (fst ji) = true
           \/ ssts = [sst1]).             
Proof.
  induction cs.
  unfold schedule_jtocs.
  simpl.
  intros.
  inversion H; subst.
  simpl in H0.
  destruct H0.
  inversion H; subst.
  right; auto.
  intuition.

  intros.
  unfold schedule_jtocs in H.
  simpl in H.

  destruct ssts.
  simpl in H0.
  intuition.

  simpl in H0.
  destruct H0.
  inversion H0; subst.
  clear H1.
   
  remember (F ji a s) as k1.
  destruct k1.
  destruct p.
  remember ([(p :: ls, s0)] ++
        concat
          (map
             (fun c : C =>
              match F ji c s with
              | Some (xx, s1) => [(xx :: ls, s1)]
              | None => []
              end) cs)) as ws.
  destruct ws.
  admit.

  specialize (K ji c s). 
  
  inversion Heqws.
  inversion H1; subst.
  inversion H; subst.

  remember (concat
           (map
              (fun c : C =>
               match F ji c s with
               | Some (xx, s1) => [(xx :: ls, s1)]
               | None => []
               end) cs)) as ws1.
  destruct ws1.
  left; auto.
  
  
  inversion H; subst.  

  remember (concat
          (map
             (fun c : C =>
              match F ji c s with
              | Some (xx, s1) => [(xx :: ls, s1)]
              | None => []
              end) cs)
      with
      | [] => [(ls, s)]
      | _ :: _ =>
          match F ji a s with
          | Some (xx, s1) => [(xx :: ls, s1)]
          | None => []
          end ++
          concat
            (map
               (fun c : C =>
                match F ji c s with
                | Some (xx, s1) => [(xx :: ls, s1)]
                | None => []
                end) cs)) as ssts0.
  
  

  
           
          (* sanity condition on NP jobs and cores *)
          NP_wf_state nps sst0 /\
        (*  (forall c' j', findE nps j' = Some c' ->
                            findE asgs c' = Some j' \/
                            InList (map fst asgs) c' = false) /\ *)
          (findER asgs jX = None) /\     
          AbsCoreSoundness cs000 sst0 ->    
          AbsSoundness R2L cs000 ls000 ff2 ff4 nps ws sst1 jX. 





Lemma LocAbsSoundness_job_step_lemmaE5 {J B R L1 L2 C}
      {X1: BDT J} {X5: BDT C} {X4: BDT L1} 
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
(*         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K5: forall rs, RRf rs [] = rs)  *)
         (K6: nodupECond ws = true)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)  
         (W1: forall ls0 ls1 j, LLf ls1 ls000 ls0 jX = inr j ->
                                In j (map ff4 (map fst ls0))
                                \/ In j (map ff4 (map fst ls000)))
         (W2: forall ls0 j, In j (map ff4 (map fst ls0)) ->
              abs_is_blocked_by_hpj R2L ls000 ls0 ff2 ff4 ws jX j = true)
         (W3: forall j, In j (map ff4 (map fst ls000)) ->
              abs_has_been_blocked_by R2L ls000 ff2 ws jX j = true) :      
  forall (* (sst1 : list (C * J) * (list R * list (L1 * L2) * list C)) *)
               (xx : (C * J))
               (ww: (list R * list (L1 * L2) * list C))  
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B))),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in forall asgs rs0 ls0 cs0 sst1,
        let sst0 := (asgs, (rs0, ls0, cs0))                   
        in prefix ws1 ws ->
           In sst1 (schedule_job_to_cores  
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 cs000 sst0 (jX, jInf)) ->

          (* sanity condition on NP jobs and cores *)
          NP_wf_state nps sst0 /\
        (*  (forall c' j', findE nps j' = Some c' ->
                            findE asgs c' = Some j' \/
                            InList (map fst asgs) c' = false) /\ *)
          (findER asgs jX = None) /\     
          AbsCoreSoundness cs000 sst0 ->    
          AbsSoundness R2L cs000 ls000 ff2 ff4 nps ws sst1 jX. 

Proof.  
  unfold AbsSoundness.
  intros.
  
  
  intros.
  destruct H2 as [K1 H2].
  destruct H2 as [K4 H2].

  destruct sst1.
  
  admit.
  
  assert (let sst0 := (asgs, (rs0, ls0, cs0)) 
          in let rs_j := fst (fst jInf)
          in let cs_j := snd (fst jInf)      
          in let ls_j := map R2L rs_j
          in let dd2 := match LLf ls_j ls000 ls0 jX with
                   | inl _ => (rs_j, ls_j) | inr _ => (nil, nil) end    
          in let cs_j := snd (fst jInf) in                
      (* 1. c is not in the free set (OV 2 3) *)
    (InList cs0 cc = false) \/
    (* 2. jX cannot run on c (OV 1 3) *)    
    (InList cs0 cc = true /\
     InList cs_j cc = false) \/
    (* 3. jX is preemptible and blocked (OV 1 2) *)            
    (exists j1, LLf ls_j ls000 ls0 jX = inr j1 /\
                InList cs0 cc = true /\
                InList cs_j cc = true /\ 
                findE nps jX = None))
       as LRES.

  eapply LocAbsSoundness_job_step_gen_base; eauto.

  destruct LRES as [LRES1 | LRES ].

  {
    destruct LRES1 as [LR1 LR2].
    left.
  
    assert (  exists j' : J,
       abs_is_running_on_core sst1 j' cc = true /\
       abs_has_gteq_priority ws j' jX = true ) as LR3.
    eapply deep_spec_to_high_spec_1; eauto.

    destruct LR3 as [j1 LR3].
    destruct LR3 as [LR3 LR4].
    econstructor 1 with (x:=j1).
    split; auto.
  }
  
  destruct LRES as [LRES2 | LRES ].
  {
    destruct LRES2 as [LR1 LRES2].
    destruct LRES2 as [LR2 LR3].
    unfold abs_can_run_on_core in H4.
    assert (findE ws jX = Some jInf) as A1.
      eapply find_nodup_lemma5; eauto.
    
    rewrite A1 in H4.
    rewrite H4 in LR2.
    congruence.
  }  

  destruct LRES as [LRES3 | LRES ].

  {
    destruct LRES3 as [j1 LRES3].
    destruct LRES3 as [LR1 LRES3].
    destruct LRES3 as [LR2 LRES3].
    destruct LRES3 as [LR3 LRES3].
    destruct LRES3 as [LR4 LR5].
    
    right.
    econstructor 1 with (x:=j1).

    eapply W1 in LR1.
    destruct LR1 as [LR1hp | LR1ar].
    { 
      left.
      rewrite LR5.
      simpl.
      eapply W2; eauto.
    }
    {
      right.
      eapply W3; eauto.
    }
  }

  unfold abs_is_running in H3.
  destruct LRES as [LRES4 | LRES5].
  {
    destruct LRES4 as [ls2 LRES4].
    destruct LRES4 as [LR1 LRES4].
    destruct LRES4 as [LR2 LRES4].
    destruct LRES4 as [LR3 LRES4].
    destruct LRES4 as [LR4 LR5].
    rewrite LR5 in H3.
    simpl in H3.
    destruct (T_eq_dec jX jX).
    congruence.
    congruence.
  }

  {
    destruct LRES5 as [LR1 LRES5].
    destruct LRES5 as [LR2 LR3].
    rewrite LR3 in H3.
    simpl in H3.
    destruct (T_eq_dec jX jX).
    congruence.
    congruence.
  }
Qed.   


(*********************************************************************)

(* takes schedule_jal as F, should lift it to schedule_joc *)
Lemma map_sst_AAA  {J I C S: Type}
  (F: (J * I) -> C -> (list (C * J) * S) -> (list (C * J) * S))         
  (P0: C -> (list (C * J) * S) -> Prop) 
  (P: (J * I) -> C -> (list (C * J) * S) -> Prop) 
  (zs: list (list (C * J) * S)) (ji: J * I) (c: C) :
  (forall st, P0 c st -> P ji c st) ->
  (forall st, In st zs -> P0 c st) -> 
  (forall st, In st zs -> P ji c st).
Proof.
  intros.
  eapply H; auto.
Qed.


(* takes schedule_jal as F, should lift it to schedule_joc *)
Lemma map_sst_BBB  {J I C S: Type}
  (F: (J * I) -> C -> list (C * J) -> S -> (list (C * J) * S))         
  (P0: C -> (list (C * J) * S) -> Prop) 
  (P: (J * I) -> C -> (list (C * J) * S) -> Prop) 
  (zs: list (list (C * J) * S)) (ji: J * I) (c: C) :
  (forall st, P0 c st -> P ji c (F ji c (fst st) (snd st))) ->
  (forall st, In st zs -> P0 c st) -> 
  (forall st1, In st1 (schedule_joc F zs ji c) -> P ji c st1).
Proof.
  unfold schedule_joc.
  induction zs.
  simpl.
  intros.
  intuition.

  simpl.
  intros.
  destruct H1.
  { 
    destruct a as [cj s].
    simpl in *.
    inversion H1; subst.
    clear H2.
    specialize (H (cj, s)).
    simpl in H.
    eapply H; eauto.
  }

  eapply IHzs; eauto.
Qed.  

Lemma map_sst_BBB1  {J I C S: Type}
  (F: (J * I) -> C -> list (C * J) -> S -> (list (C * J) * S))         
  (P0: C -> (list (C * J) * S) -> Prop) 
  (P: J -> C -> (list (C * J) * S) -> Prop) 
  (zs: list (list (C * J) * S)) (j: J) (ji: I) (c: C) :
  (* stands for the main lemma we need to call (lemmaE5) *)
  (forall st, P0 c st -> P j c (F (j, ji) c (fst st) (snd st))) ->
  (forall st, In st zs -> P0 c st) -> 
  (forall st1, In st1 (schedule_joc F zs (j, ji) c) -> P j c st1).
Proof.
  unfold schedule_joc.
  induction zs.
  simpl.
  intros.
  intuition.

  simpl.
  intros.
  destruct H1.
  { 
    destruct a as [cj s].
    simpl in *.
    inversion H1; subst.
    clear H2.
    specialize (H (cj, s)).
    simpl in H.
    eapply H; eauto.
  }

  eapply IHzs; eauto.
Qed.  

Lemma LocAbsSoundness_job_step_lemmaE6 {J B R L1 L2 C}
      {X1: BDT J} {X5: BDT C} {X4: BDT L1} 
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K5: forall rs, RRf rs [] = rs) 
         (K6: nodupECond ws = true)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)  
         (W1: forall ls0 ls1 j, LLf ls1 ls000 ls0 jX = inr j ->
                                In j (map ff4 (map fst ls0))
                                \/ In j (map ff4 (map fst ls000)))
         (W2: forall ls0 j, In j (map ff4 (map fst ls0)) ->
              abs_is_blocked_by_hpj R2L ls000 ls0 ff2 ff4 ws jX j = true)
         (W3: forall j, In j (map ff4 (map fst ls000)) ->
              abs_has_been_blocked_by R2L ls000 ff2 ws jX j = true)  
         (schedsf: list (list (C * J) * (list R * list (L1 * L2) * list C))) :
     forall (sst1 : list (C * J) * (list R * list (L1 * L2) * list C))
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B)))
               (cc: C),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in prefix ws1 ws ->
        In cc cs000 ->
        In sst1 (schedule_job_on_core 
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 schedsf (jX, jInf) cc) ->

  (forall sst0, In sst0 schedsf ->
                      NP_wf_state nps sst0 /\
            (*    (forall c' j', findE nps j' = Some c' ->
                            findE (fst sst0) c' = Some j' \/
                            InList (map fst (fst sst0)) c' = false) /\ *)
                      (findER (fst sst0) jX = None) /\     
                      LocAbsCoreSoundness cs000 sst0 cc) ->    
  LocAbsSoundness R2L ls000 ff2 ff4 nps ws sst1 jX cc. 

  intros.
  unfold schedule_job_on_core in H1.

  refine (map_sst_BBB1 (schedule_job_aux_list
                         R2L LLf RRf proper_deletion BBf nps ls000)
                       (fun cc sst0 =>
                        (forall c' j', findE nps j' = Some c' ->
                            findE (fst sst0) c' = Some j' \/
                            InList (map fst (fst sst0)) c' = false) /\
                            (findER (fst sst0) jX = None) /\     
                          LocAbsCoreSoundness cs000 sst0 cc)
                      (fun jX cc sst1 => 
                           LocAbsSoundness R2L ls000 ff2 ff4 nps ws sst1
                           jX cc)
                      schedsf jX jInf cc _ H2 sst1 H1).
  intros.
  destruct st.
  simpl.
  simpl in *.
  set (sst2 := (schedule_job_aux_list R2L LLf RRf proper_deletion BBf nps ls000
                                      (jX, jInf) cc l p)).
  destruct p as [p cs0].
  destruct p as [rs0 ls0].
  eapply (LocAbsSoundness_job_step_lemmaE5 R2L LLf RRf BBf cs000 ls000
                                           nps ws jX jInf K0 K2 K3 K5 K6
                                           ff2 ff4 W1 W2 W3 sst2 ws0 cc l
                                           rs0 ls0 cs0); eauto.
Qed.


Lemma LocAbsSoundness_job_step_lemmaE7 {J B R L1 L2 C}
      {X1: BDT J} {X5: BDT C} {X4: BDT L1} 
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K5: forall rs, RRf rs [] = rs) 
         (K6: nodupECond ws = true)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)  
         (W1: forall ls0 ls1 j, LLf ls1 ls000 ls0 jX = inr j ->
                                In j (map ff4 (map fst ls0))
                                \/ In j (map ff4 (map fst ls000)))
         (W2: forall ls0 j, In j (map ff4 (map fst ls0)) ->
              abs_is_blocked_by_hpj R2L ls000 ls0 ff2 ff4 ws jX j = true)
         (W3: forall j, In j (map ff4 (map fst ls000)) ->
              abs_has_been_blocked_by R2L ls000 ff2 ws jX j = true)  
         (schedsf: list (list (C * J) * (list R * list (L1 * L2) * list C))) :
     forall (sst1 : list (C * J) * (list R * list (L1 * L2) * list C))
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B)))
               (cc: C),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in prefix ws1 ws ->
        Some cc = head cs000 ->
        In sst1 (schedule_job_on_core 
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 schedsf (jX, jInf) cc) ->

  (forall sst0, In sst0 schedsf ->
                      NP_wf_state nps sst0 /\
                      (findER (fst sst0) jX = None) /\     
                      AbsCoreSoundness cs000 sst0) ->    
  AbsSoundness R2L cs000 ls000 ff2 ff4 nps ws sst1 jX. 
Proof.
  induction cs000; intros.
  simpl in H0.
  congruence.
  simpl in *.
  inversion H0; subst.
  admit.

  eapply IHcs000.

(************************************************************************)

Lemma map_sst_lemma (C S: Type) (P: S -> C -> Prop) (ssched: C -> list S)
      (cs: list C)  
      (K: forall sst1 c1, In c1 cs -> In sst1 (ssched c1) -> P sst1 c1) 
      (sst: S) 
      (K1: In sst (concat (map ssched cs))) :
  forall c, In c cs -> P sst c.
Admitted.


Lemma LocAbsSoundness_job_step_lemmaE7 {J B R L1 L2 C}
      {X1: BDT J} {X5: BDT C} {X4: BDT L1} 
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K5: forall rs, RRf rs [] = rs) 
         (K6: nodupECond ws = true)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)  
         (W1: forall ls0 ls1 j, LLf ls1 ls000 ls0 jX = inr j ->
                                In j (map ff4 (map fst ls0))
                                \/ In j (map ff4 (map fst ls000)))
         (W2: forall ls0 j, In j (map ff4 (map fst ls0)) ->
              abs_is_blocked_by_hpj R2L ls000 ls0 ff2 ff4 ws jX j = true)
         (W3: forall j, In j (map ff4 (map fst ls000)) ->
              abs_has_been_blocked_by R2L ls000 ff2 ws jX j = true)  
         (schedsf: list (list (C * J) * (list R * list (L1 * L2) * list C))) :
     forall (sst1 : list (C * J) * (list R * list (L1 * L2) * list C))
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B))),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in prefix ws1 ws ->
        In sst1 (schedule_job_smwh  
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 cs000 schedsf (jX, jInf)) ->

  (forall cc sst0, In cc cs000 -> In sst0 schedsf ->
                      (forall c' j', findE nps j' = Some c' ->
                            findE (fst sst0) c' = Some j' \/
                            InList (map fst (fst sst0)) c' = false) /\
                      (findER (fst sst0) jX = None) /\     
                      LocAbsCoreSoundness cs000 sst0 cc) ->    
  forall cc, In cc cs000 ->
             LocAbsSoundness R2L ls000 ff2 ff4 nps ws sst1 jX cc. 

  intros.
  unfold schedule_job_smwh in H0.
Admitted.
  
(*
Lemma map_sst_BBB2 {J I C S: Type}
  (F: (J * I) -> list (list (C * J) * S) -> C ->
          list (list (C * J) * S))         
  (P0: C -> (list (C * J) * S) -> Prop) 
  (P: (J * I) -> C -> (list (C * J) * S) -> Prop) 
  (zs: list (list (C * J) * S)) (ji: J * I) (cs: list C) :
(*  (forall c st st', P0 c st -> In st' (F ji zs c) -> P ji c st') -> *)

  (forall c, In c cs -> (forall st, In st zs -> P0 c st) ->
             forall st', In st' (F ji zs c) -> P ji c st') ->

  (forall c st, In c cs -> In st zs -> P0 c st) ->
  (forall st1, In st1 (concat (map (F ji zs) cs)) ->
               forall c, In c cs -> P ji c st1).
Proof.
*)

Require Import Coq.Program.Equality.

Lemma map_sst_BBB2 {J I C S: Type}
  (F: (J * I) -> list (list (C * J) * S) -> C ->
          list (list (C * J) * S))         
  (P0: C -> (list (C * J) * S) -> Prop) 
  (P: (J * I) -> C -> (list (C * J) * S) -> Prop) 
  (zs: list (list (C * J) * S)) (ji: J * I) (cs: list C) :
(*  (forall c st st', P0 c st -> In st' (F ji zs c) -> P ji c st') -> *)

  (forall c, In c cs -> (forall st, In st zs -> P0 c st) ->
             forall st', In st' (F ji zs c) -> P ji c st') ->

  (forall c, In c cs -> (forall st, In st zs -> P0 c st)) ->
             
  (forall st1, In st1 (concat (map (F ji zs) cs)) ->
               forall c, In c cs -> P ji c st1).
Proof.
  intros.
  specialize (H0 c H2).
  specialize (H c H2 H0).
  clear H0.
  eapply H; eauto.
  
  
  specialize (H c H0 H1).
  
  induction cs; intros.
  intuition.
  simpl in *.
  destruct H3.
  inversion H3; subst.
  clear H4.
  eapply H; eauto.
  
  
  dependent induction cs; intros.
  simpl in H1.
  intuition.

  simpl in *.
  destruct H2.
  
  inversion H2; subst.
  clear H3.

  assert (In st1 (F ji zs c) \/ In st1 (concat (map (F ji zs) cs))).
  admit.
  
  destruct H2.
  eapply H; eauto.

  eapply IHcs; eauto.
  
  
  destruct H2.
  eapply H; eauto.
  

Lemma map_sst_BBB2 {J I C S: Type}
  (F: (J * I) -> C -> list (C * J) -> S -> (list (C * J) * S))         
  (P0: C -> (list (C * J) * S) -> Prop) 
  (P: (J * I) -> C -> (list (C * J) * S) -> Prop) 
  (cs: list C) (zs: list (list (C * J) * S)) (ji: J * I) (c: C) :
  (forall c st, P0 c st -> P ji c (F ji c (fst st) (snd st))) ->
  (forall c st, In st zs -> P0 c st) -> 
  (forall c st1, In st1 (schedule_smwh F cs zs ji) -> P ji c st1).
Proof.
  intros.
  unfold schedule_smwh in H1.
  induction cs.
  simpl in H1.
  intuition.

  simpl in H1.
  
  
  


  
  eapply (map_sst_lemma C (list (C * J) * (list R * list (L1 * L2) * list C))
          (fun sst1 => LocAbsSoundness R2L ls000 ff2 ff4 nps ws sst1 jX)   
          (schedule_job_on_core R2L LLf RRf
                                proper_deletion BBf cs0 rs0
                                ls0 nps schedsf (jX, jInf))
          cs0
          _
          sst1 H1).
 Unshelve.

  


  
(*** OK ***)
(************************************************************************)

Lemma map_sst_BBB  {J I C S: Type}
  (F: (J * I) -> C -> (list (C * J) * S) -> (list (C * J) * S))         
  (P: (J * I) -> C -> (list (C * J) * S) -> Prop) 
  (zs: list (list (C * J) * S)) (ji: J * I) (c: C) :
  (forall st, P ji c st) -> 
  (forall st, In st zs -> P ji c st).
Proof.
  intros.
  eapply H; auto.
Qed.

Lemma map_sst_AAA  {J I C S: Type}
  (F: (J * I) -> C -> (list (C * J) * S) -> (list (C * J) * S))         
  (P: (J * I) -> C -> (list (C * J) * S) -> list (list (C * J) * S) -> Prop) 
  (zs: list (list (C * J) * S)) (ji: J * I) (c: C) :
  (forall st, P ji c st (F ji c st)) -> 
  (forall st, In st zs -> P ji c st).
Proof.
  intros.
  eapply H; auto.
Qed.


Lemma map_sst_lemma1 (C S: Type) (P: S -> C -> Prop) (ssched: C -> list S)
      (K: forall sst1 c, P sst1 c) 
      (sst: S) (c: C) (K1: In sst (ssched c)) : P sst c.
Admitted.

Lemma schedule_jao {J I C S: Type} :
  (J * I) -> C -> S -> option ((C * J) * S). 
Admitted. 

Definition schedule_jal {J I C S: Type} 
  (ji: J * I) (c: C) (asgs: list (C * J)) (s: S) : (list (C * J) * S) :=
  match (schedule_jao ji c s) with
  | Some (x, s1) => (x :: asgs, s1)
  | None => (asgs, s) end.                   

Definition schedule_joc {J I C S: Type} 
  (zs: list (list (C * J) * S)) (ji: J * I) (c: C) :
     list (list (C * J) * S) := 
  map (fun x => schedule_jal ji c (fst x) (snd x)) zs.
   
Definition schedule_smwh {J I C S: Type} 
  (cs: list C) (zs: list (list (C * J) * S)) (ji: J * I) :
    list (list (C * J) * S) :=
  concat (map (schedule_joc zs ji) cs).

Definition schedule_fold {J I C S: Type} 
  (cs: list C) (ws: list (J * I)) (zs: list (list (C * J) * S)) :
    list (list (C * J) * S) := 
  fold_left (schedule_smwh cs) ws zs.

Definition schedule_jobs {J I C S: Type} 
  (cs: list C) (ws: list (J * I)) (s: S) : list (list (C * J) * S) :=
  schedule_fold cs ws [(nil, s)].




Lemma map_sst_lemma2 (C S: Type)
      (F: C -> S -> list S)
      (P: C -> S -> Prop)
      


      (ssched: C -> list S)
      (K: forall sst1 c, P sst1 c) 
      (sst: S) (c: C) (K1: In sst (ssched c)) : P sst c.
Admitted.



Require Import Coq.Program.Equality.

Lemma LocAbsSoundness_job_step_lemmaE6 {J B R L1 L2 C}
      {X1: BDT J} {X5: BDT C} {X4: BDT L1} 
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores *)
         (cs000: list C)
         (* ls000 - locks from previous activations *)
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the schedule so far *)
         (asgs: list (C * J))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
         (K1: forall c' j', findE nps j' = Some c' ->
                            findE asgs c' = Some j' \/
                            InList (map fst asgs) c' = false)
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K4: findER asgs jX = None) 
         (K5: forall rs, RRf rs [] = rs) 
         (K6: nodupECond ws = true)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)  
         (W1: forall ls0 ls1 j, LLf ls1 ls000 ls0 jX = inr j ->
                                In j (map ff4 (map fst ls0))
                                \/ In j (map ff4 (map fst ls000)))
         (W2: forall ls0 j, In j (map ff4 (map fst ls0)) ->
              abs_is_blocked_by_hpj R2L ls000 ls0 ff2 ff4 ws jX j = true)
         (W3: forall j, In j (map ff4 (map fst ls000)) ->
                        abs_has_been_blocked_by R2L ls000 ff2 ws jX j = true)
         (schedsf: list (list (C * J) * (list R * list (L1 * L2) * list C))) :
     forall (sst1 : list (C * J) * (list R * list (L1 * L2) * list C))
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B)))
               (cc: C),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in prefix ws1 ws ->
        In cc cs000 ->
  forall sst0 (rs0: list R) (ls0: list (L1 * L2)) (cs0: list C),  
     sst0 = (asgs, (rs0, ls0, cs0)) -> 
     In sst0 schedsf ->        
     LocAbsCoreSoundness cs000 sst0 cc ->    
     In sst1 (schedule_job_on_core
             R2L LLf RRf proper_deletion BBf cs0 rs0 ls000 
             nps schedsf (jX, jInf) cc) ->
     LocAbsSoundness R2L rs0 ls000 ff2 ff4 nps ws sst1 jX cc.
Proof.
  unfold schedule_job_on_core.
  dependent induction schedsf.
  intros.
  intuition.
  intros.
  inversion H1; subst.
  simpl in H2.
  simpl in H4.
  destruct H4.
  destruct a.
  destruct p.
  destruct p.
  eapply LocAbsSoundness_job_step_lemmaE5; eauto.
  symmetry; auto.
  destruct H2.
  inversion H2; subst.
  auto.
  unfold LocAbsSoundness in IHschedsf.
  eapply IHschedsf; eauto.

  
  
  simpl in H1.
  
  simpl in H4.
  inversion H2; subst.
  eapply LocAbsSoundness_job_step_lemmaE5; eauto.

Lemma map_sst_lemma1 (C S: Type) (P: S -> C -> Prop) (ssched: C -> list S)
      (K: forall sst1 c, P sst1 c) 
      (sst: S) (c: C) (K1: In sst (ssched c)) : P sst c.
Admitted.


    
(***********************************************************************
************************************************************************)  




Lemma deep_spec_to_high_spec_3 {J B R L1 L2 C}
      {X1: BDT J} {X5: BDT C} {X4: BDT L1} 
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores; 
            cs0 - free cores *)
         (cs000 cs0: list C)
         (rs0: list R)
         (* ls000 - locks from previous activations; 
            ls0 - locks already assigned in the current one *)
         (ls000 ls0: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the schedule so far *)
         (asgs: list (C * J))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
         (K1: forall c' j', findE nps j' = Some c' ->
                            findE asgs c' = Some j' \/
                            InList (map fst asgs) c' = false)
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K4: findER asgs jX = None) 
         (K5: RRf rs0 [] = rs0) 
         (K6: nodupECond ws = true)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J) : 
     (* the start state *)
     let sst0 := (asgs, (rs0, ls0, cs0))
     in forall (sst1 : list (C * J) * (list R * list (L1 * L2) * list C))
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B)))
               (cc: C),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     in let dd2 := match LLf ls_j ls000 ls0 jX with
                   | inl _ => (rs_j, ls_j) | inr _ => (nil, nil) end
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in prefix ws1 ws ->
        In cc cs000 ->
        sst1 = (schedule_job_aux_list 
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 (jX, jInf) cc cs0 rs0 ls0 asgs) ->
    LocAbsCoreSoundness cs000 sst0 cc ->    
    (exists j1, LLf ls_j ls000 ls0 jX = inr j1 /\
                InList cs0 cc = true /\
                InList cs_j cc = true /\ 
                findE nps jX = None /\
                sst1 = sst0) ->
    (exists j': J,
        abs_is_blocked_by_hpj R2L rs0 ls000 ls0 ff2 ff4 ws jX j' = true
        \/ abs_has_been_blocked_by R2L rs0 ls0 ff2 ws jX j' = true).
  

Lemma deep_spec_to_high_spec_45 {J B R L1 L2 C}
      {X1: BDT J} {X5: BDT C} {X4: BDT L1} 
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores; 
            cs0 - free cores *)
         (cs000 cs0: list C)
         (rs0: list R)
         (* ls000 - locks from previous activations; 
            ls0 - locks already assigned in the current one *)
         (ls000 ls0: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the schedule so far *)
         (asgs: list (C * J))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
         (K1: forall c' j', findE nps j' = Some c' ->
                            findE asgs c' = Some j' \/
                            InList (map fst asgs) c' = false)
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K4: findER asgs jX = None) 
         (K5: RRf rs0 [] = rs0) 
         (K6: nodupECond ws = true)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J) : 
     (* the start state *)
     let sst0 := (asgs, (rs0, ls0, cs0))
     in forall (sst1 : list (C * J) * (list R * list (L1 * L2) * list C))
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B)))
               (cc: C),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     in let dd2 := match LLf ls_j ls000 ls0 jX with
                   | inl _ => (rs_j, ls_j) | inr _ => (nil, nil) end
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in prefix ws1 ws ->
        In cc cs000 ->
        sst1 = (schedule_job_aux_list 
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 (jX, jInf) cc cs0 rs0 ls0 asgs) ->
        LocAbsCoreSoundness cs000 sst0 cc ->

    (* actually trivial, if we leave in the information about sst1 *)    
    (exists ls2, LLf ls_j ls000 ls0 jX = inl ls2 /\
                 InList cs0 cc = true /\
                 InList cs_j cc = true /\
                 findE nps jX = None /\
                 sst1 = ((cc, jX) :: asgs,
                         (RRf rs0 rs_j,
                          ls0 ++ ls2,
                          remove T_eq_dec cc cs0))) \/
    (findE nps jX = Some cc /\
     InList cs_j cc = true /\   
     sst1 = ((cc, jX) :: asgs,
             (RRf rs0 (fst dd2), ls0 ++ (snd dd2), remove T_eq_dec cc cs0))) ->
    abs_is_running sst1 jX = true.
Admitted.


Lemma deep_spec_to_high_spec_2 {J R C B} {X1: BDT C} {X2: BDT J}
        (ws ws0: list (J * (list R * list C * B))) jX jInf cc :
     let ws1 := ws0 ++ [(jX, jInf)]
     in let cs_j := snd (fst jInf)                
     in prefix ws1 ws ->
   InList cs_j cc = false ->
   abs_can_run_on_core ws jX cc = false.   
Admitted.


    (* 1. c is not in the free set (OV 2 3) *)
    (InList cs0 cc = false /\
     sst1 = sst0) \/
    (* 2. jX cannot run on c (OV 1 3) *)    
    (InList cs0 cc = true /\
     InList cs_j cc = false /\
     sst1 = sst0) \/
    (* 3. jX is preemptible and blocked (OV 1 2) *)            
    (exists j1, LLf ls_j ls000 ls0 jX = inr j1 /\
                InList cs0 cc = true /\
                InList cs_j cc = true /\ 
                findE nps jX = None /\
                sst1 = sst0) \/
    (* 4. jX is preemptible, HP-schedulable on c and not blocked (OV 5) *)
    (exists ls2, LLf ls_j ls000 ls0 jX = inl ls2 /\
                 InList cs0 cc = true /\
                 InList cs_j cc = true /\
                 findE nps jX = None /\
                 sst1 = ((cc, jX) :: asgs,
                         (RRf rs0 rs_j,
                          ls0 ++ ls2,
                          remove T_eq_dec cc cs0))) \/
    (* 5. jX is NP-schedulable on c (OV 4) *)
    (findE nps jX = Some cc /\
     InList cs_j cc = true /\   
     sst1 = ((cc, jX) :: asgs,
             (RRf rs0 (fst dd2), ls0 ++ (snd dd2), remove T_eq_dec cc cs0))).





Lemma deep_spec_to_high_spec_2 {J R C B} {X1: BDT C} {X2: BDT J}
        (ws ws0: list (J * (list R * list C * B))) jX jInf cc :
     let ws1 := ws0 ++ [(jX, jInf)]
     in let cs_j := snd (fst jInf)                
     in prefix ws1 ws ->
   InList cs_j cc = false ->
   abs_can_run_on_core ws jX cc = false.   
Admitted.

Lemma deep_spec_to_high_spec_1 {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores; 
            cs0 - free cores *)
         (cs000 cs0: list C)
         (rs0: list R)
         (* ls000 - locks from previous activations; *)
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the schedule so far *)
         (asgs: list (C * J))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
         (K1: forall c' j', findE nps j' = Some c' ->
                            findE asgs c' = Some j' \/
                            InList (map fst asgs) c' = false)
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K4: findER asgs jX = None) 
         (K5: RRf rs0 [] = rs0) 
         (K6: nodupECond ws = true)
         (schedsf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J) : 
     forall (sst1 : list (C * J) * (list R * list (L1 * L2) * list C))
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B)))
               (cc: C),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in prefix ws1 ws ->
        In cc cs000 ->
  (forall sst0,
            In sst0 schedsf ->        
            LocAbsCoreSoundness cs000 sst0 cc) ->    
  In sst1 (schedule_job_on_core
             R2L LLf RRf proper_deletion BBf cs0 rs0 ls000
             nps schedsf (jX, jInf) cc) ->
   InList cs0 cc = false ->
   exists j' : J,
     abs_is_running_on_core sst1 j' cc = true /\
     abs_has_gteq_priority ws j' jX = true. 
Admitted. 


Lemma deep_spec_to_high_spec_3 {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores; 
            cs0 - free cores *)
         (cs000 cs0: list C)
         (rs0: list R)
         (* ls000 - locks from previous activations; 
            ls0 - locks already assigned in the current one *)
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the schedule so far *)
         (asgs: list (C * J))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
         (K1: forall c' j', findE nps j' = Some c' ->
                            findE asgs c' = Some j' \/
                            InList (map fst asgs) c' = false)
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K4: findER asgs jX = None) 
         (K5: RRf rs0 [] = rs0) 
         (K6: nodupECond ws = true)
         (schedsf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J) : 
     forall (sst1 : list (C * J) * (list R * list (L1 * L2) * list C))
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B)))
               (cc: C),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in prefix ws1 ws ->
        In cc cs000 ->
        In cc cs0 -> 
  (forall sst0,
            In sst0 schedsf ->        
            LocAbsCoreSoundness cs000 sst0 cc) ->    
  In sst1 (schedule_job_on_core
             R2L LLf RRf proper_deletion BBf cs0 rs0 ls000
             nps schedsf (jX, jInf) cc) ->
    (exists j1, LLf ls_j ls000 ls0 jX = inr j1 /\
                InList cs0 cc = true /\
                InList cs_j cc = true /\ 
                findE nps jX = None /\
                sst1 = sst0) ->
    (exists j': J,
        abs_is_blocked_by_hpj R2L rs0 ls0 ff2 ff4 ws sst1 jX j' = true
        \/ abs_has_been_blocked_by R2L rs0 ls0 ff2 ws jX j' = true).
  
   exists j' : J,
     abs_is_running_on_core sst1 j' cc = true /\
     abs_has_gteq_priority ws j' jX = true. 
Admitted. 


Lemma LocAbsSoundness_job_step_lemmaE5 {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> L1 * L2)
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores; 
            cs0 - free cores *)
         (cs000 cs0: list C)
         (rs0: list R)
         (* ls000 - locks from previous activations; 
            ls0 - locks already assigned in the current one *)
         (ls000: list (L1 * L2))
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the schedule so far *)
         (asgs: list (C * J))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                              findE ws j' = Some x ->
                              snd (fst x) = [c'])
         (K1: forall c' j', findE nps j' = Some c' ->
                            findE asgs c' = Some j' \/
                            InList (map fst asgs) c' = false)
       (* there is no spinning *)
         (K2: forall x, BBf x = true)
         (K3: forall ls0 ls1 ls, LLf ls1 ls000 ls0 jX = inl ls -> ls = ls1)  
         (K4: findER asgs jX = None) 
         (K5: RRf rs0 [] = rs0) 
         (K6: nodupECond ws = true)
         (schedsf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J) : 
     forall (sst1 : list (C * J) * (list R * list (L1 * L2) * list C))
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B)))
               (cc: C),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in prefix ws1 ws ->
        In cc cs000 ->
  (forall sst0,
            In sst0 schedsf ->        
            LocAbsCoreSoundness cs000 sst0 cc) ->    
  In sst1 (schedule_job_on_core
             R2L LLf RRf proper_deletion BBf cs0 rs0 ls000
             nps schedsf (jX, jInf) cc) ->
  LocAbsSoundness R2L rs0 ls000 ff2 ff4 nps ws sst1 jX cc. 

  unfold LocAbsSoundness.
  intros.

  unfold abs_can_run_on_core in H4.




  
Lemma deep_spec_to_high_spec_1 {C} {X1: BDT C} (cs0: list C) cc :
   InList cs0 cc = false ->
   (exists j' : J,
     abs_is_running_on_core sst1 j' cc = true /\
     abs_has_gteq_priority ws j' jX = true. 



  
  
Lemma deep_spec_to_high_spec_12 
     let ws1 := ws0 ++ [(jX, jInf)]
     in let cs_j := snd (fst jInf)                
     in prefix ws1 ws ->
        In cc cs000 ->
   (InList cs0 cc = false) \/    
   (InList cs0 cc = true /\ InList cs_j cc = false) ->
   abs_can_run_on_core ws jX cc = false.   

  
(********************)
  



    (* 1. c is not in the free set (OV 2 3) *)
    (InList cs0 cc = false /\
     sst1 = sst0) \/
    (* 2. jX cannot run on c (OV 1 3) *)    
    (InList cs0 cc = true /\
     InList cs_j cc = false /\
     sst1 = sst0) \/
    (* 3. jX is preemptible and blocked (OV 1 2) *)            
    (exists j1, LLf ls_j ls000 ls0 jX = inr j1 /\
                InList cs0 cc = true /\
                InList cs_j cc = true /\ 
                findE nps jX = None /\
                sst1 = sst0) \/
    (* 4. jX is preemptible, HP-schedulable on c and not blocked (OV 5) *)
    (exists ls2, LLf ls_j ls000 ls0 jX = inl ls2 /\
                 InList cs0 cc = true /\
                 InList cs_j cc = true /\
                 findE nps jX = None /\
                 sst1 = ((cc, jX) :: asgs,
                         (RRf rs0 rs_j,
                          ls0 ++ ls2,
                          remove T_eq_dec cc cs0))) \/
    (* 5. jX is NP-schedulable on c (OV 4) *)
    (findE nps jX = Some cc /\
     InList cs_j cc = true /\   
     sst1 = ((cc, jX) :: asgs,
             (RRf rs0 (fst dd2), ls0 ++ (snd dd2), remove T_eq_dec cc cs0))).
Proof.


(*************************************************************************)
(*************************************************************************)

(*       (K4: intersect cs0 (map snd nps) = nil) *)
(*       (K: nodupECond ws = true) *)
         (* jX is in the runqueue (derived) *)
(*       (K7: findE ws jX = Some jInf) *) 
(* need to ensure that the following is never the case:
 findE nps jX = Some c /\ 
    (InList cs0 c = false \/ InList cs_j c = false)
But this requires induction.
*)

(*    
  (* is the core good or not for the job? *)
  destruct acX.

  (****** 1. core is good for jX (rules 2 out) *)
    
  (****** 1.1. jX is NP (rules 3 out) *)

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.1. jX requests are satisfied (can be 1, 4 or 5) *)

  inversion H1; subst.

  (* is the core free? *)
  destruct Ncs0.

  (****** 1.1.1.1. c is free (rules 1 out) *)
  inversion H1; subst.
  
  right.
  right.
  right.
  left.   (* chooses 4, but could have been 5 *)
  econstructor 1 with (x:= ls1).
  simpl.
  split.
  auto.
  split.
  unfold proper_deletion in HeqNcs0.
  destruct (InList cs0 cc); auto.
  inversion HeqNcs0.
  split; auto.
  unfold proper_deletion in HeqNcs0.
  destruct (InList cs0 cc); auto.
  inversion HeqNcs0.
  auto.
  inversion HeqNcs0.

(* should consider mutually exclusive version of the properties? *)

  (****** 1.1.1.2. c is not free (rules 3, 4, 5 out) *)
  left.
  split; auto.
  eapply proper_deletion_None_aux_lemma; eauto.

  (****** 1.1.2. jX requests are not satisfied (rules 4 out) *)

  (* is the core free? *)
  destruct Ncs0.

  (****** 1.1.2.1. c is free (rules 1 out, must be 5) *)
  inversion H1; subst.
  eapply proper_deletion_Some_aux_lemma in HeqNcs0; eauto.

  assert (InList (map snd nps) cc = true) as N1.
  admit. (* from HeqjXnp *)
  intuition.

  (****** 1.1.2.2. c is not free (rules 1 out, must be 5) *)  
  (* difference between c and c0?? *)
*)  


(* MAIN LEMMA *)
Lemma LocAbsSoundness_step_lemma {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2)) 
         (ff4: L1 -> J)
         (K8: forall xs j, ff2 xs j =
                           filter (fun x => T_eqb (ff4 (fst x)) j) xs)
         (K2: forall ls1 ls2 ls3 j1 j2, inr j2 = LLf ls1 ls2 ls3 j1 ->
                             intersect (map fst (ff2 ls2 j1 ++ ls1))
                                       (map fst (ff2 (ls2 ++ ls3) j2)) <> nil)
         (nps: list (J * C))
         (K4: intersect cs0 (map snd nps) = nil)
         (ws: list (J * (list R * list C * B)))
         (K: nodupECond ws = true)
         (* the schedule so far *)
         (schedsf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
          
         (jX: J) (jInf: (list R * list C * B))
         (K7:  findE ws jX = Some jInf)
         (K6: forall sst, In sst schedsf ->
                          forall j, is_before (map fst ws) j jX = false ->
                                    ff2 (snd (fst (snd sst))) j = nil)
         (c: C)
         (K5: forall sst, In sst schedsf ->    
                          AbsSoundPrefix nps ws sst jX) : 
  LocAbsSoundness_new_step R2L LLf RRf proper_deletion BBf cs0 rs0 ls0
                       ff2 ff4 nps ws schedsf jX jInf c.
 
  unfold LocAbsSoundness_new_step.

  intros Kn K1.
  
  unfold LocAbsSoundness.
  intros sst1 H H1 H2.
  
  assert (LocAbsCoreSoundness cs0 nps sst1 c) as P1.
  eapply LocAbsCoreSoundness_point_lemma; eauto.
  
  remember jInf as jInf1.
  destruct jInf1 as [qqX bX].
  destruct qqX as [rsX csX].

  rename sst1 into sst.
  remember sst as sst1.
  destruct sst1 as [cj3 pp3].
  destruct pp3 as [pp3 cs3].
  destruct pp3 as [req3 lock3].

  unfold schedule_job_on_core in H.
  unfold schedule_job_aux_list in H.
  unfold schedule_job_aux_opt in H.
  
  remember (InList csX c) as acX.
  remember (findE nps jX) as jXnp. 

  assert (InList cs0 c = true) as J4.
  eapply InList_aux; eauto.
  
  (* first job or a following one? *)
  destruct schedsf. 
  
  (******** 1. ji is the first job *)
  simpl in H.

(*  rewrite app_nil_r in H. *)
  
  (* core is good or not for the job? *)
  destruct acX.

  (****** 1.1. core is good *)
  simpl in H.
  remember (LLf (map R2L rsX) ls0 nil jX) as rsatX.
  
  (* is the core an NP executing one? *)
  destruct jXnp.
  
  (****** 1.1.1. jX is NP, absurd from H1 *)
  simpl in H.
  unfold abs_is_running in H1; simpl in H1.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.1.1. reqs are satisfied *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  {- inversion H; subst.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   
  {- intuition. }

  (****** 1.1.1.2. reqs are not satisfied - jX blocked by j1 *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  {- inversion H; subst.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   
  {- intuition. }

  (****** 1.1.2. jX is not NP *)
  
  simpl in H.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.2.1. reqs are satisfied *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  Focus 2.
  intuition.
  
  unfold cond_opt_sched_output2 in H.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c cs0) as ccfX.

  (* is the job not spinning? *)
  destruct spinC.

  (***** 1.1.2.1.1.  the job is not spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.1.1.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.1.1.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion H; subst. 

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)

  unfold proper_deletion in HeqccfX.
   
  rewrite J4 in HeqccfX.
  inversion HeqccfX.

  (***** 1.1.2.1.2.  the job is spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.1.2.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.1.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. but this cannot be really the
  case, because c is not NP and jX is the first job to be scheduled. *)

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)

  unfold proper_deletion in HeqccfX.
  rewrite J4 in HeqccfX.
  inversion HeqccfX.

  (****** 1.1.2.2. reqs are not satisfied, the job is blocked by j1 *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  Focus 2.
  intuition.

  unfold cond_opt_sched_output3 in H.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c cs0) as ccfX.
  
  (* is the job not spinning? *)
  destruct spinC.

  (***** 1.1.2.2.1.  the job is not spinning *)

  inversion H; subst.
  
  (* is the core available? we don't need to ask; the job is blocked
   and it is not spinning, so the local condition does not matter, we
   just need the global one - that is, there is a blocking job, and
   this is j1; moreoever, jX is the first job, so j1 needs to have
   acquired the locks before the current activation. *)
  right.
  econstructor 1 with (x:=j1).
  right.

  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.

  rewrite Kn.
  simpl.
 
  (* the conclusion needs to follow from HeqrsatX *) 
  assert (intersect (map fst (ff2 ls0 jX ++ map R2L rsX))
                    (map fst (ff2 ls0 j1)) <> nil) as J3.
  { specialize (K2 (map R2L rsX) ls0 nil).
    simpl in K2.
    rewrite app_nil_r in K2.
    specialize (K2 jX j1 HeqrsatX).
    auto. }
  
(*  rewrite <- K8.
  rewrite <- K8. *)
  
  destruct (intersect (map fst (ff2 ls0 jX ++ map R2L rsX))
                      (map fst (ff2 ls0 j1))).
  intuition.
  auto.

(*  eapply K3. *)
  
  (***** 1.1.2.2.2.  the job is spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.2.2.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.2.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion H; subst. 

  unfold proper_deletion in HeqccfX.
   
  rewrite J4 in HeqccfX.
  inversion HeqccfX.
  
  (****** 1.2. core is not good for job *)
  simpl in H.
  destruct H.
  Focus 2.
  intuition.
  
  inversion H; subst.
  simpl in H2.

  unfold abs_can_run_on_core in H2.
  rewrite K7 in H2.
  simpl in H2.
  rewrite H2 in HeqacX.
  intuition.
  
  (******** 2. ji is one of the following jobs *)

  simpl in H1, H2. simpl.
  eapply map_aux_lemma in H.

  destruct H as [st0 H].
  destruct H as [J1 J2].
  
  remember st0 as st1.
  destruct st0 as [cjZ ppZ].
  destruct ppZ as [ppZ csZ].
  destruct ppZ as [rsZ lsZ].
  rewrite Heqst1 in J2.
  simpl in J2.
  
  remember (LLf (map R2L rsX) ls0 lsZ jX) as rsatX.

  (* core is good or not for the job? *)
  destruct acX.

  (****** 2.1. core is good *)
  simpl in J2.
  
  (* is the core an NP executing one? *)
  destruct jXnp.
  
  (****** 2.1.1. jX is NP, absurd from H2 *)
  simpl in J2.
  unfold abs_is_running in H2; simpl in H2.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 2.1.1.1. reqs are satisfied *)
  
  simpl in J2.
  inversion J2; subst.

  (* processing In *)
  {- unfold abs_is_running in H1.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   

  (****** 2.1.1.2. reqs are not satisfied - jX blocked by j1 *)
  
  simpl in J2.
  inversion J2; subst.

  (* processing In *)
  {- unfold abs_is_running in H1.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   
  
  (****** 2.1.2. jX is not NP *)
  
  simpl in J2.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 2.1.2.1. reqs are satisfied *)
  
  simpl in J2.
  
  unfold cond_opt_sched_output3 in J2.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c csZ) as ccfX.

  (* is the job not spinning? *)
  destruct spinC.

  (***** 2.1.2.1.1.  the job is not spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 2.1.2.1.1.1  the core is available *)
  simpl in J2.
  inversion J2; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 2.1.2.1.1.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion J2; subst. 

  (* K1, HeqjXnp and HeqccfX need to imply that c is in cjZ (using
     AbsCoreSoundness_lemma). therefore it is an already assigned
     core. hence the left conclusion follows. *)

  assert (InList csZ c = false) as W1.
  eapply proper_delation_aux_lemma; eauto.

  (* follows from K4 *)
  assert (InList (map snd nps) c = false) as W2.
  unfold intersect in K4; simpl in K4.

  eapply (InList_empty_intersect_lemma _ _ (map snd nps)).
  exact K4.
  
  exact K1.

  unfold LocAbsCoreSoundness in P1.
  specialize (P1 J4).

  simpl in P1.
  destruct P1.
  rewrite H in W1.
  intuition.

  destruct H.
  
  Focus 2.  
  rewrite H in W2.
  intuition.

  unfold AbsSoundPrefix in K5.
  
  assert (exists j1, InList cjZ (c, j1) = true) as P1.
  eapply InList_lemma_aux1; eauto.
  
  destruct P1 as [j1 P1].

  assert (abs_is_running_on_core (cjZ, (rsZ, lsZ, csZ)) j1 c = true) as P0.
  eapply (@InList_abs_is_running_on_core_lemma J R L1 L2 C X1 X4 X5)
    in P1; eauto.
      
  assert (abs_has_gteq_priority ws j1 jX = true \/
          abs_is_not_preemptible nps j1 = true) as P2.
  { specialize (K5 (cjZ, (rsZ, lsZ, csZ)) J1 j1 c P0); auto. }
 
  destruct P2.
  left.
  econstructor 1 with (x:=j1).

  split; auto.

  left.
  econstructor 1 with (x:=j1).

  split; auto.

  (* is the core available? *)
  destruct ccfX.

  (***** 2.1.2.1.2.1  the core is available *)
  simpl in J2.
  inversion J2; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 2.1.2.1.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion J2; subst. 

  (* K1, HeqjXnp and HeqccfX need to imply that c is in cjZ (using
     AbsCoreSoundness_lemma). therefore it is an already assigned
     core. hence the left conclusion follows. *)

  assert (InList csZ c = false) as W1.
  eapply proper_delation_aux_lemma; eauto.
  
  (* follows from K4 *)
  assert (InList (map snd nps) c = false) as W2.
  { eapply intersect_lemma_aux2; eauto. }

  unfold LocAbsCoreSoundness in P1.
  specialize (P1 J4).

  simpl in P1.
  destruct P1.
  rewrite H in W1.
  intuition.

  destruct H.
  
  Focus 2.  
  rewrite H in W2.
  intuition.

  unfold AbsSoundPrefix in K5.

  assert (exists j1, InList cjZ (c, j1) = true) as P1.
  { eapply InList_lemma_aux1; eauto. }

  destruct P1 as [j1 P1].

  assert (abs_is_running_on_core (cjZ, (rsZ, lsZ, csZ)) j1 c = true) as P0.
  { eapply (@InList_abs_is_running_on_core_lemma J R L1 L2 C X1 X4 X5)
      in P1; eauto. }
      
  assert (abs_has_gteq_priority ws j1 jX = true \/
       abs_is_not_preemptible nps j1 = true) as P2.
  { specialize (K5 (cjZ, (rsZ, lsZ, csZ)) J1 j1 c P0); auto. }

  destruct P2.

  left.
  econstructor 1 with (x:=j1).

  split.
  auto.
  left. auto.

  left.
  econstructor 1 with (x:=j1).

  split.
  auto.
  right.
  auto.

  (****** 2.1.2.2. reqs are not satisfied, the job is blocked by j1 *)
  
  simpl in J2.

  unfold cond_opt_sched_output3 in J2.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c csZ) as ccfX.
  
  (* is the job not spinning? *)
  destruct spinC.

  (***** 2.1.2.2.1.  the job is not spinning *)

  inversion J2; subst.
  
  (* is the core available? we don't need to ask; the job is blocked
   and it is not spinning, so the local condition does not matter, we
   just need the global one - that is, there is a blocking job, and
   this is j1 *)
  right.
  econstructor 1 with (x:=j1).

  (* is j1 higher priority or has it been persistently locking? *)
  (*  remember (findE (map (fun x => (snd x, fst x)) cjZ) j1) as W1. *)
  remember (is_before (map fst ws) j1 jX) as W1.
  
  destruct W1.

  (* 2.1.2.2.1.1.  j1 is higher priority than jX *)
  left.
  unfold abs_is_blocked_by_hpj.
  simpl.
  unfold new_block_list.
  simpl.
  rewrite <- HeqW1.
  simpl.
  rewrite Kn.
  simpl.

  unfold LocAbsCoreSoundness in P1.
  specialize (P1 J4).
  simpl in P1.
  
  (* the conclusion needs to follow from HeqrsatX *)
  specialize (K2 (map R2L rsX) ls0 lsZ jX j1 HeqrsatX).

  rewrite <- K8. (* rewrite <- K8. *)

  destruct (intersect (map fst (ff2 ls0 jX ++ map R2L rsX))
                      (map fst (ff2 (ls0 ++ lsZ) j1))).
  intuition.
  auto.

  (* 2.1.2.2.1.2.   j1 is not higher priority than jX *)
  right.
  
  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.

  rewrite Kn.
  simpl.
(*
  rewrite <- K8.
  rewrite <- K8.
*)
  symmetry in HeqW1.
  specialize (K6 (cjZ, (rsZ, lsZ, csZ)) J1 j1 HeqW1).
  simpl in K6.
  
  specialize (K2 (map R2L rsX) ls0 lsZ jX j1 HeqrsatX).

  assert (ff2 (ls0 ++ lsZ) j1 = ff2 ls0 j1 ++ ff2 lsZ j1) as P5.
  { rewrite (ff_split_aux_lemma ff2 ff4 K8 ls0 lsZ j1); eauto. }
    
  assert (ff2 (ls0 ++ lsZ) j1 = ff2 ls0 j1) as P4.
    rewrite P5.
    rewrite K6.
    rewrite app_nil_r; auto.

  rewrite <- P4.    
  destruct (intersect (map fst (ff2 ls0 jX ++ map R2L rsX))
                      (map fst (ff2 (ls0 ++ lsZ) j1))).
  intuition.
  auto.
  
  (***** 2.1.2.2.2.  the job is spinning *)

  (* is the core available? in principle, also here we don't need to
   ask; the job is blocked and it is spinning, so the local condition
   does not matter, we just need the global one - that is, there is a
   blocking job, and this is j1 *)
  right.
  econstructor 1 with (x:=j1).

  (* is j1 higher priority or has it persistently locking? *)
  (*  remember (findE (map (fun x => (snd x, fst x)) cjZ) j1) as W1. *)
  remember (is_before (map fst ws) j1 jX) as W1.
  
  destruct W1.

  (*********************)

  destruct ccfX.
  inversion J2; subst.
  
  (* 2.1.2.2.2.1.  j1 is higher priority than jX *)
  left.
  unfold abs_is_blocked_by_hpj.
  simpl.
  unfold new_block_list.
  simpl.
  rewrite <- HeqW1.
  simpl.
  rewrite Kn.
  simpl.
  
  unfold LocAbsCoreSoundness in P1.
  specialize (P1 J4).
  simpl in P1.

  specialize (K2 (map R2L rsX) ls0 lsZ jX j1 HeqrsatX).

  rewrite <- K8. (* rewrite <- K8. *)

  destruct (intersect (map fst (ff2 ls0 jX ++ map R2L rsX))
                      (map fst (ff2 (ls0 ++ lsZ) j1))).
  intuition.
  auto.

  inversion J2; subst.

  (* 2.1.2.2.2.1.  j1 is higher priority than jX *)
  left.
  unfold abs_is_blocked_by_hpj.
  simpl.
  unfold new_block_list.
  simpl.
  rewrite <- HeqW1.
  simpl.
  rewrite Kn.
  simpl.
  
  unfold LocAbsCoreSoundness in P1.
  specialize (P1 J4).
  simpl in P1.

  specialize (K2 (map R2L rsX) ls0 lsZ jX j1 HeqrsatX).

  rewrite <- K8. (* rewrite <- K8. *)

  destruct (intersect (map fst (ff2 ls0 jX ++ map R2L rsX))
                      (map fst (ff2 (ls0 ++ lsZ) j1))).
  intuition.
  auto.

  destruct ccfX.
  inversion J2; subst.
    
  (* 2.1.2.2.2.2.   j1 is not higher priority than jX *)
  right.
  
  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.

  rewrite Kn.
  simpl.

(*  rewrite <- K8.
  rewrite <- K8.
*)

  symmetry in HeqW1.
  specialize (K6 (cjZ, (rsZ, lsZ, csZ)) J1 j1 HeqW1).
  simpl in K6.
  
  specialize (K2 (map R2L rsX) ls0 lsZ jX j1 HeqrsatX).

  assert (ff2 (ls0 ++ lsZ) j1 = ff2 ls0 j1 ++ ff2 lsZ j1) as P5.
  { rewrite (ff_split_aux_lemma ff2 ff4); eauto. }
  
  assert (ff2 (ls0 ++ lsZ) j1 = ff2 ls0 j1) as P4.
  { rewrite P5.
    rewrite K6.
    rewrite app_nil_r; auto. }

  rewrite <- P4.    
  destruct (intersect (map fst (ff2 ls0 jX ++ map R2L rsX))
                      (map fst (ff2 (ls0 ++ lsZ) j1))).
  intuition.
  auto.
  
  inversion J2; subst.
  
  (* 2.1.2.2.2.2.   j1 is not higher priority than jX *)
  right.
  
  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.

  rewrite Kn.
  simpl.

(*  rewrite <- K8.
  rewrite <- K8.
*)
  symmetry in HeqW1.
  specialize (K6 (cjZ, (rsZ, lsZ, csZ)) J1 j1 HeqW1).
  simpl in K6.
  
  specialize (K2 (map R2L rsX) ls0 lsZ jX j1 HeqrsatX).

  assert (ff2 (ls0 ++ lsZ) j1 = ff2 ls0 j1 ++ ff2 lsZ j1) as P5.
  { rewrite (ff_split_aux_lemma ff2 ff4); eauto. }
   
  assert (ff2 (ls0 ++ lsZ) j1 = ff2 ls0 j1) as P4.
  { rewrite P5.
    rewrite K6.
    rewrite app_nil_r; auto. }

  rewrite <- P4.    
  destruct (intersect (map fst (ff2 ls0 jX ++ map R2L rsX))
                      (map fst (ff2 (ls0 ++ lsZ) j1))).
  intuition.
  auto.
  
  (****** 2.2. core is not good for job *)
  simpl in J2.
  inversion J2; subst.

  unfold abs_can_run_on_core in H2.

  rewrite Kn in H2.
  simpl in H2.
  
  rewrite H2 in HeqacX.
  intuition.
Qed.


(************************************************************************)

Lemma LocAbsSoundness_step_lemma_A {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2)) 
         (ff4: L1 -> J)
         (K8: forall xs j, ff2 xs j =
                           filter (fun x => T_eqb (ff4 (fst x)) j) xs)
         (K2: forall ls1 ls2 ls3 j1 j2, inr j2 = LLf ls1 ls2 ls3 j1 ->
                             intersect (map fst (ff2 ls2 j1 ++ ls1))
                                       (map fst (ff2 (ls2 ++ ls3) j2)) <> nil)
         (nps: list (J * C))
         (K4: intersect cs0 (map snd nps) = nil)
         (ws: list (J * (list R * list C * B)))
         (K: nodupECond ws = true)
         (* the schedule so far *)
         (schedsf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
          
         (jX: J) (jInf: (list R * list C * B))
         (K7:  findE ws jX = Some jInf)
         (K6: forall sst, In sst schedsf ->
                          forall j, is_before (map fst ws) j jX = false ->
                                    ff2 (snd (fst (snd sst))) j = nil) 
 (*    (forall sst, In sst prf -> nodupECond prf = true) -> *)
         (c: C)
         (K5: forall sst, In sst schedsf ->    
                          AbsSoundPrefix nps ws sst jX) :
     findE ws jX = Some jInf -> 
     In c cs0 -> 
     forall sst1 : list (C * J) * (list R * list (L1 * L2) * list C),    
        In sst1 (schedule_job_on_core
                   R2L LLf RRf proper_deletion
                   BBf cs0 rs0 ls0 nps schedsf (jX, jInf) c) ->
        LocAbsSoundness R2L rs0 ls0 ff2 ff4 nps ws sst1 jX c. 
     intros.
     eapply LocAbsSoundness_step_lemma; eauto.
Qed.  


Definition LocAbsSoundness_job_step {J B R L1 L2 C}
           {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2)) 
         (ff4: L1 -> J)
         (K8: forall xs j, ff2 xs j =
                           filter (fun x => T_eqb (ff4 (fst x)) j) xs)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (j1: J) (jx: (list R * list C * B))  : Prop :=
     findE ws j1 = Some jx ->       
     forall (sst1 : list (C * J) * (list R * list (L1 * L2) * list C))
            (c: C),    
       In c cs0 ->
       In sst1 (schedule_job_smwh 
                   R2L LLf RRf CCf BBf cs0 rs0 ls0 nps prf (j1, jx)) ->
        LocAbsSoundness R2L rs0 ls0 ff2 ff4 nps ws sst1 j1 c. 


Lemma map_sst_lemma (C S: Type) (P: S -> C -> Prop) (ssched: C -> list S)
      (cs: list C)  
      (K: forall sst1 c1, In c1 cs -> In sst1 (ssched c1) -> P sst1 c1) 
      (sst: S) 
        (K1: In sst (concat (map ssched cs))) :
  forall c, In c cs -> P sst c.
Admitted.

Lemma LocAbsSoundness_job_step_lemma {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2)) 
         (ff4: L1 -> J)
         (K8: forall xs j, ff2 xs j =
                           filter (fun x => T_eqb (ff4 (fst x)) j) xs)
         (K2: forall ls1 ls2 ls3 j1 j2, inr j2 = LLf ls1 ls2 ls3 j1 ->
                             intersect (map fst (ff2 ls2 j1 ++ ls1))
                                       (map fst (ff2 (ls2 ++ ls3) j2)) <> nil)
         (nps: list (J * C))
         (K4: intersect cs0 (map snd nps) = nil)
         (* the runqueue *)
         (ws: list (J * (list R * list C * B)))
         (PRel: list J -> J -> J -> bool)  
         (K: nodupECond ws = true)
         (* the schedule so far *)
         (schedsf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* jX is in the runqueue *)
         (K7: findE ws jX = Some jInf)
         (* all the jobs already scheduled at the current round are
            either higher priority of jX or are NP (this means that jX
            needs to be the last job to have been processed in the
            current round) *)
         (K5: forall sst, In sst schedsf ->    
                          AbsSoundPrefix nps ws sst jX)
         (* all the jobs coming after jX in the runqueue haven't been
            assigned any new reasources in this round (this also means
            that jX needs to be the last job to have been processed in
            the current round) *)
         (K6: forall sst, In sst schedsf ->
                          forall j, is_before (map fst ws) j jX = false ->
                                    ff2 (snd (fst (snd sst))) j = nil) :
  LocAbsSoundness_job_step R2L LLf RRf proper_deletion BBf cs0 rs0 ls0
                       ff2 ff4 K8 nps ws schedsf jX jInf.
  unfold LocAbsSoundness_job_step.
  
  intros Kn.
  
  intros sst1 c H H1.
  revert H.
  revert c.

  unfold schedule_job_smwh in H1.

  eapply (map_sst_lemma C (list (C * J) * (list R * list (L1 * L2) * list C))
          (fun sst1 => LocAbsSoundness R2L rs0 ls0 ff2 ff4 nps ws sst1 jX)   
          (schedule_job_on_core R2L LLf RRf
                                           proper_deletion BBf cs0 rs0
                                           ls0 nps schedsf (jX, jInf))
          cs0
          _
          sst1 H1).
 Unshelve.
 intros.
 simpl.
 revert H0.
 revert sst0.
 clear H1.
 clear sst1.
 revert H.
 revert Kn.
 eapply LocAbsSoundness_step_lemma_A; eauto.
Qed. 



(*
 **************************************************************
  MAJOR DOUBT: should this have been proved wrt
   schedule_job_aux_list?
  that is, from one history rather than from a list of them... 
*)
Lemma LocAbsSoundness_job_step_lemmaE3 {J B R L C}
      {X1: BDT J} {X5: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L ->
               J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* there is no spinning *)
         (K0: forall x, BBf x = true)
         (cs0: list C)
         (rs0: list R)
         (ls000 ls0: list L)
         (nps: list (J * C))
         (K4: intersect cs0 (map snd nps) = nil)
         (* the runqueue *)
         (ws: list (J * (list R * list C * B)))
(*         (PRel: list J -> J -> J -> bool)   *)
         (K: nodupECond ws = true)
         (* the schedule so far *)
         (asgs: list (C * J))
(*         (ssts0: list (list (C * J) * (list R * list L * list C))) *)
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* jX is in the runqueue *)
         (K7: findE ws jX = Some jInf) :

     let sst0 := (asgs, (rs0, ls0, cs0))
     in forall (sst1 : list (C * J) * (list R * list L * list C))
            (ws0: list (J * (list R * list C * B)))
            (c: C),
     let ws1 := ws0 ++ [(jX, jInf)] 
     in prefix ws1 ws ->
        (* too strong: means the core is free *)
        In c cs0 ->
        (* replaces condition K5 *)   
        (forall j',
            abs_is_running sst0 j' = true ->
            findE ws0 j' <> None \/ findE nps j' <> None) ->   
        not (abs_is_running sst1 jX = true) ->
        not_blocked ws sst0 (jX, jInf) ->         
        abs_can_run_on_core ws jX c = true ->
        sst1 = (schedule_job_aux_list 
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 (jX, jInf) c cs0 rs0 ls0 asgs) ->
        (exists j': J,
           (abs_is_running_on_core sst1 j' c = true) /\
           (abs_has_gteq_priority ws j' jX = true \/
            abs_is_not_preemptible nps j' = true)) /\
        (forall j', abs_is_running sst1 j' = true ->
            findE ws1 j' <> None \/ findE nps j' <> None).
Proof.
  intros.

  remember jInf as jInf1.
  destruct jInf1 as [qqX bX].
  destruct qqX as [rsX csX].

  assert (InList cs0 c = true) as J4.
  eapply InList_aux; eauto.

  rename sst1 into sst.
  remember sst as sst1.
  destruct sst1 as [cj3 pp3].
  destruct pp3 as [pp3 cs3].
  destruct pp3 as [req3 lock3].
  
  unfold schedule_job_aux_list in H5.
  unfold schedule_job_aux_opt in H5.

  remember (InList csX c) as acX.
  remember (findE nps jX) as jXnp.  
  
  (* core is good or not for the job? *)
  destruct acX.

  (****** 1. core is good *)
  remember (LLf (map R2L rsX) ls000 ls0 jX) as rsatX.
  
  (* is the core an NP executing one? *)
  destruct jXnp.
  
  (****** 1.1. jX is NP, absurd from H2 *)

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.1. reqs are satisfied *)
  
  unfold abs_is_running in H2; simpl in H2.
  inversion H5; subst.
  simpl in H2.

  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (****** 1.1.2. reqs are not satisfied - jX blocked by j1 *)
  
  inversion H5; subst.
  
  simpl in H2.

  unfold abs_is_running in H2; simpl in H2.

  destruct (T_eq_dec jX jX).
  intuition.
  intuition.
  
  (****** 1.2. jX is not NP *)
  
  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.2.1. reqs are satisfied *)
    
  unfold cond_opt_sched_output3 in H5.

  (* no spinning *)
  rewrite K0 in H5.

  unfold proper_deletion in H5.
  rewrite J4 in H5.
  inversion H5; subst.
  
  unfold abs_is_running in H2; simpl in H2.

  destruct (T_eq_dec jX jX).
  intuition.
  intuition.
  
  (****** 1.2.2. reqs are not satisfied *)

  (* contradiction with H3 *)
  admit.

  (****** 2. core is not good *)

  inversion H5; subst.
  unfold abs_can_run_on_core in H4.
  
  (* contradiction follows from HeqacX and H4, considering there 
     are no duplicates in ws, and ws1 is a prefix of ws *)
  admit.
Admitted.


Lemma LocAbsSoundness_job_step_lemmaE4 {J B R L C}
      {X1: BDT J} {X5: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L ->
               J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* cs000 - present cores; 
            cs0 - free cores *)
         (cs000 cs0: list C)
         (rs0: list R)
         (* ls000 - locks from previous activations; 
            ls0 - locks already assigned in the current one *)
         (ls000 ls0: list L)
         (nps: list (J * C))
         (* the overall runqueue *)
         (ws: list (J * (list R * list C * B)))
         (* the schedule so far *)
         (asgs: list (C * J))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* sanity condition on NP jobs and cores *)
         (K0: forall j' c' x, findE nps j' = Some c' ->
                            findE ws j' = Some x ->
                            snd (fst x) = [c']) :
(*       (* there is no spinning *)
         (K0: forall x, BBf x = true) *)
(*       (K4: intersect cs0 (map snd nps) = nil) *)
(*       (K: nodupECond ws = true) *)
         (* jX is in the runqueue (derived) *)
(*       (K7: findE ws jX = Some jInf) *) 

     (* the start state *)
     let sst0 := (asgs, (rs0, ls0, cs0))
     in forall (sst1 : list (C * J) * (list R * list L * list C))
               (* the jobs in rqueue that have already been processed *)
               (ws0: list (J * (list R * list C * B)))
               (c: C),
     let ws1 := ws0 ++ [(jX, jInf)]
     (* requests of jX *)                   
     in let rs_j := fst (fst jInf)
     (* new locks for jX *)                     
     in let ls_j := map R2L rs_j
     in let dd2 := match LLf ls_j ls000 ls0 jX with
                   | inl _ => (rs_j, ls_j) | inr _ => (nil, nil) end
     (* cores where jX can run *)                
     in let cs_j := snd (fst jInf)                
     in prefix ws1 ws ->
        In c cs000 ->
        sst1 = (schedule_job_aux_list 
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 (jX, jInf) c cs0 rs0 ls0 asgs) ->

    LocAbsCoreSoundness cs000 nps sst0 c ->    
    (* 1. c is not in the free set (OV 2 3) *)
    (InList cs0 c = false /\
     sst1 = sst0) \/
    (* 2. jX cannot run on c (OV 1 3) *)    
    (InList cs_j c = false /\
     sst1 = sst0) \/
    (* 3. jX is preemptible and blocked (OV 1 2) *)            
    (exists j1, LLf ls_j ls000 ls0 jX = inr j1 /\
                findE nps jX = None /\
                sst1 = sst0) \/
    (* 4. jX is HP-schedulable on c and not blocked (OV 5) *)
    (exists ls2, LLf ls_j ls000 ls0 jX = inl ls2 /\
                 InList cs0 c = true /\
                 InList cs_j c = true /\
                 sst1 = (asgs ++ [(c, jX)],
                         (rs0 ++ rs_j,
                          ls0 ++ ls2,
                          remove T_eq_dec c cs0))) \/
    (* 5. jX is NP-schedulable on c (OV 4) *)
    (findE nps jX = Some c /\
     InList cs0 c = true /\
     InList cs_j c = true /\     
     sst1 = (asgs ++ [(c, jX)],
             (rs0 ++ (fst dd2),
              ls0 ++ (snd dd2),
              remove T_eq_dec c cs0))).            
(* need to ensure that the following is never the case:
 findE nps jX = Some c /\ 
    (InList cs0 c = false \/ InList cs_j c = false)
But this requires induction.
*)

Proof.
  unfold LocAbsCoreSoundness.
  intros.
  
  remember jInf as jInf1.
  destruct jInf1 as [qqX bX].
  destruct qqX as [rsX csX].

  assert (InList cs000 c = true) as J4.
  eapply InList_aux; eauto.

  rename sst1 into sst.
  remember sst as sst1.
  destruct sst1 as [cj3 pp3].
  destruct pp3 as [pp3 cs3].
  destruct pp3 as [req3 lock3].
  
  specialize (H2 J4).
  simpl in H2.
  
  unfold schedule_job_aux_list in H1.
  unfold schedule_job_aux_opt in H1.
  simpl.

  remember (InList csX c) as acX.
  remember (findE nps jX) as jXnp.
  remember (LLf (map R2L rsX) ls000 ls0 jX) as rsatX.
  
  (* is the core good or not for the job? *)
  destruct acX.

  (****** 1. core is good (can't be 1) *)
  
  (* is the core an NP executing one? *)
  destruct jXnp.
  
  (****** 1.1. jX is NP (must be 4 or 5) *)

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.1 jX requests are satisfied (can be 4 or 5) *)
  simpl in H1.
  
  inversion H1; subst.
  
  right.
  right.
  right.
  left.
  econstructor 1 with (x:= ls1).
  simpl.
  split.
  auto.
  split.
  
  
  
  simpl in H1. 
  
  unfold abs_is_running in H3; simpl in H3.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.1.2. reqs are not satisfied - jX blocked by j1 *)
  

  
Lemma LocAbsSoundness_job_step_lemmaE4 {J B R L C}
      {X1: BDT J} {X5: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L ->
               J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
(*         (* there is no spinning *)
         (K0: forall x, BBf x = true) *)
         (cs000 cs0: list C)
         (rs0: list R)
         (ls000 ls0: list L)
         (nps: list (J * C))
(*         (K4: intersect cs0 (map snd nps) = nil) *)
         (* the runqueue *)
         (ws: list (J * (list R * list C * B)))
(*         (K: nodupECond ws = true) *)
         (* the schedule so far *)
         (asgs: list (C * J))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* jX is in the runqueue (derived) *)
(*         (K7: findE ws jX = Some jInf) *) :

     let sst0 := (asgs, (rs0, ls0, cs0))
     in forall (sst1 : list (C * J) * (list R * list L * list C))
               (ws0: list (J * (list R * list C * B)))
               (c: C),
     let ws1 := ws0 ++ [(jX, jInf)] 
     in prefix ws1 ws ->
        In c cs000 ->
        sst1 = (schedule_job_aux_list 
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 (jX, jInf) c cs0 rs0 ls0 asgs) ->

        LocAbsCoreSoundness cs000 nps sst0 c -> 
        (forall j',
            abs_is_running sst0 j' = true ->
            (findE ws0 j' <> None \/ findE nps j' <> None)) ->
        LocAbsCoreSoundness cs000 nps sst1 c /\ 
        (forall j',
            abs_is_running sst1 j' = true ->
            (findE ws1 j' <> None \/ findE nps j' <> None)).
Proof.
  unfold LocAbsCoreSoundness.
  intros.
  assert (InList cs000 c = true) as J1.
  admit.
  split.
  intro H4.
  specialize (H2 H4).
  
  
  
  




Lemma LocAbsSoundness_job_step_lemmaE4 {J B R L C}
      {X1: BDT J} {X5: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L ->
               J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (* there is no spinning *)
         (K0: forall x, BBf x = true)
         (cs0: list C)
         (rs0: list R)
         (ls000 ls0: list L)
         (nps: list (J * C))
         (K4: intersect cs0 (map snd nps) = nil)
         (* the runqueue *)
         (ws: list (J * (list R * list C * B)))
(*         (PRel: list J -> J -> J -> bool)   *)
         (K: nodupECond ws = true)
         (* the schedule so far *)
         (asgs: list (C * J))
(*         (ssts0: list (list (C * J) * (list R * list L * list C))) *)
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* jX is in the runqueue *)
         (K7: findE ws jX = Some jInf) :

     let sst0 := (asgs, (rs0, ls0, cs0))
     in forall (sst1 : list (C * J) * (list R * list L * list C))
               (ws0: list (J * (list R * list C * B)))
               (c: C),
     let ws1 := ws0 ++ [(jX, jInf)] 
     in prefix ws1 ws ->
        sst1 = (schedule_job_aux_list 
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 (jX, jInf) c cs0 rs0 ls0 asgs) ->

        LocAbsCoreSoundness cs0 nps sst0 c -> 
        (forall j',
            abs_is_running sst0 j' = true ->
            (findE ws0 j' <> None \/ findE nps j' <> None)) ->
        LocAbsCoreSoundness cs0 nps sst1 c /\ 
        (forall j',
            abs_is_running sst1 j' = true ->
            (findE ws1 j' <> None \/ findE nps j' <> None)).



  

        
        LocAbsCoreSoundness cs0 nps sst0 -> 
        (forall j',
            abs_is_running sst0 j' = true ->
            (findE ws j' <> None /\
             (forall j'', In j'' ws -> ~ In j'' ws0 ->
                          abs_has_gteq_priority ws j' (fst j'') = true))
            \/ findE nps j' <> None) ->
        LocAbsCoreSoundness cs0 nps sst1 /\ 
        (forall j',
            abs_is_running sst1 j' = true ->
            (findE ws j' <> None /\
             (forall j'', In j'' ws -> ~ In j'' ws1 ->
                          abs_has_gteq_priority ws j' (fst j'') = true))
            \/ findE nps j' <> None).


  (***************)
  
        not (abs_is_running sst1 jX = true) ->
        not_blocked ws sst0 (jX, jInf) ->         
        abs_can_run_on_core ws jX c = true ->
        sst1 = (schedule_job_aux_list 
                   R2L LLf RRf proper_deletion
                   BBf nps ls000 (jX, jInf) c cs0 rs0 ls0 asgs) ->
        (exists j': J,
           (abs_is_running_on_core sst1 j' c = true) /\
           (abs_has_gteq_priority ws j' jX = true \/
            abs_is_not_preemptible nps j' = true)) /\
        (forall j', abs_is_running sst1 j' = true ->
            findE ws1 j' <> None \/ findE nps j' <> None).
Proof.
  intros.

  remember jInf as jInf1.
  destruct jInf1 as [qqX bX].
  destruct qqX as [rsX csX].

  rename sst1 into sst.
  remember sst as sst1.
  destruct sst1 as [cj3 pp3].
  destruct pp3 as [pp3 cs3].
  destruct pp3 as [req3 lock3].
  
  unfold schedule_job_aux_list in H4.
  unfold schedule_job_aux_opt in H4.

  remember (InList csX c) as acX.
  remember (findE nps jX) as jXnp.  
  
  (* core is good or not for the job? *)
  destruct acX.

  (****** 1. core is good *)
  remember (LLf (map R2L rsX) ls000 ls0 jX) as rsatX.
  
  (* is the core an NP executing one? *)
  destruct jXnp.
  
  (****** 1.1. jX is NP, absurd from H2 *)

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.1. reqs are satisfied *)
  
  unfold abs_is_running in H1; simpl in H1.
  inversion H4; subst.
  simpl in H1.

  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (****** 1.1.2. reqs are not satisfied - jX blocked by j1 *)
  
  inversion H4; subst.
  
  simpl in H1.

  unfold abs_is_running in H1; simpl in H1.

  destruct (T_eq_dec jX jX).
  intuition.
  intuition.
  
  (****** 1.2. jX is not NP *)
  
  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.2.1. reqs are satisfied *)
    
  unfold cond_opt_sched_output3 in H4.

  (* no spinning *)
  rewrite K0 in H4.

  unfold proper_deletion in H4.
  rewrite J4 in H5.
  inversion H5; subst.
  
  unfold abs_is_running in H2; simpl in H2.

  destruct (T_eq_dec jX jX).
  intuition.
  intuition.
  
  (****** 1.2.2. reqs are not satisfied *)

  (* contradiction with H3 *)
  admit.

  (****** 2. core is not good *)

  inversion H5; subst.
  unfold abs_can_run_on_core in H4.
  
  (* contradiction follows from HeqacX and H4, considering there 
     are no duplicates in ws, and ws1 is a prefix of ws *)
  admit.
Admitted.
  
  
    

  



Lemma LocAbsSoundness_job_step_lemmaE2 {J B R L C}
      {X1: BDT J} {X5: BDT C}
         (R2L: R -> L)
         (LLf: list L -> list L -> list L ->
               J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (nps: list (J * C))
         (K4: intersect cs0 (map snd nps) = nil)
         (* the runqueue *)
         (ws: list (J * (list R * list C * B)))
         (PRel: list J -> J -> J -> bool)  
         (K: nodupECond ws = true)
         (* the schedule so far *)
         (ssts0: list (list (C * J) * (list R * list L * list C)))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* jX is in the runqueue *)
         (K7: findE ws jX = Some jInf) :
  
     forall (sst1 : list (C * J) * (list R * list L * list C))
            (ws0: list (J * (list R * list C * B)))
            (c: C),
     let ws1 := ws0 ++ [(jX, jInf)] 
     in prefix ws1 ws ->
        In c cs0 ->
        (* replaces condition K5 *)   
        (forall j' sst,
            In sst ssts0 -> 
            abs_is_running sst j' = true ->
            findE ws0 j' <> None \/ findE nps j' <> None) ->   
        not (abs_is_running sst1 jX = true) ->
        (forall sst, In sst ssts0 -> not_blocked ws sst (jX, jInf)) ->         
        abs_can_run_on_core ws jX c = true ->
        In sst1 (schedule_job_on_core
                   R2L LLf RRf proper_deletion
                   BBf cs0 rs0 ls0 nps ssts0 (jX, jInf) c) ->
        (exists j': J,
           (abs_is_running_on_core sst1 j' c = true) /\
           (abs_has_gteq_priority ws j' jX = true \/
            abs_is_not_preemptible nps j' = true)) /\
        (forall j', abs_is_running sst1 j' = true ->
            findE ws1 j' <> None \/ findE nps j' <> None).
Proof.
  intros sst1 ws0 c.
  intros H H0 H1 H2 H3 H4 H5 J2.
  
  remember jInf as jInf1.
  destruct jInf1 as [qqX bX].
  destruct qqX as [rsX csX].

  rename sst1 into sst.
  remember sst as sst1.
  destruct sst1 as [cj3 pp3].
  destruct pp3 as [pp3 cs3].
  destruct pp3 as [req3 lock3].

  unfold schedule_job_on_core in J2.
  unfold schedule_job_aux_list in J2.
  unfold schedule_job_aux_opt in J2.
  
  remember (InList csX c) as acX.
  remember (findE nps jX) as jXnp. 

  assert (InList cs0 c = true) as J4.
  eapply InList_aux; eauto.
  
  (* first job or a following one? *)
  destruct ssts0. 
  
  (******** 1. ji is the first job *)
  simpl in J2.
     
  (* core is good or not for the job? *)
  destruct acX.

  (****** 1.1. core is good *)
  simpl in J2.
  remember (LLf (map R2L rsX) ls0 nil jX) as rsatX.
  
  (* is the core an NP executing one? *)
  destruct jXnp.

  (****** 2.1.1. jX is NP, absurd from H2 *)
  unfold abs_is_running in H3; simpl in H3.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.1.2. reqs are not satisfied - jX blocked by j1 *)
  
  simpl in J2.

  (* processing In *)
  destruct J2 as [J2 | J2].
  {- inversion J2; subst.
     simpl in H3.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   
  {- intuition. }

  (****** 1.1.2. jX is not NP *)
  
  simpl in J2.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.2.1. reqs are satisfied *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  Focus 2.
  intuition.
  
  unfold cond_opt_sched_output2 in H.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c cs0) as ccfX.

  (* is the job not spinning? *)
  destruct spinC.

  (***** 1.1.2.1.1.  the job is not spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.1.1.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.1.1.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion H; subst. 

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)

  unfold proper_deletion in HeqccfX.
   
  rewrite J4 in HeqccfX.
  inversion HeqccfX.

  (***** 1.1.2.1.2.  the job is spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.1.2.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.1.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. but this cannot be really the
  case, because c is not NP and jX is the first job to be scheduled. *)

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)

  unfold proper_deletion in HeqccfX.
  rewrite J4 in HeqccfX.
  inversion HeqccfX.

  (****** 1.1.2.2. reqs are not satisfied, the job is blocked by j1 *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  Focus 2.
  intuition.

  unfold cond_opt_sched_output3 in H.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c cs0) as ccfX.
  
  (* is the job not spinning? *)
  destruct spinC.

  (***** 1.1.2.2.1.  the job is not spinning *)

  inversion H; subst.
  
  (* is the core available? we don't need to ask; the job is blocked
   and it is not spinning, so the local condition does not matter, we
   just need the global one - that is, there is a blocking job, and
   this is j1; moreoever, jX is the first job, so j1 needs to have
   acquired the locks before the current activation. *)
  right.
  econstructor 1 with (x:=j1).
  right.

  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.

  rewrite Kn.
  simpl.
 
  (* the conclusion needs to follow from HeqrsatX *) 
  assert (intersect (map fst (ff2 ls0 jX ++ map R2L rsX))
                    (map fst (ff2 ls0 j1)) <> nil) as J3.
  { specialize (K2 (map R2L rsX) ls0 nil).
    simpl in K2.
    rewrite app_nil_r in K2.
    specialize (K2 jX j1 HeqrsatX).
    auto. }
  
(*  rewrite <- K8.
  rewrite <- K8. *)
  
  destruct (intersect (map fst (ff2 ls0 jX ++ map R2L rsX))
                      (map fst (ff2 ls0 j1))).
  intuition.
  auto.

(*  eapply K3. *)
  
  (***** 1.1.2.2.2.  the job is spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.2.2.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.2.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion H; subst. 

  unfold proper_deletion in HeqccfX.
   
  rewrite J4 in HeqccfX.
  inversion HeqccfX.
  
  (****** 1.2. core is not good for job *)
  simpl in H.
  destruct H.
  Focus 2.
  intuition.
  
  inversion H; subst.
  simpl in H2.

  unfold abs_can_run_on_core in H2.
  rewrite K7 in H2.
  simpl in H2.
  rewrite H2 in HeqacX.
  intuition.
 

  
Lemma LocAbsSoundness_job_step_lemmaE1 {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2)) 
         (ff4: L1 -> J)
         (K8: forall xs j, ff2 xs j =
                           filter (fun x => T_eqb (ff4 (fst x)) j) xs)
         (K2: forall ls1 ls2 ls3 j1 j2, inr j2 = LLf ls1 ls2 ls3 j1 ->
                             intersect (map fst (ff2 ls2 j1 ++ ls1))
                                       (map fst (ff2 (ls2 ++ ls3) j2)) <> nil)
         (nps: list (J * C))
         (K4: intersect cs0 (map snd nps) = nil)
         (* the runqueue *)
         (ws: list (J * (list R * list C * B)))
         (PRel: list J -> J -> J -> bool)  
         (K: nodupECond ws = true)
         (* the schedule so far *)
         (schedsf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (* the job being processed *) 
         (jX: J) (jInf: (list R * list C * B))
         (* jX is in the runqueue *)
         (K7: findE ws jX = Some jInf)
         (* all the jobs already scheduled at the current round are
            either higher priority of jX or are NP (this means that jX
            needs to be the last job to have been processed in the
            current round) *)
         (K5: forall sst, In sst schedsf ->    
                          AbsSoundPrefix nps ws sst jX)
         (* all the jobs coming after jX in the runqueue haven't been
            assigned any new reasources in this round (this also means
            that jX needs to be the last job to have been processed in
            the current round) *)
         (K6: forall sst, In sst schedsf ->
                          forall j, is_before (map fst ws) j jX = false ->
                                    ff2 (snd (fst (snd sst))) j = nil) :
     forall (sst1 : list (C * J) * (list R * list (L1 * L2) * list C))
            (ws0: list (J * (list R * list C * B)))
            (c: C),    
       prefix (ws0 ++ [(jX, jInf)]) ws -> 
       In c cs0 ->
       In sst1 (schedule_job_smwh 
                  R2L LLf RRf proper_deletion
                  BBf cs0 rs0 ls0 nps schedsf (j1, jx)) ->
        LocAbsSoundness R2L rs0 ls0 ff2 ff4 nps ws sst1 j1 c. 



  LocAbsSoundness_job_step R2L LLf RRf proper_deletion BBf cs0 rs0 ls0
                       ff2 ff4 K8 nps ws schedsf jX jInf.




      
Lemma fold_schedule_jobs_dec {J B R L1 L2 C}
           {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (w: (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C))) : 
       let prf1 := fold_schedule_job 
                        R2L LLf RRf CCf BBf cs0 rs0 ls0 nps ws prf
       in fold_schedule_job 
                  R2L LLf RRf CCf BBf cs0 rs0 ls0 nps (ws ++ [w]) prf =
          schedule_job_smwh R2L LLf RRf CCf BBf cs0 rs0 ls0 nps prf1 w.  
Admitted.  


Definition LocAbsSoundness_big_step {J B R L1 L2 C}
           {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2)) 
         (ff4: L1 -> J)
         (K8: forall xs j, ff2 xs j =
                           filter (fun x => T_eqb (ff4 (fst x)) j) xs)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))  :
  Prop :=
  forall (sst1 : list (C * J) * (list R * list (L1 * L2) * list C))
         (ws0: list (J * (list R * list C * B))),
       prefix ws0 ws -> 
       In sst1 (fold_schedule_job 
                  R2L LLf RRf CCf BBf cs0 rs0 ls0 nps ws0 prf) ->
       forall j c,
         In c cs0 ->
         findE ws0 j <> None -> 
         LocAbsSoundness R2L rs0 ls0 ff2 ff4 nps ws sst1 j c. 
(* introduce an abstract order relation, maybe? not really needed, as
   higher-priority at the abstract level is expressed as ordering in
   the queue. Here we are reasoning about ws0, a prefix of the full
   runqueue. We need to reason inductively on the length of ws0.  We
   can use fold_schedule_jobs_dec to bring the goal in such a form to
   apply LocAbsSoundness_job_step_lemma, as a step lemma. There the
   problem is going to be with K5 and K6. Or maybe ab abstract order
   relation would really help?  *)

Definition LocAbsSoundness_full_step {J B R L1 L2 C}
           {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2)) 
         (ff4: L1 -> J)
         (K8: forall xs j, ff2 xs j =
                           filter (fun x => T_eqb (ff4 (fst x)) j) xs)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B))) :
  Prop :=
     forall (sst1 : list (C * J) * (list R * list (L1 * L2) * list C)),
       In sst1 (mk_schedule_jobs
                  R2L LLf RRf CCf BBf cs0 rs0 ls0 nps ws) ->
       forall j c,
         In c cs0 ->
         findE ws j <> None -> 
         LocAbsSoundness R2L rs0 ls0 ff2 ff4 nps ws sst1 j c. 

Print fold_left.


(* A formal framework for verified CPU scheduling.

As part of the TCB of a critical system, a scheduler can benefit from
formal verification. This may address different aspects, including
functional correctness, compliance with the specification of
scheduling policies, and schedulability properties. While the Prosa
library provides a formal basis for the verification of schedulability
analisys, and the verification of specific schedulers has been
addressed several times in the literature, up to now there has been
little in the way of a framework generically supporting top-down
development and verification of CPU schedulers. In this talk we
present our work on the formalisation of such a framework in Coq,
relying on an abstract model parametrised with core architecture,
scheduling policies and, in presence of concurrency, locking
protocols. We will illustrate the parametric model, the generic
definition of scheduler correctness, and its verification.


A CPU scheduler can be part of the TCB of a critical system, hence
desirably a target of formal verification that may address different
aspects, including its functional correctness, its compliance with the
specification of scheduling policies, its schedulability properties
with respect to given task sets. While the Prosa library provides a
formal basis for the verification of schedulability analisys, and the
verification of specific schedulers has already been addressed many
times in the past, what has been missing up to now is a framework to
support in a generic way the development and verification of
schedulers that comply with given policies and, in presence of
concurrency, with locking protocols. In this talk we introduce such a
framework, illustrating the generic model, the generic definition of
scheduler correctness, and its verification.

*)



(************************************************************************)
(************************************************************************)
(************************************************************************)
(************************************************************************)
(************************************************************************)

(*
Definition AbsSoundness_prefixN {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list R -> list R ->
               list (L1 * L2) -> list (L1 * L2) ->
               option (list (L1 * L2)) * list R)
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff1: list R -> J -> list R)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff3: list L1 -> bool)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B))) (n: nat) : Prop :=
  let ls := map fst ws 
  in let ssts := mk_allpathsK6L R2L LLf CCf cs0 rs0 ls0 ws
  in forall sst, In sst ssts -> 
      forall j: J, InList (firstn n ls) j = true ->
                   AbsSoundness R2L LLf CCf cs0 rs0 ls0
                                ff1 ff2 ff3 nps ws sst j.             
*)

(*
      (R2L: R -> (L1 * L2))
         (LLf: list R -> list R ->
               list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J) * list R)
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff1: list R -> J -> list R)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff3: list L1 -> bool)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) : Prop :=

  let j1 := fst ji
  in let ws1 := ws ++ [ji]                 
  in forall sst : list (C * J) * (list R * list (L1 * L2) * list C),
     In sst (fold_schedule_job R2L LLf CCf BBf cs0 rs0 ls0 nps ws1 prf) ->
     (forall j : J,
       InList (map fst ws) j = true ->
       AbsSoundness R2L rs0 ls0 ff1 ff2 ff3 nps ws1 sst j) ->
      AbsSoundness R2L rs0 ls0 ff1 ff2 ff3 nps ws1 sst j1. 
*)

(*
Lemma LocAbsSoundness_step_lemma {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) (c: C) :
  
  LocAbsSoundness_step R2L LLf RRf CCf BBf cs0 rs0 ls0
                       ff2 ff4 nps ws prf ji c.
  
  unfold LocAbsSoundness_step.

  intros K K0 K1.
  unfold LocAbsSoundness.
  intros sst0 sst1 H H0 H1 H2 H3.
    
(*  unfold schedule_job in H0. *)

  remember ji as ji1.
  destruct ji1 as [jX ppX].
  destruct ppX as [qqX bX].
  destruct qqX as [rsX csX].

  rename sst1 into sst.
  remember sst as sst1.
  destruct sst1 as [cj3 pp3].
  destruct pp3 as [pp3 cs3].
  destruct pp3 as [req3 lock3].

  rename prf into schedsf.

  (* first job or a following one? *)
  destruct schedsf. 
*)

Definition LocAbsSoundness_new_step2 {J B R L1 L2 C}
           {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff4: L1 -> J)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (j1: J) (jx: (list R * list C * B)) (c: C) : Prop :=

  let ff2 := fun xs j => filter (fun x => T_eqb (ff4 (fst x)) j) xs
  in findE ws j1 = Some jx -> 
(*     nodupECond ws = true -> *)
(*     (forall sst, In sst prf -> nodupECond prf = true) ->  *)
     In c cs0 -> 
     forall sst1 : list (C * J) * (list R * list (L1 * L2) * list C),    
        In sst1 (schedule_job_on_core
                   R2L LLf RRf CCf BBf cs0 rs0 ls0 nps prf (j1, jx) c) ->
        LocAbsSoundness R2L rs0 ls0 ff2 ff4 nps ws sst1 j1 c. 


Lemma small_step_lemma0 {J B R L C} {X1: BDT J} {X2: BDT C}
          (P: (list (C * J) * (list R * list L * list C)) ->
               J -> C -> Prop)
         (R2L: R -> L)
         (LLf: list L -> list L -> list L -> J -> (list L + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (ls000: list L) 
         (nps: list (J * C))
         (****)
         (w: (J * (list R * list C * B)))
         (c: C)         
         (cs0: list C)
         (rs0: list R)
         (ls0: list L)
         (asgs: list (C * J)) :
  let sst0 := (asgs, (rs0, ls0, cs0))      
  in let sst1 := 
    schedule_job_aux_list R2L LLf RRf CCf BBf nps ls000 w c cs0 rs0 ls0 asgs
  in let j := fst w
  in P sst0 j c -> P sst1 j c.
Admitted.


Lemma AbsSoundPrefix_step_lemma {J B R L1 L2 C}
           {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) (c: C) : 
  let j1 := fst ji
  in let ws1 := ws ++ [ji]
  in nodupECond ws1 = true ->
     (forall sst, In sst prf -> nodupECond prf = true) ->
     (forall sst, In sst prf -> AbsSoundPrefix nps ws sst j1 c) -> 
     In c cs0 -> 
     (forall sst1 : list (C * J) * (list R * list (L1 * L2) * list C),    
        In sst1 (schedule_job_on_core
                   R2L LLf RRf CCf BBf cs0 rs0 ls0 nps prf ji c) ->
        LocAbsSoundness R2L rs0 ls0 ff2 ff4 nps ws1 sst1 j1 c).
(* use small_step_lemma_2 *)
Admitted.       

(*************************************************************************)

Definition PriorCond {J B R L1 L2 C}
           {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) : Prop :=
  let ls1 := fst prf
  in let j := fst ji
  in findE ws j <> None /\
     forall jp, InList ls1 jp = true ->
                let j2 := snd jp
                in let c2 := fst jp              
                   in abs_has_gteq_priority ws j2 j = true 
                      \/ (InList (map snd nps) c2 = true /\
                          abs_is_not_preemptible nps j2 = true).
                                 
Definition PriorCondL {J B R L1 L2 C}
           {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) : Prop :=
  forall ls, In ls prf -> PriorCond nps ws ls ji.


Definition LocAbsSoundness_new_step' {J B R L1 L2 C}
           {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) (c: C) : Prop :=

  let j1 := fst ji
  in let ws1 := ws ++ [ji]
  in nodupECond ws1 = true ->
     (forall sst, In sst prf -> nodupECond prf = true) ->
     In c cs0 -> 
     forall sst1 : list (C * J) * (list R * list (L1 * L2) * list C),    
        In sst1 (schedule_job_on_core
                   R2L LLf RRf CCf BBf cs0 rs0 ls0 nps prf ji c) ->
        (PriorCond nps ws1 sst1 ji) ->
        LocAbsSoundness R2L rs0 ls0 ff2 ff4 nps ws1 sst1 j1 c. 


(**********************************************************************)
(**********************************************************************)
(**********************************************************************)
(**********************************************************************)
(*** GARBAGE *****************************)

Lemma LocAbsSoundness_step_lemma' {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (K2: forall ls1 ls2 j1 j2, inr j2 = LLf ls1 ls2 j1 ->
                             intersect (map fst (ff2 ls2 j1 ++ ls1))
                                       (map fst (ff2 ls2 j2)) <> nil)
         (nps: list (J * C))
         (K4: intersect cs0 (map snd nps) = nil)
         (ws: list (J * (list R * list C * B)))
         (* the schedule so far *)
         (schedsf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
          
         (ji: (J * (list R * list C * B)))
         (K3:  nodupECond (ws ++ [ji]) = true)
         (c: C)
         (K5: forall sst, In sst schedsf ->    
                          AbsSoundPrefix nps ws sst (fst ji) c)
(*     (map fst
         (filter (fun x : L1 * L2 => T_eqb (ff4 (fst x)) j1) (ls0 ++ lsZ))) *)
         (K6: forall sst, In sst schedsf ->
                          forall j, is_before (map fst ws) j (fst ji) = false ->
                            ff2 (snd (fst (snd sst))) j = nil) : 
  LocAbsSoundness_new_step' R2L LLf RRf proper_deletion BBf cs0 rs0 ls0
                       ff2 ff4 nps ws schedsf ji c.
  
  unfold LocAbsSoundness_new_step'.

  intros K K0 K1.
  unfold LocAbsSoundness.
  intros sst1 H H0 H1 H2.

  assert (LocAbsCoreSoundness cs0 nps sst1 c) as P1.
  eapply LocAbsCoreSoundness_point_lemma; eauto.
  
  unfold schedule_job in H0.

  remember ji as ji1.
  destruct ji1 as [jX ppX].
  destruct ppX as [qqX bX].
  destruct qqX as [rsX csX].

  rename sst1 into sst.
  remember sst as sst1.
  destruct sst1 as [cj3 pp3].
  destruct pp3 as [pp3 cs3].
  destruct pp3 as [req3 lock3].

  unfold schedule_job_on_core in H.
  unfold schedule_job_aux_list in H.
  unfold schedule_job_aux_opt in H.
  
  remember (InList csX c) as acX.
  remember (findE nps jX) as jXnp. 

  assert (InList cs0 c = true) as J4.
  eapply InList_aux; eauto.
  
  (* first job or a following one? *)
  destruct schedsf. 
  
  (******** 1. ji is the first job *)
  simpl in H.

  rewrite app_nil_r in H.
  
  (* core is good or not for the job? *)
  destruct acX.

  (****** 1.1. core is good *)
  simpl in H.
  remember (LLf (map R2L rsX) ls0 jX) as rsatX.
  
  (* is the core an NP executing one? *)
  destruct jXnp.
  
  (****** 1.1.1. jX is NP, absurd from H1 *)
  simpl in H.
  unfold abs_is_running in H1; simpl in H1.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.1.1. reqs are satisfied *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  {- inversion H; subst.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   
  {- intuition. }

  (****** 1.1.1.2. reqs are not satisfied - jX blocked by j1 *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  {- inversion H; subst.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   
  {- intuition. }

  (****** 1.1.2. jX is not NP *)
  
  simpl in H.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.2.1. reqs are satisfied *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  Focus 2.
  intuition.
  
  unfold cond_opt_sched_output2 in H.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c cs0) as ccfX.

  (* is the job not spinning? *)
  destruct spinC.

  (***** 1.1.2.1.1.  the job is not spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.1.1.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.1.1.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion H; subst. 

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)

  unfold proper_deletion in HeqccfX.
   
  rewrite J4 in HeqccfX.
  inversion HeqccfX.

  (***** 1.1.2.1.2.  the job is spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.1.2.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.1.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. but this cannot be really the
  case, because c is not NP and jX is the first job to be scheduled. *)

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)

  unfold proper_deletion in HeqccfX.
  rewrite J4 in HeqccfX.
  inversion HeqccfX.

  (****** 1.1.2.2. reqs are not satisfied, the job is blocked by j1 *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  Focus 2.
  intuition.

  unfold cond_opt_sched_output3 in H.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c cs0) as ccfX.
  
  (* is the job not spinning? *)
  destruct spinC.

  (***** 1.1.2.2.1.  the job is not spinning *)

  inversion H; subst.
  
  (* is the core available? we don't need to ask; the job is blocked
   and it is not spinning, so the local condition does not matter, we
   just need the global one - that is, there is a blocking job, and
   this is j1; moreoever, jX is the first job, so j1 needs to have
   acquired the locks before the current activation. *)
  right.
  econstructor 1 with (x:=j1).
  right.

  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.
  
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

  (* the conclusion needs to follow from HeqrsatX *) 
  assert (intersect (map fst (ff2 ls0 jX ++ map R2L rsX)) (map fst (ff2 ls0 j1))           <> nil) as J3.
  eapply K2; eauto.
  
  destruct (intersect (map fst (ff2 ls0 jX ++ map R2L rsX))
                      (map fst (ff2 ls0 j1))).
  intuition.
  auto.

  eapply K3.
  
  (***** 1.1.2.2.2.  the job is spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.2.2.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.2.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion H; subst. 

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)

  unfold proper_deletion in HeqccfX.
   
  rewrite J4 in HeqccfX.
  inversion HeqccfX.
  
  (****** 1.2. core is not good for job *)
  simpl in H.
  destruct H.
  Focus 2.
  intuition.
  
  inversion H; subst.
  simpl in H2.

  unfold abs_can_run_on_core in H2.
  setoid_rewrite findE_nodup_concat_aux_lemma in H2.
  simpl in H2.
  rewrite H2 in HeqacX.
  intuition.
  
  eapply K3; eauto.
    
  (******** 2. ji is one of the following jobs *)

  simpl in H1, H2, H0. simpl.
(*
  remember p as pp1.
  destruct p as [cjZ ppZ].
  destruct ppZ as [ppZ csZ].
  destruct ppZ as [rsZ lsZ].
*)  
  eapply map_aux_lemma in H.

  destruct H as [st0 H].
  destruct H as [J1 J2].
  
  remember st0 as st1.
  destruct st0 as [cjZ ppZ].
  destruct ppZ as [ppZ csZ].
  destruct ppZ as [rsZ lsZ].
  rewrite Heqst1 in J2.
  simpl in J2.
  
  remember (LLf (map R2L rsX) (ls0 ++ lsZ) jX) as rsatX.

  (* core is good or not for the job? *)
  destruct acX.

  (****** 2.1. core is good *)
  simpl in J2.
  
  (* is the core an NP executing one? *)
  destruct jXnp.
  
  (****** 2.1.1. jX is NP, absurd from H2 *)
  simpl in J2.
  unfold abs_is_running in H2; simpl in H2.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 2.1.1.1. reqs are satisfied *)
  
  simpl in J2.
  inversion J2; subst.

  (* processing In *)
  {- unfold abs_is_running in H1.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   

  (****** 2.1.1.2. reqs are not satisfied - jX blocked by j1 *)
  
  simpl in J2.
  inversion J2; subst.

  (* processing In *)
  {- unfold abs_is_running in H1.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   
  
  (****** 2.1.2. jX is not NP *)
  
  simpl in J2.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 2.1.2.1. reqs are satisfied *)
  
  simpl in J2.
  
  unfold cond_opt_sched_output3 in J2.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c csZ) as ccfX.

  (* is the job not spinning? *)
  destruct spinC.

  (***** 2.1.2.1.1.  the job is not spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 2.1.2.1.1.1  the core is available *)
  simpl in J2.
  inversion J2; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 2.1.2.1.1.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion J2; subst. 

  (* K1, HeqjXnp and HeqccfX need to imply that c is in cjZ (using
     AbsCoreSoundness_lemma). therefore it is an already assigned
     core. hence the left conclusion follows. *)

  assert (InList csZ c = false) as W1.
  eapply proper_delation_aux_lemma; eauto.

  (* follows from K4 *)
  assert (InList (map snd nps) c = false) as W2.
  unfold intersect in K4; simpl in K4.

  eapply (InList_empty_intersect_lemma _ _ (map snd nps)).
  exact K4.
  
  exact K1.

  unfold LocAbsCoreSoundness in P1.
  specialize (P1 J4).

  simpl in P1.
  destruct P1.
  rewrite H in W1.
  intuition.

  destruct H.
  
  Focus 2.  
  rewrite H in W2.
  intuition.

  (* !!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!
    NEED TO STRENGTH THE INVARIANT TO ENSURE THAT ALREADY ASSIGNED CORES
     SATISFY THE CONDITION - INDUCTION?  *)

  unfold AbsSoundPrefix in K5.

  
  assert (exists j1, InList cjZ (c, j1) = true) as P1.
  eapply InList_lemma_aux1; eauto.
  
  destruct P1 as [j1 P1].

  assert (abs_is_running_on_core (cjZ, (rsZ, lsZ, csZ)) j1 c = true) as P0.
     eapply InList_abs_is_running_on_core_lemma in P1; eauto.
      
  assert (abs_has_gteq_priority ws j1 jX = true \/
          abs_is_not_preemptible nps j1 = true) as P2.
     specialize (K5 (cjZ, (rsZ, lsZ, csZ)) J1 j1 c P0); auto.
 
  destruct P2.
  left.
  econstructor 1 with (x:=j1).

  split; auto.

  left.
  admit. (* by H3; need to revise definition of abs_ ... *)

  left.
  econstructor 1 with (x:=j1).

  split; auto.

(*  right. auto. *)

  (* is the core available? *)
  destruct ccfX.

  (***** 2.1.2.1.2.1  the core is available *)
  simpl in J2.
  inversion J2; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 2.1.2.1.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion J2; subst. 

  (* K1, HeqjXnp and HeqccfX need to imply that c is in cjZ (using
     AbsCoreSoundness_lemma). therefore it is an already assigned
     core. hence the left conclusion follows. *)

  assert (InList csZ c = false) as W1.
  eapply proper_delation_aux_lemma; eauto.

  (* follows from K4 *)
  assert (InList (map snd nps) c = false) as W2. 
  admit.

  unfold LocAbsCoreSoundness in P1.
  specialize (P1 J4).

  simpl in P1.
  destruct P1.
  rewrite H in W1.
  intuition.

  destruct H.
  
  Focus 2.  
  rewrite H in W2.
  intuition.

  (* !!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!
    NEED TO STRENGTH THE INVARIANT TO ENSURE THAT ALREADY ASSIGNED CORES
     SATISFY THE CONDITION - INDUCTION?  *)

  unfold AbsSoundPrefix in K5.

  assert (exists j1, InList cjZ (c, j1) = true) as P1.
  eapply InList_lemma_aux1; eauto.

  destruct P1 as [j1 P1].

  assert (abs_is_running_on_core (cjZ, (rsZ, lsZ, csZ)) j1 c = true) as P0.
     eapply InList_abs_is_running_on_core_lemma in P1; eauto.
      
  assert (abs_has_gteq_priority ws j1 jX = true \/
       abs_is_not_preemptible nps j1 = true) as P2.
     specialize (K5 (cjZ, (rsZ, lsZ, csZ)) J1 j1 c P0); auto.

  destruct P2.

  left.
  econstructor 1 with (x:=j1).

  split.
  auto.
  left.
  admit. (* by H3 *)

  left.
  econstructor 1 with (x:=j1).

  split.
  auto.
  right.
  auto.


  (****** 2.1.2.2. reqs are not satisfied, the job is blocked by j1 *)
  
  simpl in J2.

  unfold cond_opt_sched_output3 in J2.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c csZ) as ccfX.
  
  (* is the job not spinning? *)
  destruct spinC.

  (***** 2.1.2.2.1.  the job is not spinning *)

  inversion J2; subst.
  
  (* is the core available? we don't need to ask; the job is blocked
   and it is not spinning, so the local condition does not matter, we
   just need the global one - that is, there is a blocking job, and
   this is j1 *)
  right.
  econstructor 1 with (x:=j1).

  (* is j1 higher priority or has it been persistently locking? *)
  (*  remember (findE (map (fun x => (snd x, fst x)) cjZ) j1) as W1. *)
  remember (is_before (map fst (ws ++ [(jX, (rsX, csX, bX))])) j1 jX) as W1.
  
  destruct W1.

  (* 2.1.2.2.1.1.  j1 is higher priority than jX *)
  left.
  unfold abs_is_blocked_by_hpj.
  simpl.
  unfold new_block_list.
  rewrite <- HeqW1.
  simpl.
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

  unfold LocAbsCoreSoundness in P1.
  specialize (P1 J4).
  simpl in P1.
  
  (* the conclusion needs to follow from HeqrsatX *)
  specialize (K2 (map R2L rsX) (ls0 ++ lsZ) jX j1 HeqrsatX).
  
  admit.

  auto.

  (* 2.1.2.2.1.2.   j1 is not higher priority than jX *)
  right.
  
  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.
  
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

  (* the conclusion needs to follow from HeqrsatX *) 
  specialize (K2 (map R2L rsX) (ls0 ++ lsZ) jX j1 HeqrsatX).

  admit.

  admit.

  (***** 2.1.2.2.2.  the job is spinning *)

  (* is the core available? in principle, also here we don't need to
   ask; the job is blocked and it is spinning, so the local condition
   does not matter, we just need the global one - that is, there is a
   blocking job, and this is j1 *)
  right.
  econstructor 1 with (x:=j1).

  (* is j1 higher priority or has it persistently locking? *)
  (*  remember (findE (map (fun x => (snd x, fst x)) cjZ) j1) as W1. *)
  remember (is_before (map fst (ws ++ [(jX, (rsX, csX, bX))])) j1 jX) as W1.
  
  destruct W1.

  (* 2.1.2.2.2.1.  j1 is higher priority than jX *)
  left.
  unfold abs_is_blocked_by_hpj.
  simpl.
  unfold new_block_list.
  rewrite <- HeqW1.
  simpl.
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.
  
  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (* 2.1.2.2.2.2.   j1 is not higher priority than jX *)
  right.
  
  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.
  
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (****** 2.2. core is not good for job *)
  simpl in J2.
  inversion J2; subst.

  unfold abs_can_run_on_core in H2.
  setoid_rewrite findE_nodup_concat_aux_lemma in H2.
  simpl in H2.
  rewrite H2 in HeqacX.
  intuition.

  admit.
Admitted. 






Definition LocAbsSoundness_step_old1 {J B R L1 L2 C}
           {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) (c: C) : Prop :=

  let j1 := fst ji
  in let ws1 := ws ++ [ji]
  in nodupECond ws1 = true ->
     (forall sst, In sst prf -> nodupECond prf = true) ->
     In c cs0 -> 
     forall sst0 sst1 : list (C * J) * (list R * list (L1 * L2) * list C),
        In sst0 prf ->    
        In sst1 (schedule_job_on_core
                   R2L LLf RRf CCf BBf cs0 rs0 ls0 nps prf ji c) ->
        (forall j : J,
          InList (map fst ws) j = true ->
          LocAbsSoundness R2L rs0 ls0 ff2 ff4 nps ws1 sst1 j c
          /\ AbsCoreSoundness cs0 nps sst0) ->
        LocAbsSoundness R2L rs0 ls0 ff2 ff4 nps ws1 sst1 j1 c. 


Definition LocAbsSoundness_step_old2 {J B R L1 L2 C}
           {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) (c: C) : Prop :=

  let j1 := fst ji
  in let ws1 := ws ++ [ji]
  in nodupECond ws1 = true ->
     (forall sst, In sst prf -> nodupECond prf = true) ->
     In c cs0 -> 
     forall sst1 : list (C * J) * (list R * list (L1 * L2) * list C),    
        In sst1 (schedule_job_on_core
                   R2L LLf RRf CCf BBf cs0 rs0 ls0 nps prf ji c) ->
        (forall j : J,
          InList (map fst ws) j = true ->
          LocAbsSoundness R2L rs0 ls0 ff2 ff4 nps ws1 sst1 j c
          /\ AbsCoreSoundness cs0 nps sst1) ->
        LocAbsSoundness R2L rs0 ls0 ff2 ff4 nps ws1 sst1 j1 c. 



Definition LocAbsSoundness_new_step_EXT {J B R L1 L2 C}
           {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) (c: C) : Prop :=

  let j1 := fst ji
  in let ws1 := ws ++ [ji]
  in nodupECond ws1 = true ->
     (forall sst, In sst prf -> nodupECond prf = true) ->
     In c cs0 -> 
     (forall sst1 : list (C * J) * (list R * list (L1 * L2) * list C),    
        In sst1 (schedule_job_on_core
                   R2L LLf RRf CCf BBf cs0 rs0 ls0 nps prf ji c) ->
        (PriorCond nps ws1 sst1 ji) ->
        LocAbsSoundness R2L rs0 ls0 ff2 ff4 nps ws1 sst1 j1 c)
    /\ (forall sst, In sst prf ->    
        AbsSoundPrefix nps ws sst j1 c). 


(*********************************************************************)


Lemma LocAbsSoundness_step_lemma0 {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (* the schedule so far *)
         (schedsf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
          
         (ji: (J * (list R * list C * B))) (c: C) :
  
  LocAbsSoundness_step R2L LLf RRf CCf BBf cs0 rs0 ls0
                       ff2 ff4 nps ws schedsf ji c.
  
  unfold LocAbsSoundness_step.

  intros K K0 K1.
  unfold LocAbsSoundness.
  intros sst1 H H0 H1 H2.
    
  unfold schedule_job in H0.

  remember ji as ji1.
  destruct ji1 as [jX ppX].
  destruct ppX as [qqX bX].
  destruct qqX as [rsX csX].

  rename sst1 into sst.
  remember sst as sst1.
  destruct sst1 as [cj3 pp3].
  destruct pp3 as [pp3 cs3].
  destruct pp3 as [req3 lock3].

  unfold schedule_job_on_core in H.
  unfold schedule_job_aux_list in H.
  unfold schedule_job_aux_opt in H.
  
  remember (InList csX c) as acX.
  remember (findE nps jX) as jXnp. 

  (* first job or a following one? *)
  destruct schedsf. 
  
  (******** 1. ji is the first job *)
  simpl in H.

  rewrite app_nil_r in H.
  
  (* core is good or not for the job? *)
  destruct acX.

  (****** 1.1. core is good *)
  simpl in H.
  remember (LLf (map R2L rsX) ls0 jX) as rsatX.
  
  (* is the core an NP executing one? *)
  destruct jXnp.
  
  (****** 1.1.1. jX is NP, absurd from H1 *)
  simpl in H.
  unfold abs_is_running in H1; simpl in H1.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.1.1. reqs are satisfied *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  {- inversion H; subst.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   
  {- intuition. }

  (****** 1.1.1.2. reqs are not satisfied - jX blocked by j1 *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  {- inversion H; subst.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   
  {- intuition. }

  (****** 1.1.2. jX is not NP *)
  
  simpl in H.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.2.1. reqs are satisfied *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  Focus 2.
  intuition.
  
  unfold cond_opt_sched_output2 in H.
  
  remember (BBf bX) as spinC.
  remember (CCf c cs0) as ccfX.

  (* is the job not spinning? *)
  destruct spinC.

  (***** 1.1.2.1.1.  the job is not spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.1.1.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.1.1.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion H; subst. 

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)
   
  admit.

  (***** 1.1.2.1.2.  the job is spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.1.2.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.1.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. but this cannot be really the
  case, because c is not NP and jX is the first job to be scheduled. *)

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)

  admit.

  (****** 1.1.2.2. reqs are not satisfied, the job is blocked by j1 *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  Focus 2.
  intuition.

  unfold cond_opt_sched_output3 in H.
  
  remember (BBf bX) as spinC.
  remember (CCf c cs0) as ccfX.
  
  (* is the job not spinning? *)
  destruct spinC.

  (***** 1.1.2.2.1.  the job is not spinning *)

  inversion H; subst.
  
  (* is the core available? we don't need to ask; the job is blocked
   and it is not spinning, so the local condition does not matter, we
   just need the global one - that is, there is a blocking job, and
   this is j1; moreoever, jX is the first job, so j1 needs to have
   acquired the locks before the current activation. *)
  right.
  econstructor 1 with (x:=j1).
  right.

  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.
  
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (***** 1.1.2.2.2.  the job is spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.2.2.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.2.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion H; subst. 

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)

  admit.
  
  (****** 1.2. core is not good for job *)
  simpl in H.
  destruct H.
  Focus 2.
  intuition.
  
  inversion H; subst.
  simpl in H2.

  unfold abs_can_run_on_core in H2.
  setoid_rewrite findE_nodup_concat_aux_lemma in H2.
  simpl in H2.
  rewrite H2 in HeqacX.
  intuition.
  
  admit.
    
  (******** 2. ji is one of the following jobs *)

  simpl in H1, H2, H0. simpl.
(*
  remember p as pp1.
  destruct p as [cjZ ppZ].
  destruct ppZ as [ppZ csZ].
  destruct ppZ as [rsZ lsZ].
*)  
  eapply map_aux_lemma in H.

  destruct H as [st0 H].
  destruct H as [J1 J2].
  
  remember st0 as st1.
  destruct st0 as [cjZ ppZ].
  destruct ppZ as [ppZ csZ].
  destruct ppZ as [rsZ lsZ].
  rewrite Heqst1 in J2.
  simpl in J2.
  
  remember (LLf (map R2L rsX) (ls0 ++ lsZ) jX) as rsatX.

  (* core is good or not for the job? *)
  destruct acX.

  (****** 2.1. core is good *)
  simpl in J2.
  
  (* is the core an NP executing one? *)
  destruct jXnp.
  
  (****** 2.1.1. jX is NP, absurd from H2 *)
  simpl in J2.
  unfold abs_is_running in H2; simpl in H2.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 2.1.1.1. reqs are satisfied *)
  
  simpl in J2.
  inversion J2; subst.

  (* processing In *)
  {- unfold abs_is_running in H1.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   

  (****** 2.1.1.2. reqs are not satisfied - jX blocked by j1 *)
  
  simpl in J2.
  inversion J2; subst.

  (* processing In *)
  {- unfold abs_is_running in H1.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   
  
  (****** 2.1.2. jX is not NP *)
  
  simpl in J2.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 2.1.2.1. reqs are satisfied *)
  
  simpl in J2.
  
  unfold cond_opt_sched_output3 in J2.
  
  remember (BBf bX) as spinC.
  remember (CCf c csZ) as ccfX.

  (* is the job not spinning? *)
  destruct spinC.

  (***** 2.1.2.1.1.  the job is not spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 2.1.2.1.1.1.  the core is available *)
  simpl in J2.
  inversion J2; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 2.1.2.1.1.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion J2; subst. 

  (* K1, HeqjXnp and HeqccfX need to imply that c is in cjZ (using
     AbsCoreSoundness_lemma). therefore it is an already assigned
     core. hence the left conclusion follows. *)

  admit.

  (***** 2.1.2.1.2.  the job is spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 2.1.2.1.2.1.  the core is available *)
  simpl in J2.
  inversion J2; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 2.1.2.1.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion J2; subst. 

  (* K1, HeqcjXnp and HeqccfX need to imply that c is in cjZ (using
     AbsCoreSoundness_lemma). notice that cjZ are the already assigned
     cores. *)

  unfold abs_is_running in H1; simpl in H1.
  unfold abs_is_running_on_core. simpl.
  
  (* it follows that the left conclusion holds. *)
  admit.

  (****** 2.1.2.2. reqs are not satisfied, the job is blocked by j1 *)
  
  simpl in J2.

  unfold cond_opt_sched_output3 in J2.
  
  remember (BBf bX) as spinC.
  remember (CCf c csZ) as ccfX.
  
  (* is the job not spinning? *)
  destruct spinC.

  (***** 2.1.2.2.1.  the job is not spinning *)

  inversion J2; subst.
  
  (* is the core available? we don't need to ask; the job is blocked
   and it is not spinning, so the local condition does not matter, we
   just need the global one - that is, there is a blocking job, and
   this is j1 *)
  right.
  econstructor 1 with (x:=j1).

  (* is j1 higher priority or has it persistently locking? *)
  (*  remember (findE (map (fun x => (snd x, fst x)) cjZ) j1) as W1. *)
  remember (is_before (map fst (ws ++ [(jX, (rsX, csX, bX))])) j1 jX) as W1.
  
  destruct W1.

  (* 2.1.2.2.1.1.  j1 is higher priority than jX *)
  left.
  unfold abs_is_blocked_by_hpj.
  simpl.
  unfold new_block_list.
  rewrite <- HeqW1.
  simpl.
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.
  
  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (* 2.1.2.2.1.2.   j1 is not higher priority than jX *)
  right.
  
  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.
  
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (***** 2.1.2.2.2.  the job is spinning *)

  (* is the core available? in principle, also here we don't need to
   ask; the job is blocked and it is spinning, so the local condition
   does not matter, we just need the global one - that is, there is a
   blocking job, and this is j1 *)
  right.
  econstructor 1 with (x:=j1).

  (* is j1 higher priority or has it persistently locking? *)
  (*  remember (findE (map (fun x => (snd x, fst x)) cjZ) j1) as W1. *)
  remember (is_before (map fst (ws ++ [(jX, (rsX, csX, bX))])) j1 jX) as W1.
  
  destruct W1.

  (* 2.1.2.2.2.1.  j1 is higher priority than jX *)
  left.
  unfold abs_is_blocked_by_hpj.
  simpl.
  unfold new_block_list.
  rewrite <- HeqW1.
  simpl.
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.
  
  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (* 2.1.2.2.2.2.   j1 is not higher priority than jX *)
  right.
  
  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.
  
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (****** 2.2. core is not good for job *)
  simpl in J2.
  inversion J2; subst.

  unfold abs_can_run_on_core in H2.
  setoid_rewrite findE_nodup_concat_aux_lemma in H2.
  simpl in H2.
  rewrite H2 in HeqacX.
  intuition.

  admit.
Admitted. 



Lemma LocAbsSoundness_step_lemma_Original {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
(* (CCf: C -> list C -> option (list C)) *)
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
  (K2: forall ls1 ls2 j1 j2, inr j2 = LLf ls1 ls2 j1 ->
                             intersect (map fst (ff2 ls2 j1 ++ ls1))
                                       (map fst (ff2 ls2 j2)) <> nil)
         (nps: list (J * C))
  (K4: intersect cs0 (map snd nps) = nil)
         (ws: list (J * (list R * list C * B)))
(* the schedule so far *)
         (schedsf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
          
         (ji: (J * (list R * list C * B)))
  (K3:  nodupECond (ws ++ [ji]) = true)
         (c: C)
  (K5: forall sst, In sst schedsf ->    
        AbsSoundPrefix nps ws sst (fst ji) c) :
  
  LocAbsSoundness_new_step R2L LLf RRf proper_deletion BBf cs0 rs0 ls0
                       ff2 ff4 nps ws schedsf ji c.
  
  unfold LocAbsSoundness_new_step.

  intros K K0 K1.
  unfold LocAbsSoundness.
  intros sst1 H H0 H1 H2.

  assert (LocAbsCoreSoundness cs0 nps sst1 c) as P1.
  eapply LocAbsCoreSoundness_point_lemma; eauto.
  
  unfold schedule_job in H0.

  remember ji as ji1.
  destruct ji1 as [jX ppX].
  destruct ppX as [qqX bX].
  destruct qqX as [rsX csX].

  rename sst1 into sst.
  remember sst as sst1.
  destruct sst1 as [cj3 pp3].
  destruct pp3 as [pp3 cs3].
  destruct pp3 as [req3 lock3].

  unfold schedule_job_on_core in H.
  unfold schedule_job_aux_list in H.
  unfold schedule_job_aux_opt in H.
  
  remember (InList csX c) as acX.
  remember (findE nps jX) as jXnp. 

  assert (InList cs0 c = true) as J4.
  eapply InList_aux; eauto.
  
  (* first job or a following one? *)
  destruct schedsf. 
  
  (******** 1. ji is the first job *)
  simpl in H.

  rewrite app_nil_r in H.
  
  (* core is good or not for the job? *)
  destruct acX.

  (****** 1.1. core is good *)
  simpl in H.
  remember (LLf (map R2L rsX) ls0 jX) as rsatX.
  
  (* is the core an NP executing one? *)
  destruct jXnp.
  
  (****** 1.1.1. jX is NP, absurd from H1 *)
  simpl in H.
  unfold abs_is_running in H1; simpl in H1.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.1.1. reqs are satisfied *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  {- inversion H; subst.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   
  {- intuition. }

  (****** 1.1.1.2. reqs are not satisfied - jX blocked by j1 *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  {- inversion H; subst.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   
  {- intuition. }

  (****** 1.1.2. jX is not NP *)
  
  simpl in H.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.2.1. reqs are satisfied *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  Focus 2.
  intuition.
  
  unfold cond_opt_sched_output2 in H.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c cs0) as ccfX.

  (* is the job not spinning? *)
  destruct spinC.

  (***** 1.1.2.1.1.  the job is not spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.1.1.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.1.1.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion H; subst. 

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)

  unfold proper_deletion in HeqccfX.
   
  rewrite J4 in HeqccfX.
  inversion HeqccfX.

  (***** 1.1.2.1.2.  the job is spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.1.2.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.1.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. but this cannot be really the
  case, because c is not NP and jX is the first job to be scheduled. *)

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)

  unfold proper_deletion in HeqccfX.
  rewrite J4 in HeqccfX.
  inversion HeqccfX.

  (****** 1.1.2.2. reqs are not satisfied, the job is blocked by j1 *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  Focus 2.
  intuition.

  unfold cond_opt_sched_output3 in H.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c cs0) as ccfX.
  
  (* is the job not spinning? *)
  destruct spinC.

  (***** 1.1.2.2.1.  the job is not spinning *)

  inversion H; subst.
  
  (* is the core available? we don't need to ask; the job is blocked
   and it is not spinning, so the local condition does not matter, we
   just need the global one - that is, there is a blocking job, and
   this is j1; moreoever, jX is the first job, so j1 needs to have
   acquired the locks before the current activation. *)
  right.
  econstructor 1 with (x:=j1).
  right.

  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.
  
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

  (* the conclusion needs to follow from HeqrsatX *) 
  assert (intersect (map fst (ff2 ls0 jX ++ map R2L rsX)) (map fst (ff2 ls0 j1))           <> nil) as J3.
  eapply K2; eauto.
  
  destruct (intersect (map fst (ff2 ls0 jX ++ map R2L rsX))
                      (map fst (ff2 ls0 j1))).
  intuition.
  auto.

  eapply K3.
  
  (***** 1.1.2.2.2.  the job is spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.2.2.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.2.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion H; subst. 

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)

  unfold proper_deletion in HeqccfX.
   
  rewrite J4 in HeqccfX.
  inversion HeqccfX.
  
  (****** 1.2. core is not good for job *)
  simpl in H.
  destruct H.
  Focus 2.
  intuition.
  
  inversion H; subst.
  simpl in H2.

  unfold abs_can_run_on_core in H2.
  setoid_rewrite findE_nodup_concat_aux_lemma in H2.
  simpl in H2.
  rewrite H2 in HeqacX.
  intuition.
  
  eapply K3; eauto.
    
  (******** 2. ji is one of the following jobs *)

  simpl in H1, H2, H0. simpl.
(*
  remember p as pp1.
  destruct p as [cjZ ppZ].
  destruct ppZ as [ppZ csZ].
  destruct ppZ as [rsZ lsZ].
*)  
  eapply map_aux_lemma in H.

  destruct H as [st0 H].
  destruct H as [J1 J2].
  
  remember st0 as st1.
  destruct st0 as [cjZ ppZ].
  destruct ppZ as [ppZ csZ].
  destruct ppZ as [rsZ lsZ].
  rewrite Heqst1 in J2.
  simpl in J2.
  
  remember (LLf (map R2L rsX) (ls0 ++ lsZ) jX) as rsatX.

  (* core is good or not for the job? *)
  destruct acX.

  (****** 2.1. core is good *)
  simpl in J2.
  
  (* is the core an NP executing one? *)
  destruct jXnp.
  
  (****** 2.1.1. jX is NP, absurd from H2 *)
  simpl in J2.
  unfold abs_is_running in H2; simpl in H2.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 2.1.1.1. reqs are satisfied *)
  
  simpl in J2.
  inversion J2; subst.

  (* processing In *)
  {- unfold abs_is_running in H1.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   

  (****** 2.1.1.2. reqs are not satisfied - jX blocked by j1 *)
  
  simpl in J2.
  inversion J2; subst.

  (* processing In *)
  {- unfold abs_is_running in H1.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   
  
  (****** 2.1.2. jX is not NP *)
  
  simpl in J2.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 2.1.2.1. reqs are satisfied *)
  
  simpl in J2.
  
  unfold cond_opt_sched_output3 in J2.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c csZ) as ccfX.

  (* is the job not spinning? *)
  destruct spinC.

  (***** 2.1.2.1.1.  the job is not spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 2.1.2.1.1.1.  the core is available *)
  simpl in J2.
  inversion J2; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 2.1.2.1.1.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion J2; subst. 

  (* K1, HeqjXnp and HeqccfX need to imply that c is in cjZ (using
     AbsCoreSoundness_lemma). therefore it is an already assigned
     core. hence the left conclusion follows. *)

  assert (InList csZ c = false) as W1.
  eapply proper_delation_aux_lemma; eauto.

  (* follows from K4 *)
  assert (InList (map snd nps) c = false) as W2. 
  admit.

  unfold LocAbsCoreSoundness in P1.
  specialize (P1 J4).

  simpl in P1.
  destruct P1.
  rewrite H in W1.
  intuition.

  destruct H.
  
  Focus 2.  
  rewrite H in W2.
  intuition.

  (* !!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!
    NEED TO STRENGTH THE INVARIANT TO ENSURE THAT ALREADY ASSIGNED CORES
     SATISFY THE CONDITION - INDUCTION?  *)

  unfold AbsSoundPrefix in K5.

  assert (exists j1, InList cjZ (c, j1) = true) as P1.
  admit.  (* from H *)
  destruct P1 as [j1 P1].

  assert (abs_has_gteq_priority ws j1 jX = true \/
       abs_is_not_preemptible nps j1 = true) as P2.
  admit. (* from K5 *)

  destruct P2.
  left.
  econstructor 1 with (x:=j1).

  split.
  admit. (* from P1 *)
  left.
  admit. (* by H3 *)

  left.
  econstructor 1 with (x:=j1).

  split.
  admit. (* from P1 *)
  right.
  auto.

  admit.

  
  (****** 2.1.2.2. reqs are not satisfied, the job is blocked by j1 *)
  
  simpl in J2.

  unfold cond_opt_sched_output3 in J2.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c csZ) as ccfX.
  
  (* is the job not spinning? *)
  destruct spinC.

  (***** 2.1.2.2.1.  the job is not spinning *)

  inversion J2; subst.
  
  (* is the core available? we don't need to ask; the job is blocked
   and it is not spinning, so the local condition does not matter, we
   just need the global one - that is, there is a blocking job, and
   this is j1 *)
  right.
  econstructor 1 with (x:=j1).

  (* is j1 higher priority or has it been persistently locking? *)
  (*  remember (findE (map (fun x => (snd x, fst x)) cjZ) j1) as W1. *)
  remember (is_before (map fst (ws ++ [(jX, (rsX, csX, bX))])) j1 jX) as W1.
  
  destruct W1.

  (* 2.1.2.2.1.1.  j1 is higher priority than jX *)
  left.
  unfold abs_is_blocked_by_hpj.
  simpl.
  unfold new_block_list.
  rewrite <- HeqW1.
  simpl.
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.
  
  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (* 2.1.2.2.1.2.   j1 is not higher priority than jX *)
  right.
  
  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.
  
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (***** 2.1.2.2.2.  the job is spinning *)

  (* is the core available? in principle, also here we don't need to
   ask; the job is blocked and it is spinning, so the local condition
   does not matter, we just need the global one - that is, there is a
   blocking job, and this is j1 *)
  right.
  econstructor 1 with (x:=j1).

  (* is j1 higher priority or has it persistently locking? *)
  (*  remember (findE (map (fun x => (snd x, fst x)) cjZ) j1) as W1. *)
  remember (is_before (map fst (ws ++ [(jX, (rsX, csX, bX))])) j1 jX) as W1.
  
  destruct W1.

  (* 2.1.2.2.2.1.  j1 is higher priority than jX *)
  left.
  unfold abs_is_blocked_by_hpj.
  simpl.
  unfold new_block_list.
  rewrite <- HeqW1.
  simpl.
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.
  
  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (* 2.1.2.2.2.2.   j1 is not higher priority than jX *)
  right.
  
  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.
  
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (****** 2.2. core is not good for job *)
  simpl in J2.
  inversion J2; subst.

  unfold abs_can_run_on_core in H2.
  setoid_rewrite findE_nodup_concat_aux_lemma in H2.
  simpl in H2.
  rewrite H2 in HeqacX.
  intuition.

  admit.
Admitted. 




Lemma LocAbsSoundness_step_lemma_EXT {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
(*         (CCf: C -> list C -> option (list C)) *)
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
  (K2: forall ls1 ls2 j1 j2, inr j2 = LLf ls1 ls2 j1 ->
                             intersect (map fst (ff2 ls2 j1 ++ ls1))
                                       (map fst (ff2 ls2 j2)) <> nil)
         (nps: list (J * C))
  (K4: intersect cs0 (map snd nps) = nil)
         (ws: list (J * (list R * list C * B)))
         (* the schedule so far *)
         (schedsf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
          
         (ji: (J * (list R * list C * B)))
  (K3:  nodupECond (ws ++ [ji]) = true)
         (c: C) :
  
  LocAbsSoundness_new_step_EXT R2L LLf RRf proper_deletion BBf cs0 rs0 ls0
                       ff2 ff4 nps ws schedsf ji c.
  
  unfold LocAbsSoundness_new_step_EXT.

  intros K K0 K1.
  unfold LocAbsSoundness.
  unfold AbsSoundPrefix.
  intros sst1 H H0.

  assert (LocAbsCoreSoundness cs0 nps sst1 c) as P1.
  eapply LocAbsCoreSoundness_point_lemma; eauto.
  
  unfold schedule_job in H0.

  remember ji as ji1.
  destruct ji1 as [jX ppX].
  destruct ppX as [qqX bX].
  destruct qqX as [rsX csX].

  rename sst1 into sst.
  remember sst as sst1.
  destruct sst1 as [cj3 pp3].
  destruct pp3 as [pp3 cs3].
  destruct pp3 as [req3 lock3].

  unfold schedule_job_on_core in H.
  unfold schedule_job_aux_list in H.
  unfold schedule_job_aux_opt in H.
  
  remember (InList csX c) as acX.
  remember (findE nps jX) as jXnp. 

  assert (InList cs0 c = true) as J4.
  eapply InList_aux; eauto.
 
  (* first job or a following one? *)
  induction schedsf. 

  split.
  
  intros H1 H2.
  
  (******** 1. ji is the first job *)
  simpl in H.

  rewrite app_nil_r in H.
  
  (* core is good or not for the job? *)
  destruct acX.

  (****** 1.1. core is good *)
  simpl in H.
  remember (LLf (map R2L rsX) ls0 jX) as rsatX.
  
  (* is the core an NP executing one? *)
  destruct jXnp.
  
  (****** 1.1.1. jX is NP, absurd from H1 *)
  simpl in H.
  unfold abs_is_running in H1; simpl in H1.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.1.1. reqs are satisfied *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  {- inversion H; subst.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   
  {- intuition. }

  (****** 1.1.1.2. reqs are not satisfied - jX blocked by j1 *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  {- inversion H; subst.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   
  {- intuition. }

  (****** 1.1.2. jX is not NP *)
  
  simpl in H.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 1.1.2.1. reqs are satisfied *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  Focus 2.
  intuition.
  
  unfold cond_opt_sched_output2 in H.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c cs0) as ccfX.

  (* is the job not spinning? *)
  destruct spinC.

  (***** 1.1.2.1.1.  the job is not spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.1.1.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.1.1.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion H; subst. 

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)

  unfold proper_deletion in HeqccfX.
   
  rewrite J4 in HeqccfX.
  inversion HeqccfX.

  (***** 1.1.2.1.2.  the job is spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.1.2.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.1.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. but this cannot be really the
  case, because c is not NP and jX is the first job to be scheduled. *)

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)

  unfold proper_deletion in HeqccfX.
  rewrite J4 in HeqccfX.
  inversion HeqccfX.

  (****** 1.1.2.2. reqs are not satisfied, the job is blocked by j1 *)
  
  simpl in H.

  (* processing In *)
  destruct H.
  Focus 2.
  intuition.

  unfold cond_opt_sched_output3 in H.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c cs0) as ccfX.
  
  (* is the job not spinning? *)
  destruct spinC.

  (***** 1.1.2.2.1.  the job is not spinning *)

  inversion H; subst.
  
  (* is the core available? we don't need to ask; the job is blocked
   and it is not spinning, so the local condition does not matter, we
   just need the global one - that is, there is a blocking job, and
   this is j1; moreoever, jX is the first job, so j1 needs to have
   acquired the locks before the current activation. *)
  right.
  econstructor 1 with (x:=j1).
  right.

  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.
  
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

  (* the conclusion needs to follow from HeqrsatX *) 
  assert (intersect (map fst (ff2 ls0 jX ++ map R2L rsX)) (map fst (ff2 ls0 j1))           <> nil) as J3.
  eapply K2; eauto.
  
  destruct (intersect (map fst (ff2 ls0 jX ++ map R2L rsX))
                      (map fst (ff2 ls0 j1))).
  intuition.
  auto.

  eapply K3.
  
  (***** 1.1.2.2.2.  the job is spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.2.2.1.  the core is available *)
  simpl in H.
  inversion H; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.2.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion H; subst. 

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)

  unfold proper_deletion in HeqccfX.
   
  rewrite J4 in HeqccfX.
  inversion HeqccfX.
  
  (****** 1.2. core is not good for job *)
  simpl in H.
  destruct H.
  Focus 2.
  intuition.
  
  inversion H; subst.
  simpl in H2.

  unfold abs_can_run_on_core in H2.
  setoid_rewrite findE_nodup_concat_aux_lemma in H2.
  simpl in H2.
  rewrite H2 in HeqacX.
  intuition.
  
  eapply K3; eauto.

  (********************)

  intros.
  unfold abs_is_running_on_core in H1.
  simpl in H1.
  

  
  (******** 2. ji is one of the following jobs *)

  simpl in H1, H2, H0. simpl.
(*
  remember p as pp1.
  destruct p as [cjZ ppZ].
  destruct ppZ as [ppZ csZ].
  destruct ppZ as [rsZ lsZ].
*)  
  eapply map_aux_lemma in H.

  destruct H as [st0 H].
  destruct H as [J1 J2].
  
  remember st0 as st1.
  destruct st0 as [cjZ ppZ].
  destruct ppZ as [ppZ csZ].
  destruct ppZ as [rsZ lsZ].
  rewrite Heqst1 in J2.
  simpl in J2.
  
  remember (LLf (map R2L rsX) (ls0 ++ lsZ) jX) as rsatX.

  (* core is good or not for the job? *)
  destruct acX.

  (****** 2.1. core is good *)
  simpl in J2.
  
  (* is the core an NP executing one? *)
  destruct jXnp.
  
  (****** 2.1.1. jX is NP, absurd from H2 *)
  simpl in J2.
  unfold abs_is_running in H2; simpl in H2.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 2.1.1.1. reqs are satisfied *)
  
  simpl in J2.
  inversion J2; subst.

  (* processing In *)
  {- unfold abs_is_running in H1.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   

  (****** 2.1.1.2. reqs are not satisfied - jX blocked by j1 *)
  
  simpl in J2.
  inversion J2; subst.

  (* processing In *)
  {- unfold abs_is_running in H1.
     simpl in H1.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   
  
  (****** 2.1.2. jX is not NP *)
  
  simpl in J2.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].

  (****** 2.1.2.1. reqs are satisfied *)
  
  simpl in J2.
  
  unfold cond_opt_sched_output3 in J2.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c csZ) as ccfX.

  (* is the job not spinning? *)
  destruct spinC.

  (***** 2.1.2.1.1.  the job is not spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 2.1.2.1.1.1.  the core is available *)
  simpl in J2.
  inversion J2; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 2.1.2.1.1.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion J2; subst. 

  (* K1, HeqjXnp and HeqccfX need to imply that c is in cjZ (using
     AbsCoreSoundness_lemma). therefore it is an already assigned
     core. hence the left conclusion follows. *)

  assert (InList csZ c = false) as W1.
  eapply proper_delation_aux_lemma; eauto.

  (* follows from K4 *)
  assert (InList (map snd nps) c = false) as W2. 
  admit.

  unfold LocAbsCoreSoundness in P1.
  specialize (P1 J4).

  simpl in P1.
  destruct P1.
  rewrite H in W1.
  intuition.

  destruct H.
  
  Focus 2.  
  rewrite H in W2.
  intuition.

  (* !!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!
    NEED TO STRENGTH THE INVARIANT TO ENSURE THAT ALREADY ASSIGNED CORES
     SATISFY THE CONDITION - INDUCTION?  *)

  admit.
  admit.
  
  (*  unfold abs_is_running_on_core.  *)


  (****** 2.1.2.2. reqs are not satisfied, the job is blocked by j1 *)
  
  simpl in J2.

  unfold cond_opt_sched_output3 in J2.
  
  remember (BBf bX) as spinC.
  remember (proper_deletion c csZ) as ccfX.
  
  (* is the job not spinning? *)
  destruct spinC.

  (***** 2.1.2.2.1.  the job is not spinning *)

  inversion J2; subst.
  
  (* is the core available? we don't need to ask; the job is blocked
   and it is not spinning, so the local condition does not matter, we
   just need the global one - that is, there is a blocking job, and
   this is j1 *)
  right.
  econstructor 1 with (x:=j1).

  (* is j1 higher priority or has it been persistently locking? *)
  (*  remember (findE (map (fun x => (snd x, fst x)) cjZ) j1) as W1. *)
  remember (is_before (map fst (ws ++ [(jX, (rsX, csX, bX))])) j1 jX) as W1.
  
  destruct W1.

  (* 2.1.2.2.1.1.  j1 is higher priority than jX *)
  left.
  unfold abs_is_blocked_by_hpj.
  simpl.
  unfold new_block_list.
  rewrite <- HeqW1.
  simpl.
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.
  
  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (* 2.1.2.2.1.2.   j1 is not higher priority than jX *)
  right.
  
  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.
  
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (***** 2.1.2.2.2.  the job is spinning *)

  (* is the core available? in principle, also here we don't need to
   ask; the job is blocked and it is spinning, so the local condition
   does not matter, we just need the global one - that is, there is a
   blocking job, and this is j1 *)
  right.
  econstructor 1 with (x:=j1).

  (* is j1 higher priority or has it persistently locking? *)
  (*  remember (findE (map (fun x => (snd x, fst x)) cjZ) j1) as W1. *)
  remember (is_before (map fst (ws ++ [(jX, (rsX, csX, bX))])) j1 jX) as W1.
  
  destruct W1.

  (* 2.1.2.2.2.1.  j1 is higher priority than jX *)
  left.
  unfold abs_is_blocked_by_hpj.
  simpl.
  unfold new_block_list.
  rewrite <- HeqW1.
  simpl.
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.
  
  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (* 2.1.2.2.2.2.   j1 is not higher priority than jX *)
  right.
  
  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.
  
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (****** 2.2. core is not good for job *)
  simpl in J2.
  inversion J2; subst.

  unfold abs_can_run_on_core in H2.
  setoid_rewrite findE_nodup_concat_aux_lemma in H2.
  simpl in H2.
  rewrite H2 in HeqacX.
  intuition.

  admit.
Admitted. 



(***************************************************************************)






  
  (***** 2.1.2.1.2.  the job is spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 2.1.2.1.2.1.  the core is available *)
  simpl in J2.
  inversion J2; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 2.1.2.1.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion J2; subst. 

  (* K1, HeqcjXnp and HeqccfX need to imply that c is in cjZ (using
     AbsCoreSoundness_lemma). notice that cjZ are the already assigned
     cores. *)

  unfold abs_is_running in H1; simpl in H1.
  unfold abs_is_running_on_core. simpl.
  
  (* it follows that the left conclusion holds. *)
  admit.

  (****** 2.1.2.2. reqs are not satisfied, the job is blocked by j1 *)
  
  simpl in J2.

  unfold cond_opt_sched_output3 in J2.
  
  remember (BBf bX) as spinC.
  remember (CCf c csZ) as ccfX.
  
  (* is the job not spinning? *)
  destruct spinC.

  (***** 2.1.2.2.1.  the job is not spinning *)

  inversion J2; subst.
  
  (* is the core available? we don't need to ask; the job is blocked
   and it is not spinning, so the local condition does not matter, we
   just need the global one - that is, there is a blocking job, and
   this is j1 *)
  right.
  econstructor 1 with (x:=j1).

  (* is j1 higher priority or has it persistently locking? *)
  (*  remember (findE (map (fun x => (snd x, fst x)) cjZ) j1) as W1. *)
  remember (is_before (map fst (ws ++ [(jX, (rsX, csX, bX))])) j1 jX) as W1.
  
  destruct W1.

  (* 2.1.2.2.1.1.  j1 is higher priority than jX *)
  left.
  unfold abs_is_blocked_by_hpj.
  simpl.
  unfold new_block_list.
  rewrite <- HeqW1.
  simpl.
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.
  
  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (* 2.1.2.2.1.2.   j1 is not higher priority than jX *)
  right.
  
  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.
  
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (***** 2.1.2.2.2.  the job is spinning *)

  (* is the core available? in principle, also here we don't need to
   ask; the job is blocked and it is spinning, so the local condition
   does not matter, we just need the global one - that is, there is a
   blocking job, and this is j1 *)
  right.
  econstructor 1 with (x:=j1).

  (* is j1 higher priority or has it persistently locking? *)
  (*  remember (findE (map (fun x => (snd x, fst x)) cjZ) j1) as W1. *)
  remember (is_before (map fst (ws ++ [(jX, (rsX, csX, bX))])) j1 jX) as W1.
  
  destruct W1.

  (* 2.1.2.2.2.1.  j1 is higher priority than jX *)
  left.
  unfold abs_is_blocked_by_hpj.
  simpl.
  unfold new_block_list.
  rewrite <- HeqW1.
  simpl.
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.
  
  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (* 2.1.2.2.2.2.   j1 is not higher priority than jX *)
  right.
  
  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.
  
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (****** 2.2. core is not good for job *)
  simpl in J2.
  inversion J2; subst.

  unfold abs_can_run_on_core in H2.
  setoid_rewrite findE_nodup_concat_aux_lemma in H2.
  simpl in H2.
  rewrite H2 in HeqacX.
  intuition.

  admit.
Admitted. 



(**************************************************************************)  
  
  
  (* is the core available? *)
  destruct ccfX.

  (***** 2.1.2.2.2.1.  the core is available *)
  simpl in J2.
  inversion J2; subst. 

  (* processing H1 to get contradiction *)
  unfold abs_is_running in H1.
  simpl in H1.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 2.1.2.2.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion J2; subst. 

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)

  admit.

  




  


  right.

  unfold abs_has_been_blocked_by.
  simpl.
  unfold past_block_list.
  
  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

  (* the conclusion needs to follow from HeqrsatX *) 
  admit.

  admit.

  (***** 1.1.2.2.2.  the job is spinning *)

  (* is the core available? *)
  destruct ccfX.

  (***** 1.1.2.2.2.1.  the core is available *)
  simpl in H0.
  inversion H0; subst. 

  (* processing H2 to get contradiction *)
  unfold abs_is_running in H2.
  simpl in H2.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.

  (***** 1.1.2.2.2.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  inversion H0; subst. 

  (* K1: c is in cs3; then, under the intended interpretation of CCf, 
     HeqccfX is absurd.  
  *)

  admit.


  


(*****************************)
  
  destruct incs.
  destruct fsp.
  destruct llfs.

  admit.
  admit.

  destruct llfs.
  unfold cond_opt_sched_output2 in J2.

  destruct (CCf c csZ).
  destruct (BBf bX).
  admit.
  admit.

(** PROBLEM?? *)  
  

(****)

  destruct st1 as [asgs y0].
  destruct y0 as [y1 fcs].
  destruct y1 as [rqs lks].

  unfold schedule_job_auxC2.

  remember (InList csX c) as incs.
  remember (LLf (map R2L rsX) (ls0 ++ lks) jX) as llfs.
  remember (findE nps jX) as fsp.

  destruct incs.
  simpl in H4, H3; simpl.
  
  destruct fsp.
  destruct llfs.
  
  
  
  eapply small_step_lemma.  

(*************************************)
  
  unfold schedule_jobC2 in H0.
  unfold schedule_job_auxC2 in H0.
  
  remember (InList csX c) as acX.
  
  (* core is good or not for the job? *)
  destruct acX.

  Focus 2.
  (* H0 boils down to absurd (In _ nil)  *)
  admit.

  
  
  (****** 2.1. core is good *)
  simpl in H0.
  inversion Heqpp1; subst.
  simpl in H0.

  remember (findE nps jX) as jXnp. 
  
  (* is the core an NP executing one? *)
  destruct jXnp.
  simpl in H0.
  
  (****** 1.1.1. jX is NP, absurd from H2 *)
  simpl in H0.
  unfold abs_is_running in H2; simpl in H2.

  (* are the reqs satisfiable or is the job blocked? *)
  destruct rsatX as [ls1 | j1].
  
  
  

  

  

(* PROBLEM with abs_is_blocked_by: in this case we should only
   consider blocking locks, not requests *)
   

  
  
  


  
  (***** 1.1.2.1.1.2.  the core is not available. then there has to be
  a job that is already scheduled there. *)
  
  
  remember (findE nps jX) as jXnp. 

  rewrite app_nil_r in H0.
  
  (* core is available or not for the job? *)
  destruct acX.

  (****** 1.1. core is available *)
  simpl in H0.
  remember (LLf (map R2L rsX) ls0 jX) as rsatX.



  
  
  {- inversion H0; subst.
     simpl in H2.
     destruct (T_eq_dec jX jX).
     intuition.
     intuition.
  }   
  {- intuition. }


  
(*  
  
  admit.

  (* 1.1.2.  c is not in csX *)
  admit.
  
(*  destruct H0.
  inversion H; subst.
  intuition.
  (* admit. *)
*)  

*)

  (* 1.2. ji is not NP *)         
  remember (BBf bX) as bX1.

  (* 1.1.1.  c is in csX *)
  destruct (InList csX c).

  remember (LLf (map R2L rsX) (ls0 ++ []) jX) as lrs1.
  destruct lrs1 as [plk1 rqs1 | ].
  (* nothing is blocking *)
  

  (****)
  
  remember (LLf rs0 rsX ls0 (map R2L rsX) jX) as lrs1.
  destruct lrs1 as [plk1 rqs1].
  simpl in H0.

  (* 1.2.1.  c in csX *)
  destruct (InList csX c).
   
  destruct bX1.
  (* 1.2.1.1. ji is not spin-locking *) 

  destruct plk1.
  (* 1.2.1.1.1. ji is not blocked *)

  (* by H3, c is in csX. Then if (CCf c0 cs0) is Some _, contradiction
  follows from H2. Otherwise, c must be already assigned - but this
  cannot be here, because ji is the first job of the list (so,
  destruction of 'CCf c0 cs0' cannot give None). need a NoDupl
  assumption for H3. *)
  unfold abs_can_run_on_core in H3. simpl in H3.

  assert (findE (ws ++ [(jX, (rsX, csX, bX))]) jX =
          Some (rsX, csX, bX)) as k1. 
  eapply findE_nodup_concat_aux_lemma; eauto.

  rewrite k1 in H3.
  simpl in H3.

  unfold cond_opt_sched_output in H0.

  (* NOTE: add    In c cs0 -> CCf c cs0 = Some _  *)

  remember (CCf c cs0) as cscnd.
  destruct cscnd.

  simpl in H0.
  unfold abs_is_running in H2; simpl in H2.
  destruct H0.
  inversion H0; subst.
  simpl in H2.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.
  intuition.

  assert (CCf c cs0 <> None) as k2.
  eapply CCf_cond; eauto.
  intuition.
  
  (* 1.2.1.1.2. ji is blocked (see Heqlrs1). Then it must be blocked by
  some older job. *)
  right.

  econstructor 1 with (x:=j).
  split.

  unfold abs_is_blocked_by.
  simpl.
  unfold block_list.

  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

(* PROBLEM with abs_is_blocked_by: in this case we should only
   consider blocking locks, not requests *)
  
  
  admit.

  (* 1.2.2. ji is spin-locking. this means it's running, as there
  aren't higher-riority jobs, so 'CCf c0 cs0' cannot give None (and
  absurd follows from H2) *)
  admit.

  (* 2. ji is not the first job *)
  unfold schedule_job_aux in H0.
  remember (findE nps jX) as jXnp.
  remember (p :: schedsf) as schedsf1.
  
  (*** is the core an NP executing one? *)
  destruct jXnp.

  (* 2.1. ji is NP, absurd from H2 *)
  simpl in H0.
  unfold abs_is_running in H2; simpl in H2.
  admit.

  (* 2.2. ji is not NP *)
  remember (BBf bX) as bX1.

  remember p as sst6.
  destruct sst6 as [cj6 pp6].
  destruct pp6 as [pp6 cs6].
  destruct pp6 as [req6 lock6].

  simpl in H0.
  remember (LLf req6 rsX lock6 (map R2L rsX)) as lrs6.
  destruct lrs6 as [plk6 rqs6].
  simpl in H0.

  destruct bX1.
  (* 2.2.1. ji is not spin-locking *) 
  
  destruct plk6.
  (* 2.2.1.1. ji is not blocked *)

  simpl in H0.
  
  (* by H3, c is in csX. Then if (CCf c0 fcs) is Some _, contradiction
  follows from H2. Otherwise, c must be already assigned. *)
  admit.

  (* 2.2.1.2. ji is blocked (see Heqlrs6). It must be blocked either
  by a higher-priority job or by an older one *)
  simpl in H0.
  admit.
  
  (* 2.2.2. ji is spin-locking. It must be either (CCf c0 fcs) is Some
  _ (absurd from H2), or it is None (then c must be already assigned) *)
  admit.

Admitted.  
  




Lemma LocAbsSoundness_step_lemma {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list (L1 * L2) -> list (L1 * L2) ->
               J -> (list (L1 * L2) + J)) 
         (RRf: list R -> list R -> list R) 
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff4: L1 -> J)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) (c: C) :
  
  LocAbsSoundness_step R2L LLf RRf CCf BBf cs0 rs0 ls0
                       ff2 ff4 nps ws prf ji c.
  
  unfold LocAbsSoundness_step.

  intros K K0 K1.
  unfold LocAbsSoundness.
  intros sst0 sst1 H H0 H1 H2 H3.
    
  unfold schedule_job in H0.

  remember ji as ji1.
  destruct ji1 as [jX ppX].
  destruct ppX as [qqX bX].
  destruct qqX as [rsX csX].

  rename sst1 into sst.
  remember sst as sst1.
  destruct sst1 as [cj3 pp3].
  destruct pp3 as [pp3 cs3].
  destruct pp3 as [req3 lock3].

  rename prf into schedsf.
  destruct schedsf. 
  
  (******** 1. ji is the first job *)
  simpl in H0.
  remember (findE nps jX) as jXnp. 
  
  (*** is the core an NP executing one? *)
  destruct jXnp.
  
  (* 1.1. ji is NP, absurd from H2 *)
  simpl in H0.
  unfold abs_is_running in H2; simpl in H2.

  (* 1.1.1.  c is in csX *)
  destruct (InList csX c).
  simpl in H0.

  destruct (LLf (map R2L rsX) (ls0 ++ []) jX).
  simpl in H0.
  destruct H0.
  inversion H0; subst.
  simpl in H2.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.
  intuition.

  simpl in H0.
  destruct H0.
  inversion H0; subst.
  simpl in H2.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.
  intuition.

  simpl in H0.
  intuition.
  
(*  
  
  admit.

  (* 1.1.2.  c is not in csX *)
  admit.
  
(*  destruct H0.
  inversion H; subst.
  intuition.
  (* admit. *)
*)  

*)

  (* 1.2. ji is not NP *)         
  remember (BBf bX) as bX1.

  (* 1.1.1.  c is in csX *)
  destruct (InList csX c).

  remember (LLf (map R2L rsX) (ls0 ++ []) jX) as lrs1.
  destruct lrs1 as [plk1 rqs1 | ].
  (* nothing is blocking *)
  

  (****)
  
  remember (LLf rs0 rsX ls0 (map R2L rsX) jX) as lrs1.
  destruct lrs1 as [plk1 rqs1].
  simpl in H0.

  (* 1.2.1.  c in csX *)
  destruct (InList csX c).
   
  destruct bX1.
  (* 1.2.1.1. ji is not spin-locking *) 

  destruct plk1.
  (* 1.2.1.1.1. ji is not blocked *)

  (* by H3, c is in csX. Then if (CCf c0 cs0) is Some _, contradiction
  follows from H2. Otherwise, c must be already assigned - but this
  cannot be here, because ji is the first job of the list (so,
  destruction of 'CCf c0 cs0' cannot give None). need a NoDupl
  assumption for H3. *)
  unfold abs_can_run_on_core in H3. simpl in H3.

  assert (findE (ws ++ [(jX, (rsX, csX, bX))]) jX =
          Some (rsX, csX, bX)) as k1. 
  eapply findE_nodup_concat_aux_lemma; eauto.

  rewrite k1 in H3.
  simpl in H3.

  unfold cond_opt_sched_output in H0.

  (* NOTE: add    In c cs0 -> CCf c cs0 = Some _  *)

  remember (CCf c cs0) as cscnd.
  destruct cscnd.

  simpl in H0.
  unfold abs_is_running in H2; simpl in H2.
  destruct H0.
  inversion H0; subst.
  simpl in H2.
  destruct (T_eq_dec jX jX).
  intuition.
  intuition.
  intuition.

  assert (CCf c cs0 <> None) as k2.
  eapply CCf_cond; eauto.
  intuition.
  
  (* 1.2.1.1.2. ji is blocked (see Heqlrs1). Then it must be blocked by
  some older job. *)
  right.

  econstructor 1 with (x:=j).
  split.

  unfold abs_is_blocked_by.
  simpl.
  unfold block_list.

  setoid_rewrite findE_nodup_concat_aux_lemma.
  simpl.

(* PROBLEM with abs_is_blocked_by: in this case we should only
   consider blocking locks, not requests *)
  
  
  admit.

  (* 1.2.2. ji is spin-locking. this means it's running, as there
  aren't higher-riority jobs, so 'CCf c0 cs0' cannot give None (and
  absurd follows from H2) *)
  admit.

  (* 2. ji is not the first job *)
  unfold schedule_job_aux in H0.
  remember (findE nps jX) as jXnp.
  remember (p :: schedsf) as schedsf1.
  
  (*** is the core an NP executing one? *)
  destruct jXnp.

  (* 2.1. ji is NP, absurd from H2 *)
  simpl in H0.
  unfold abs_is_running in H2; simpl in H2.
  admit.

  (* 2.2. ji is not NP *)
  remember (BBf bX) as bX1.

  remember p as sst6.
  destruct sst6 as [cj6 pp6].
  destruct pp6 as [pp6 cs6].
  destruct pp6 as [req6 lock6].

  simpl in H0.
  remember (LLf req6 rsX lock6 (map R2L rsX)) as lrs6.
  destruct lrs6 as [plk6 rqs6].
  simpl in H0.

  destruct bX1.
  (* 2.2.1. ji is not spin-locking *) 
  
  destruct plk6.
  (* 2.2.1.1. ji is not blocked *)

  simpl in H0.
  
  (* by H3, c is in csX. Then if (CCf c0 fcs) is Some _, contradiction
  follows from H2. Otherwise, c must be already assigned. *)
  admit.

  (* 2.2.1.2. ji is blocked (see Heqlrs6). It must be blocked either
  by a higher-priority job or by an older one *)
  simpl in H0.
  admit.
  
  (* 2.2.2. ji is spin-locking. It must be either (CCf c0 fcs) is Some
  _ (absurd from H2), or it is None (then c must be already assigned) *)
  admit.

Admitted.  
  



(********************************************************************)
(********************************************************************)

Definition LocAbsSoundness_step_OLD {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list R -> list R ->
               list (L1 * L2) -> list (L1 * L2) ->
               option (list (L1 * L2)) * list R)
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff1: list R -> J -> list R)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff3: list L1 -> bool)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) : Prop :=

  let j1 := fst ji
  in let ws1 := ws ++ [ji]
  in let cs1 := snd (fst (snd ji))                 
  in forall sst : list (C * J) * (list R * list (L1 * L2) * list C),
     In sst (fold_schedule_job R2L LLf CCf BBf cs0 rs0 ls0 nps ws1 prf) ->
     (forall j : J,
       InList (map fst ws) j = true ->
       AbsSoundness R2L rs0 ls0 ff1 ff2 ff3 nps ws1 sst j) ->
     forall c, InList cs1 c = true ->
      LocAbsSoundness R2L rs0 ls0 ff1 ff2 ff3 nps ws1 sst j1 c. 

Definition AbsSoundness_step_OLD {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list R -> list R ->
               list (L1 * L2) -> list (L1 * L2) ->
               option (list (L1 * L2)) * list R)
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff1: list R -> J -> list R)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff3: list L1 -> bool)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) : Prop :=

  let j1 := fst ji
  in let ws1 := ws ++ [ji]
  in let cs1 := snd (fst (snd ji))                 
  in forall sst : list (C * J) * (list R * list (L1 * L2) * list C),
     In sst (fold_schedule_job R2L LLf CCf BBf cs0 rs0 ls0 nps ws1 prf) ->
     (forall j : J,
       InList (map fst ws) j = true ->
       AbsSoundnessE R2L cs0 rs0 ls0 ff1 ff2 ff3 nps ws1 sst j) ->
     AbsSoundnessE R2L cs0 rs0 ls0 ff1 ff2 ff3 nps ws1 sst j1. 


Definition AbsSoundness_step {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list R -> list R ->
               list (L1 * L2) -> list (L1 * L2) ->
               option (list (L1 * L2)) * list R)
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff1: list R -> J -> list R)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff3: list L1 -> bool)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) : Prop :=

  let j1 := fst ji
  in let ws1 := ws ++ [ji]
     in forall sst0 sst : list (C * J) * (list R * list (L1 * L2) * list C),
        In sst0 prf ->    
        In sst (schedule_job R2L LLf CCf BBf cs0 rs0 ls0 nps prf ji) ->
        (forall j : J,
          InList (map fst ws) j = true ->
          AbsSoundness R2L rs0 ls0 ff1 ff2 ff3 nps ws1 sst j
          /\ AbsCoreSoundness cs0 nps sst0) ->
        AbsSoundness R2L rs0 ls0 ff1 ff2 ff3 nps ws1 sst j1
        /\ AbsCoreSoundness cs0 nps sst. 





(*
Definition AbsSoundness_AN_step_5 {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: B -> list R -> list R ->
               list (L1 * L2) -> list (L1 * L2) ->
               option (list (L1 * L2)) * list R)
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff1: list R -> J -> list R)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff3: list L1 -> bool)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) : Prop :=

  let j1 := fst ji
  in let ws1 := ws ++ [ji]                 
  in forall sst : list (C * J) * (list R * list (L1 * L2) * list C),
     In sst (schedule_job R2L LLf CCf cs0 rs0 ls0 nps prf ji) ->
     (forall j : J,
       InList (map fst ws) j = true ->
       AbsSoundness R2L LLf CCf cs0 rs0 ls0 ff1 ff2 ff3 nps ws sst j) ->
      AbsSoundness R2L LLf CCf cs0 rs0 ls0 ff1 ff2 ff3 nps ws sst j1. 
*)




Lemma LocAbsSoundness_step_lemma {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list R -> list R ->
               list (L1 * L2) -> list (L1 * L2) ->
               option (list (L1 * L2)) * list R)
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff1: list R -> J -> list R)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff3: list L1 -> bool)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) :
  AbsSoundness_step R2L LLf CCf BBf cs0 rs0 ls0
                         ff1 ff2 ff3 nps ws prf ji.

  unfold AbsSoundness_step.

  rewrite fold_schedule_job_aux1_lemma.

  unfold AbsSoundnessE.
  intros.
  split.
  unfold AbsSoundness.
  intros.
  
  remember (fold_schedule_job R2L LLf CCf BBf cs0 rs0 ls0 nps ws prf)
    as schedsf.
  
  unfold schedule_job in H.

  remember ji as ji1.
  destruct ji1 as [jX ppX].
  destruct ppX as [qqX bX].
  destruct qqX as [rsX csX].
  
  remember sst as sst1.
  destruct sst1 as [cj3 pp3].
  destruct pp3 as [pp3 cs3].
  destruct pp3 as [req3 lock3].
  
  destruct schedsf. 
  
  (* 1. ji is the first job *)
  simpl in H.
  remember (findE nps jX) as jXnp. 
  
  (*** is the core an NP executing one? *)
  destruct jXnp.
  
  (* 1.1. ji is NP, absurd from H1 *)
  simpl in H.
  unfold abs_is_running in H1; simpl in H1.
  admit.
  
  (* 1.2. ji is not NP *)         
  remember (BBf bX) as bX1.
  remember (LLf rs0 rsX ls0 (map R2L rsX)) as lrs1.
  destruct lrs1 as [plk1 rqs1].
  simpl in H.

  destruct bX1.
  (* 1.2.1. ji is not spin-locking *) 

  destruct plk1.
  (* 1.2.1.1. ji is not blocked *)

  (* by H2, c is in csX. Then if (CCf c cs0) is Some _, contradiction
  follows from H1. Otherwise, c must be already assigned - but this
  cannot be here, because ji is the first job of the list (so,
  destruction of 'CCf c0 cs0' cannot give None).  need a NoDupl
  assumption for H2. *)
  unfold abs_can_run_on_core in H2.
  simpl in H2.
  admit.

  (* 1.2.1.2. ji is blocked (see Heqlrs1). Then it must be blocked by
  some older job.  *)
  admit.

  (* 1.2.2. ji is spin-locking. this means it's running, as there
  aren't higher-riority jobs, so 'CCf c0 cs0' cannot give None (and
  absurd follows from H2) *)
  admit.

  (* 2. ji is not the first job *)
  unfold schedule_job_aux in H.
  remember (findE nps jX) as jXnp.
  remember (p :: schedsf) as schedsf1.
  
  (*** is the core an NP executing one? *)
  destruct jXnp.

  (* 2.1. ji is NP, absurd from H1 *)
  simpl in H.
  unfold abs_is_running in H1; simpl in H1.
  admit.

  (* 2.2. ji is not NP *)
  remember (BBf bX) as bX1.

  remember p as sst6.
  destruct sst6 as [cj6 pp6].
  destruct pp6 as [pp6 cs6].
  destruct pp6 as [req6 lock6].

  simpl in H.
  remember (LLf req6 rsX lock6 (map R2L rsX)) as lrs6.
  destruct lrs6 as [plk6 rqs6].
  simpl in H.

  destruct bX1.
  (* 2.2.1. ji is not spin-locking *) 
  
  destruct plk6.
  (* 2.2.1.1. ji is not blocked *)

  simpl in H.
  
  (* by H2, c is in csX. Then if (CCf c0 fcs) is Some _, contradiction
  follows from H1. Otherwise, c must be already assigned. *)
  admit.

  (* 2.2.1.2. ji is blocked (see Heqlrs6). It must be blocked either
  by a higher-priority job or by an older one *)
  simpl in H.
  admit.
  
  (* 2.2.2. ji is spin-locking. It must be either (CCf c0 fcs) is Some
  _ (absurd from H1), or it is None (then c must be already assigned) *)
  admit.

  (* prove LocAbsCoreSoundness *)
  unfold LocAbsCoreSoundness.
  intros.
  
  
  admit.

  (* discharge final obligations *)
  exact ff1.
  exact ff2.
  exact ff3.

Admitted.  
  



(***************************************************************)

(*
  (fold_left (schedule_job R2L LLf CCf cs0 rs0 ls0 nps) (ws ++ [ji]) prf) =
  schedule_job R2L LLf CCf cs0 rs0 ls0 nps 
     (fold_left (schedule_job R2L LLf CCf cs0 rs0 ls0 nps) ws prf) ji.
Admitted.
*)

Lemma LocAbsSoundness_step_lemma {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: list R -> list R ->
               list (L1 * L2) -> list (L1 * L2) ->
               option (list (L1 * L2)) * list R)
         (CCf: C -> list C -> option (list C))
         (BBf: B -> bool)
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff1: list R -> J -> list R)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff3: list L1 -> bool)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) :
  LocAbsSoundness_step R2L LLf CCf BBf cs0 rs0 ls0
                         ff1 ff2 ff3 nps ws prf ji.

  unfold LocAbsSoundness_step.

  rewrite fold_schedule_job_aux1_lemma.

  intros.
  unfold LocAbsSoundness.
  intros.
  
  remember (fold_schedule_job R2L LLf CCf BBf cs0 rs0 ls0 nps ws prf)
    as schedsf.
  
  unfold schedule_job in H.

  remember ji as ji1.
  destruct ji1 as [jX ppX].
  destruct ppX as [qqX bX].
  destruct qqX as [rsX csX].
  
  remember sst as sst1.
  destruct sst1 as [cj3 pp3].
  destruct pp3 as [pp3 cs3].
  destruct pp3 as [req3 lock3].
  
  destruct schedsf; simpl in H.
  
  (* 1. ji is the first job *)         
  remember (findE nps jX) as jXnp. 
  
  (*** is the core an NP executing one? *)
  destruct jXnp.
  
  (* 1.1. ji is NP, absurd from H2 *)
  simpl in H.
  unfold abs_is_running in H2; simpl in H2.
  admit.
  
  (* 1.2. ji is not NP *)         
  remember (BBf bX) as bX1.
  remember (LLf rs0 rsX ls0 (map R2L rsX)) as lrs1.
  destruct lrs1 as [plk1 rqs1].
  simpl in H.

  destruct bX1.
  (* 1.2.1. ji is not spin-locking *) 

  destruct plk1.
  (* 1.2.1.1. ji is not blocked *)

  (* by H3, c is in csX. Then if (CCf c cs0) is Some _, contradiction
  follows from H2. Otherwise, c must be already assigned - but this
  cannot be here, because ji is the first job of the list. *)
  admit.

  (* 1.2.1.2. ji is blocked (see Heqlrs1). this should not be
  possible, becasue ji is the first job. WRONG: contradiction follows from
  H (empty list). *)
  admit.

  (* 1.2.2. ji is spin-locking. It must be either (CCf c cs0) is Some
  _ (absurd from H2), WRONG: or it is None (then H is absurd) *)
  admit.

  (* 2. ji is not the first job *)         
  remember (findE nps jX) as jXnp. 
  
  (*** is the core an NP executing one? *)
  destruct jXnp.

  (* 2.1. ji is NP, absurd from H2 *)
  simpl in H.
  unfold abs_is_running in H2; simpl in H2.
  admit.

  (* 2.2. ji is not NP *)
  remember (BBf bX) as bX1.

  remember p as sst6.
  destruct sst6 as [cj6 pp6].
  destruct pp6 as [pp6 cs6].
  destruct pp6 as [req6 lock6].

  simpl in H.
  remember (LLf req6 rsX lock6 (map R2L rsX)) as lrs6.
  destruct lrs6 as [plk6 rqs6].
  simpl in H.

  destruct bX1.
  (* 2.2.1. ji is not spin-locking *) 
  
  destruct plk6.
  (* 2.2.1.1. ji is not blocked *)

  simpl in H.
  
  (* by H3, c is in csX. Then if (CCf c cs6) is Some _, contradiction
  follows from H2. Otherwise, c must be already assigned. *)
  admit.

  (* 2.2.1.2. ji is blocked (see Heqlrs1). contradiction follows from
  H (empty list) (???) *)
  simpl in H.
  admit.
  
  (* 2.2.2. ji is spin-locking. It must be either (CCf c cs0) is Some
  _ (absurd from H2), or it is None (then H is absurd) *)
  admit.

Admitted.  
  
   
(*  
  (* case 1: LLf -> None => there is a locking job *)

  (* case 2: CCf -> None => then c must have already been allocated.
     here an induction hyp might be needed. for example, in sst, the
     allocated cores and the free ones must equal the present ones. *)
  
  unfold schedule_job_aux in H.
  (* *)
  unfold schedule_job_aux in H.
  
  destruct ji as [jX ppX].
  destruct ppX as [qqX bX].
  destruct qqX as [rsX csX].

  (*** is the core an NP executing one? *)
  destruct (findE nps jX).
  (* it is not (if it was, absurd from H2) *)
  simpl in H.

  remember (findE nps jX) as jXnp. 
  
  (*** is the core an NP executing one? *)
  destruct jXnp.
*)  




Lemma AbsSoundness_AN_step_4_lemma {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: B -> list R -> list R ->
               list (L1 * L2) -> list (L1 * L2) ->
               option (list (L1 * L2)) * list R)
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff1: list R -> J -> list R)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff3: list L1 -> bool)
         (nps: list (J * C))
         (ws: list (J * (list R * list C * B)))
         (prf: list (list (C * J) * (list R * list (L1 * L2) * list C)))
         (ji: (J * (list R * list C * B))) :
  AbsSoundness_AN_step_4 R2L LLf CCf cs0 rs0 ls0
                         ff1 ff2 ff3 nps ws prf ji.

  unfold AbsSoundness_AN_step_4.

  rewrite fold_schedule_job_aux1_lemma.

  intros.
  unfold AbsSoundness.
  intros.
  
  remember (fold_schedule_job R2L LLf CCf cs0 rs0 ls0 nps ws prf) as schedsf.
  
  unfold schedule_job in H.
  destruct schedsf.
  unfold schedule_job_aux in H.
  
  destruct ji as [jX ppX].
  destruct ppX as [qqX bX].
  destruct qqX as [rsX csX].

  destruct (findE nps jX).
  simpl in H.

  admit.

  simpl in H.
  
(* ... *)  

  unfold schedule_job. 
  unfold AbsSoundness.
  
  simpl.
  induction ws.
  simpl.
  intros.
  admit.

  simpl.
  intros.
  
  


Lemma AbsSoundness_AN_step_2_lemma {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: B -> list R -> list R ->
               list (L1 * L2) -> list (L1 * L2) ->
               option (list (L1 * L2)) * list R)
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff0: B -> bool)
         (ff1: list R -> J -> list R)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff3: list L1 -> bool)
         (ws: list (J * (list R * list C * B))) (n: nat) :
  AbsSoundness_AN_step_2 R2L LLf CCf cs0 rs0 ls0
                         ff0 ff1 ff2 ff3 ws n.
  unfold AbsSoundness_AN_step_2.
  unfold AbsSoundness_prefixAN.
  
  



     AbsSoundness_statement R2L LLf CCf cs0 rs0 ls0 ff0
                           ff1 ff2 ff3 ws1 sst ->
     AbsSoundness R2L LLf CCf cs0 rs0 ls0 ff0 ff1 ff2 ff3 sst j.

  

Lemma AbsSoundness_AN_step_1_lemma {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: B -> list R -> list R ->
               list (L1 * L2) -> list (L1 * L2) ->
               option (list (L1 * L2)) * list R)
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff0: B -> bool)
         (ff1: list R -> J -> list R)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff3: list L1 -> bool)
         (ws: list (J * (list R * list C * B))) (n: nat) :
  AbsSoundness_AN_step R2L LLf CCf cs0 rs0 ls0
                       ff0 ff1 ff2 ff3 ws n.
  unfold AbsSoundness_AN_step.
  unfold AbsSoundness_AN.
  unfold AbsSoundness_prefixAN.




  
  
(forall sst : list (C * J) * (list R * list (L1 * L2) * list C),
   In sst (mk_allpathsK6L R2L LLf CCf cs0 rs0 ls0 ws) ->
   forall j : J,
   InList (firstn n (map fst ws)) j = true ->
   AbsSoundness R2L LLf CCf cs0 rs0 ls0 ff0 ff1 ff2 ff3 ws sst j) ->
  forall sst : list (C * J) * (list R * list (L1 * L2) * list C),
  In sst (mk_allpathsK6L R2L LLf CCf cs0 rs0 ls0 ws) ->
  forall j : J,
  InList (firstn (S n) (map fst ws)) j = true ->
  AbsSoundness R2L LLf CCf cs0 rs0 ls0 ff0 ff1 ff2 ff3 ws sst j


  


          


Lemma AbsSoundness_lemma {J B R L1 L2 C}
      {X1: BDT J} {X4: BDT L1} {X5: BDT C}
         (R2L: R -> (L1 * L2))
         (LLf: B -> list R -> list R ->
               list (L1 * L2) -> list (L1 * L2) ->
               option (list (L1 * L2)) * list R)
         (CCf: C -> list C -> option (list C))
         (cs0: list C)
         (rs0: list R)
         (ls0: list (L1 * L2))
         (ff0: B -> bool)
         (ff1: list R -> J -> list R)
         (ff2: list (L1 * L2) -> J -> list (L1 * L2))
         (ff3: list L1 -> bool)
         (ws: list (J * (list R * list C * B))) :
  AbsSoundness_statement R2L LLf CCf cs0 rs0 ls0 ff0 ff1 ff2 ff3 ws.
Proof.
  unfold AbsSoundness_statement.
  intros.
  remember (mk_allpathsK6L R2L LLf CCf cs0 rs0 ls0 ws) as stts.
  unfold mk_allpathsK6L in Heqstts.

  induction ws.
  unfold AbsSoundness.
  intros.
  unfold abs_is_pending in H0.
  simpl in H0.
  inversion H0.


(* not needed *)  
  eapply (@GeneralizeListProp_lemma
            (list (C * J) * (list R * list (L1 * L2) * list C))
            (fun sst => forall j : J,
              abs_is_pending ws j = true ->
              AbsSoundness R2L LLf CCf cs0 rs0 ls0 ff0 ff1 ff2 ff3 ws sst j)).
  intros.  
  induction stts0.
  inversion H0.
  simpl in H0.
  destruct H0.
  inversion H0; subst.
  clear IHstts0.
  specialize (H s).
  assert (In s (s :: stts0)) as k.
  simpl.
  left; auto.
  specialize (H k).
  clear H2 k.
  admit.
  
  eapply IHstts0.
  clear IHstts0.
  clear H1.
  intros.
  eapply H; eauto.
  simpl.
  right; auto.
  auto.
Admitted.
  


(********************************************************************)

Definition HrPrior {M: Model} (sst: SchedState M) (c: cluster_id)
           (j1 j2: job_id) : Prop :=
  let fenv := full_env M sst in
  let m1 := findE fenv j1 in
  let m2 := findE fenv j2 in
  forall (fi1 fi2: FInfo), (m1 = Some fi1) -> (m2 = Some fi2) ->
         base_DPrior_SHrB (model_task_pol M) c (j1, fi1) (j2, fi2) = true.

Fixpoint ordered {M: Model} (sst: SchedState M) l
         (ls: list job_id) : Prop :=
  match ls with
  | nil => True
  | x :: xs => match xs with
               | nil => True            
               | y :: ys =>
                 HrPrior sst l x y /\ ordered sst l xs
               end                                 
  end.

(********************************************************************)

Definition buildSched_step_W (M: Model) (l: cluster_id) (j: job_id)
           (sst: SchedState M) : RS (SchedState M) :=
  match sst with
  | SST _ tenv env cenv renv lenv tmod =>
    let t := tmm_SchedTime tmod
    in let TP := model_task_pol M
    in let LP := model_lock_protocol M              
    in Bind (buildSchedule_step TP LP tenv lenv t l j (env, cenv, renv))
            (fun x => let y := fst x
                      in Ret (SST M tenv (fst y) (snd y) (snd x) lenv tmod))
  end.        
  
Fixpoint buildSched_rec_W (M: Model) (l: cluster_id) (js: list job_id)
         (sst: SchedState M) : RS (SchedState M) :=
  match sst with
  | SST _ tenv env cenv renv lenv tmod =>
    let t := tmm_SchedTime tmod
    in let TP := model_task_pol M 
    in let LP := model_lock_protocol M               
    in match js with
    (* no more jobs to be scheduled *)
    | nil => Ret sst
    (* next trying to schedule i *)         
    | j :: js1 => Bind (buildSched_step_W M l j sst)
                       (buildSched_rec_W M l js1)
  end end.                               




                     
Definition SST_correct (M: Model) (sst: SchedState M) : Prop :=
     forall l: cluster_id, is_a_cluster M l ->
     forall c: core_id, is_a_core_in_cluster M c l ->                       
     forall j1: job_id,
                is_executing_on_core M sst j1 c -> 
                is_preemptible M sst j1 ->          
        forall j2: job_id,
        is_runnable_on_core M sst j2 c ->          
        is_not_strongly_blocked M sst j2 ->
        HEqPrior M sst l j2 j1 ->
        is_executing M sst j2.

(* Notice: preemptible implies not just scheduled *)
Definition SST_correct_prosa (M: Model) (sst: SchedState M) : Prop :=
     forall l: cluster_id, is_a_cluster M l ->
     forall c: core_id, is_a_core_in_cluster M c l ->                       
     forall j2: job_id,
        ~ is_executing M sst j2 ->
        is_runnable_on_core M sst j2 c ->          
        is_not_strongly_blocked M sst j2 ->
        exists j1: job_id,  
                   is_executing_on_core M sst j1 c /\
                   (HEqPrior M sst l j1 j2 \/
                    ~ is_preemptible M sst j1).


(*****************************************************************)

Lemma inList_app_left ls1 ls2 x:
  inList ls1 x = true -> inList (ls1 ++ ls2) x = true.
  induction ls1.
  simpl; intros; intuition.
  simpl.
  destruct (Nat.eq_dec a x); auto.
Qed.  
  
Lemma inList_app_right ls1 ls2 x:
  inList ls2 x = true -> inList (ls1 ++ ls2) x = true.
  induction ls1.
  simpl; intros; intuition.
  simpl; intros.
  destruct (Nat.eq_dec a x); auto.
Qed.  

Lemma inList_app_split ls1 ls2 x:
  inList (ls1 ++ ls2) x = true -> inList ls1 x = true \/ inList ls2 x = true.
  induction ls1.
  simpl; auto.
  simpl; intros.
  destruct (Nat.eq_dec a x); auto.
Qed.  

Lemma inList_app_split_1 ls x1 x2:
  inList (ls ++ [x1]) x2 = true -> inList ls x2 = true \/ x2 = x1.
  intros.
  eapply inList_app_split in H.
  simpl in H.
  destruct (Nat.eq_dec x1 x2); auto.
  destruct H; intuition.
Qed.

Lemma inList_cons_split ls x1 x2:
  inList (x1 :: ls) x2 = true -> inList ls x2 = true \/ x2 = x1.
  induction ls; simpl; intros.
  destruct (Nat.eq_dec x1 x2); eauto.
  destruct (Nat.eq_dec x1 x2); eauto.
Qed.  
  
Lemma inList_app_1f ls x1 x2:
  inList (x1 :: ls) x2 = false -> inList ls x2 = false.
  induction ls; simpl; auto.
  destruct (Nat.eq_dec x1 x2); subst.
  intro; congruence.
  auto.
Qed.  

Lemma inList_app_1t ls x1 x2:
  inList ls x2 = true -> inList (x1 :: ls) x2 = true.
  induction ls; simpl; auto; intros.
  destruct (Nat.eq_dec x1 x2); auto.
  destruct (Nat.eq_dec x1 x2); auto.
Qed.


(*******************************************************************)

Definition blocked_job_schema M
           (P : SchedState M -> SchedState M -> cluster_id -> job_id -> Prop)
           sst l := 
  (forall j1, is_executing M sst j1 -> is_not_strongly_blocked M sst j1) ->
  forall j f, 
    Some f = findE (mkFEnv (task_env M sst) (job_env M sst)) j -> 
    OK (option REnv) None =
        update_res_envM (res_env M sst) j
                      (tmm_SchedTime (time_mod M sst))
                      (map fst (missing_locks (JInf f))) ->
    P sst sst l j.

Definition continue_job_schema M
           (P : SchedState M -> SchedState M -> cluster_id -> job_id -> Prop)
           sst1 l :=
  forall sst2 j ti ji f0 env1 cenv1 renv1,
  (forall j, is_executing M sst1 j -> is_not_strongly_blocked M sst1 j) ->
           
  Some (FI ti ji) = findE (mkFEnv (task_env M sst1) (job_env M sst1)) j ->
  
  OK (option REnv) (Some renv1) =
       update_res_envM (res_env M sst1) j
                       (tmm_SchedTime (time_mod M sst1))
                       (map fst (missing_locks ji)) ->
  
  Some f0 = lp_protocol_post (model_lock_protocol M)
                             (map_update_lock_info (job_env M sst1) renv1) j ->
  
  env1 = updateE (map_update_lock_info (job_env M sst1) renv1) j f0 ->
  
  OK CEnv cenv1 =
      preempt_strongly_blocked env1 (core_env M sst1) renv1 ->
  
  sst2 = SST M (task_env M sst1) env1 cenv1 renv1 (cluster_env M sst1)
             (time_mod M sst1) ->

  P sst1 sst2 l j.
  
Definition switch_job_schema M
           (P : SchedState M -> SchedState M -> cluster_id -> job_id -> Prop)
           sst1 l :=
  forall sst2 j ti ji f0 env1 cenv1 cenv2 renv1,
  (forall j, is_executing M sst1 j -> is_not_strongly_blocked M sst1 j) ->
           
  Some (FI ti ji) = findE (mkFEnv (task_env M sst1) (job_env M sst1)) j ->
  
  OK (option REnv) (Some renv1) =
       update_res_envM (res_env M sst1) j
                       (tmm_SchedTime (time_mod M sst1))
                       (map fst (missing_locks ji)) ->
  
  Some f0 = lp_protocol_post (model_lock_protocol M)
                             (map_update_lock_info (job_env M sst1) renv1) j ->
  
  env1 = updateE (map_update_lock_info (job_env M sst1) renv1) j f0 ->
  
  OK CEnv cenv1 =
      preempt_strongly_blocked env1 (core_env M sst1) renv1 ->
  
  sst2 = SST M (task_env M sst1) env1 cenv2 renv1 (cluster_env M sst1)
             (time_mod M sst1) ->

  false = (executing (cluster_env M sst1) cenv1 j &&
                can_carry_on (task_env M sst1)
                             env1 (cluster_env M sst1) cenv1 l j)%bool ->

  OK (option CEnv) (Some cenv2) =
               base_core_assign_CO (model_task_pol M) 
                 (model_lock_protocol M) (task_env M sst1)
                 env1 (cluster_env M sst1) cenv1 renv1 l j ->  

  P sst1 sst2 l j.
  

Definition discard_job_schema M
           (P : SchedState M -> SchedState M -> cluster_id -> job_id -> Prop)
           sst l :=
  forall j ti ji f0 env1 cenv1 renv1,  
  (forall j, is_executing M sst j -> is_not_strongly_blocked M sst j) ->
  Some (FI ti ji) = findE (mkFEnv (task_env M sst) (job_env M sst)) j -> 
  OK (option REnv) (Some renv1) =
       update_res_envM (res_env M sst) j
                       (tmm_SchedTime (time_mod M sst))
                       (map fst (missing_locks ji)) ->
  Some f0 = lp_protocol_post (model_lock_protocol M)
                             (map_update_lock_info (job_env M sst) renv1) j ->
  env1 = updateE (map_update_lock_info (job_env M sst) renv1) j f0 ->
  OK CEnv cenv1 =
      preempt_strongly_blocked env1 (core_env M sst) renv1 ->
  
  false = (executing (cluster_env M sst) cenv1 j &&
                can_carry_on (task_env M sst)
                             env1 (cluster_env M sst) cenv1 l j)%bool ->

  OK (option CEnv) None =
               base_core_assign_CO (model_task_pol M) 
                 (model_lock_protocol M) (task_env M sst)
                 env1 (cluster_env M sst) cenv1 renv1 l j ->  
  
  P sst sst l j.
  

Lemma gen_prop_build_step M (P : SchedState M -> SchedState M ->
                       cluster_id -> job_id -> Prop) :
  model_algorithm M = V2 ->
  forall sst1 l  
         (W0: forall j1, is_executing M sst1 j1 ->
                         is_not_strongly_blocked M sst1 j1)
         (W1: blocked_job_schema M P sst1 l)
         (W2: continue_job_schema M P sst1 l)
         (W3: switch_job_schema M P sst1 l)
         (W4: discard_job_schema M P sst1 l)
         j sst2,
    OK _ sst2 = buildSched_step_W M l j sst1 ->
    P sst1 sst2 l j.
Proof.
  intros. 
  remember sst1 as sst1a.
  destruct sst1.
  rewrite Heqsst1a in H0.
  unfold buildSched_step_W in H0.
  unfold buildSchedule_step in H0.

  simpl in H0.

  remember (findE (mkFEnv task_env job_env) j) as mj1.
  destruct mj1; simpl.
  2: {
        simpl in H0.
        inversion H0.
  }

  (* checks whether lock requests can be satisfied *)
  remember (locks_assign (model_task_pol M) (model_lock_protocol M) task_env
             job_env res_env j (JInf f) (tmm_SchedTime time_mod)) as LA_comp.
  destruct LA_comp; simpl.
  2: {
        simpl in H0.
        inversion H0.
  }   

  destruct a; unfold locks_assign in HeqLA_comp; simpl in HeqLA_comp.
  2: { (* lock requests cannot be satisfied *)
     remember (update_res_envM res_env j (tmm_SchedTime time_mod)
                            (map fst (missing_locks (JInf f)))) as URS_comp.
     destruct URS_comp; simpl.
     - destruct a.
       + remember (lp_protocol_post (model_lock_protocol M)
                            (map_update_lock_info job_env r) j) as LPP_comp.
         destruct LPP_comp.
         * inversion HeqLA_comp. 
         * inversion HeqLA_comp.
       + simpl in H0.
         inversion H0; subst.
         clear H0 HeqLA_comp.

         (* discard blocked job *)
         eapply (W1 W0 j f); eauto.
             
     - inversion HeqLA_comp.
  }
  
  1: {  (* lock requests can be satisfied *)
     destruct p; simpl. 
     remember (update_res_envM res_env j (tmm_SchedTime time_mod)
                            (map fst (missing_locks (JInf f)))) as URS_comp.
     destruct URS_comp.
     
     - destruct a; simpl.
       + remember (lp_protocol_post (model_lock_protocol M)
                            (map_update_lock_info job_env r0) j) as LPP_comp.
         destruct LPP_comp; simpl.
         * inversion HeqLA_comp; subst.
            
           remember (preempt_strongly_blocked
                 (updateE (map_update_lock_info job_env r0) j j1)
                  core_env r0) as PB_comp.
           destruct PB_comp; simpl.
           simpl in H0.

           {- (* check whther job can continue *)
              remember ((executing cluster_env a j &&
                        can_carry_on task_env
                           (updateE (map_update_lock_info job_env r0) j j1)
                                     cluster_env a l j)%bool) as EX_comp.
              destruct EX_comp; simpl in H0.

              {+ inversion H0; subst.
                 destruct f.
                 simpl in *.

                 (* job continues on same core *)
                 eapply (W2 _ j TInf JInf j1 _ a); eauto. 
              } 
              {+ (* tries assigning a core to the job *)
                 remember (base_core_assign_CO (model_task_pol M)
                                               (model_lock_protocol M)
                    task_env (updateE (map_update_lock_info job_env r0) j j1)
                    cluster_env a r0 l j) as BC_comp.
                 destruct BC_comp; simpl in H0.
                 {* destruct a0; simpl in H0.
                    {- inversion H0; subst.
                       destruct f.
                       simpl in *.
                       clear HeqLA_comp.

                       (* job scheduled on freshly selected core *)
                       eapply (W3 _ j TInf JInf); simpl; eauto.
                    }   
                    {- inversion H0; subst.

                       destruct f.
                       simpl in *.
                       clear HeqLA_comp.
                       
                       (* job discarded *)
                       eapply (W4 j TInf JInf); simpl; eauto.
                    }   
                 }
                 {- inversion H0. }
              }
           }

           {- remember (executing cluster_env core_env j) as EX_comp.
              destruct EX_comp; simpl in H0.

              {+ inversion H0. }
              {+ inversion H0. }
           }
         *  inversion HeqLA_comp.
       + inversion HeqLA_comp.
     - inversion HeqLA_comp.
 }      
Qed.


(******************************************************************)

Definition SwitchJobPre M sst1 l j : Prop := 
  is_not_strongly_blocked M sst1 j
  /\ (~ is_executing M sst1 j
      \/ (exists c, is_a_core_in_cluster M c l 
                 /\ is_executing_on_core M sst1 j c
                 /\ ~ is_runnable_on_core M sst1 j c)) 
  /\ exists c, is_a_core_in_cluster M c l
            /\ is_runnable_on_core M sst1 j c
            /\ (is_idle M sst1 c 
                \/ exists j0, HrPrior sst1 l j j0
                           /\ is_preemptible M sst1 j0
                           /\ is_executing_on_core M sst1 j0 c).

Definition ContinueJobPre M sst1 l j : Prop := 
  is_not_strongly_blocked M sst1 j
  /\ exists c, is_a_core_in_cluster M c l
             /\ is_runnable_on_core M sst1 j c
             /\ is_executing_on_core M sst1 j c.                         

Definition DiscardJobPre M sst1 l j : Prop :=
  ~ SwitchJobPre M sst1 l j /\ ~ ContinueJobPre M sst1 l j.

Definition SwitchJobPost M sst1 sst2 j : Prop :=
  exists c, 
  is_executing_on_core M sst2 j c
  /\ forall j1, j1 <> j -> (is_executing M sst2 j1
                             <->
                             (is_executing M sst1 j1 /\
                              ~ is_executing_on_core M sst1 j1 c /\ 
                              is_not_strongly_blocked M sst2 j1)).

Definition ContinueJobPost M sst1 sst2 : Prop :=
  forall j1, (is_executing M sst2 j1 
              <->
              (is_executing M sst1 j1 /\
               is_not_strongly_blocked M sst2 j1)).

Definition DiscardJobPost M sst1 sst2 : Prop :=
   forall j1, is_executing M sst2 j1
               <->
              is_executing M sst1 j1.  


(******************************************************************)

Definition LowCorrect M :
  SchedState M -> SchedState M -> cluster_id -> job_id -> Prop :=
  fun sst1 sst2 l j =>
  (SwitchJobPre M sst1 l j -> SwitchJobPost M sst1 sst2 j) /\
  (ContinueJobPre M sst1 l j -> ContinueJobPost M sst1 sst2) /\
  (DiscardJobPre M sst1 l j -> DiscardJobPost M sst1 sst2).
    

Lemma blocked_job_base_prop M sst j f : 
  Some f = findE (mkFEnv (task_env M sst) (job_env M sst)) j -> 
  OK (option REnv) None =
      update_res_envM (res_env M sst) j
                      (tmm_SchedTime (time_mod M sst))
                      (map fst (missing_locks (JInf f))) ->
   is_strongly_blocked M sst j.
Admitted.

Lemma blocked_job_Low M sst l :
   blocked_job_schema M (LowCorrect M) sst l. 
Proof.
  unfold blocked_job_schema, LowCorrect.
  unfold SwitchJobPre, ContinueJobPost, DiscardJobPre, DiscardJobPost,
         is_not_strongly_blocked.
  intros.
  split.
  intro.
  destruct H2.
  eapply blocked_job_base_prop in H1; eauto.
  unfold is_strongly_blocked in H1.
  destruct f.
  assert (findE (job_env M sst) j = Some JInf) as K0.
  admit.
  specialize (H1 JInf K0).
  specialize (H2 JInf K0).
  rewrite H1 in H2.
  congruence.

  split.
  intros.
  split; intros.
  split; auto.
  eapply H; auto.
  destruct H3; auto.

  intros.
  split; intros; auto.
Admitted.  
  
Lemma continue_job_Low M sst l :
   continue_job_schema M (LowCorrect M) sst l. 
Admitted.

Lemma switch_job_Low M sst l :
   switch_job_schema M (LowCorrect M) sst l. 
Admitted.
  
Lemma discard_job_Low M sst l :
   discard_job_schema M (LowCorrect M) sst l. 
Admitted.

Lemma LowCorrect_step M (K0: model_algorithm M = V2) sst1 l  
         (W0: forall j1, is_executing M sst1 j1 ->
                         is_not_strongly_blocked M sst1 j1)
         j sst2 :
    OK _ sst2 = buildSched_step_W M l j sst1 ->
    LowCorrect M sst1 sst2 l j.
Proof.
  eapply (gen_prop_build_step M (LowCorrect M)); eauto.
  eapply blocked_job_Low; eauto.
  eapply continue_job_Low; eauto.
  eapply switch_job_Low; eauto.
  eapply discard_job_Low; eauto.
Qed.     
  

(*******************************************************************)

Definition okst_job {M: Model} (l: cluster_id)
           (j1: job_id) (sst: SchedState M) : Prop :=
     forall c: core_id, is_a_core_in_cluster M c l -> 
                is_preemptible M sst j1 ->          
                is_executing_on_core M sst j1 c -> 
        forall j2: job_id,
        is_runnable_on_core M sst j2 c ->          
        is_not_strongly_blocked M sst j2 ->
        HEqPrior M sst l j2 j1 ->
        is_executing M sst j2.

Definition okst_prefix {M: Model} (l: cluster_id)
           (ls: list job_id) (sst: SchedState M) : Prop :=
  forall j1: job_id,
        inList ls j1 = true ->
        okst_job l j1 sst.     

Definition okst_prefixN {M: Model} (l: cluster_id) 
           (js: list job_id) (sst: SchedState M) (n: nat) : Prop :=
  forall j1: job_id,
        inList (firstn n js) j1 = true ->
        okst_job l j1 sst.     

Require Import FunctionalExtensionality.

Lemma okst_equiv {M: Model} (l: cluster_id) 
      (js: list job_id) (sst: SchedState M) (n: nat) : 
  let ls := firstn n js 
  in n <= length js -> 
     okst_prefix l ls sst = okst_prefixN l js sst n.
Proof.  
  induction n.
  intros.
  subst ls.
  simpl.
  unfold okst_prefix, okst_prefixN.

  assert (forall j1 : job_id, (inList [] j1 = true -> okst_job l j1 sst) =
             (inList (firstn 0 js) j1 = true -> okst_job l j1 sst))
         as w1.

  2: { eapply forall_extensionalityP; eauto. }
       
  intros.
  simpl; auto.

  simpl; intro.
  simpl in *.
  assert (n <= length js) as w1.
  admit.
  intros.
  destruct js.
  unfold okst_prefix, okst_prefixN.
  simpl; auto.
  
  specialize (IHn w1).

  eapply forall_extensionalityP; eauto.
Admitted.  
  

Lemma okst_equivE {M: Model} (l: cluster_id) 
      (js: list job_id) (sst: SchedState M) (n: nat) :
  forall (ls: list job_id), 
  ls = firstn n js ->
  n <= length js -> 
  okst_prefix l ls sst = okst_prefixN l js sst n.
Proof.
  intros.
  inversion H; subst.
  eapply okst_equiv; eauto.
Qed.  
  
(*******************************************************************)

Definition HighCorrect M :
  SchedState M -> SchedState M -> cluster_id -> job_id -> Prop :=
  fun sst1 sst2 l j => forall js n, 
      (*    js = map fst (job_env M sst1) -> *)
    ordered sst1 l js ->   
    Some j = nth_error js n -> 
    okst_prefixN l js sst1 n -> 
    okst_job l j sst2.


Lemma blocked_job_High M sst l :
  blocked_job_schema M (HighCorrect M) sst l.
Proof.
  unfold blocked_job_schema, HighCorrect.
  intros.
  unfold okst_prefixN in H4.
  unfold update_res_envM in H1.
  unfold okst_job.
  intros.
(* OK. H1 means j is blocked. Then by H it cannot be executing in sst.
   Then j2 need to be executing only if it is higher-priority than (er
   equal to) some job that is already higher-priority than j (by H2,
   as js is ordered), hence covered by H4.  *)
Admitted.

Lemma continue_job_High M sst l : continue_job_schema M (HighCorrect
                                                           M) sst l.
Proof.
  unfold continue_job_schema, HighCorrect.
  intros.
(* OK. by H4, cenv1 equals the original value less the freshly blocked
   jobs. The rest of the information update in H5 is not really
   relevant (bearing in mind that the pending jobs in sst2 are the
   same as in sst1). *)
Admitted.

Lemma switch_job_High M sst l : switch_job_schema M (HighCorrect M)
                                                  sst l.
  unfold switch_job_schema, HighCorrect.
  intros.  
(* OK. As the case above for cenv1. morever, by H7, in cenv2, j
   replaces a lower-priority job. *)
Admitted.
  
Lemma discard_job_High M sst l : discard_job_schema M (HighCorrect M)
                                                    sst l.
  unfold discard_job_schema, HighCorrect.
  intros.
(* OK. Similar to the bocked case, but here j not being scheduled is
   justified by H6. Previous hyps. are only needed for the args in H6. *)
Admitted.


Lemma HighCorrect_okst_step M (K0: model_algorithm M = V2) sst1 l
   (W0: forall j1, is_executing M sst1 j1 ->
                   is_not_strongly_blocked M sst1 j1) j sst2 : OK _ sst2 =
  buildSched_step_W M l j sst1 -> HighCorrect M sst1 sst2 l j.
Proof.
  eapply (gen_prop_build_step M (HighCorrect M)); eauto.
  eapply blocked_job_High; eauto.
  eapply continue_job_High; eauto.
  eapply switch_job_High; eauto.
  eapply discard_job_High; eauto.
Qed.

Lemma okst_step M (K0: model_algorithm M = V2) sst1 l js
   (W0: forall j1, is_executing M sst1 j1 ->
                   is_not_strongly_blocked M sst1 j1) j sst2 :
  OK (SchedState M) sst2 = buildSched_step_W M l j sst1 ->
  forall n,
    (*   js = map fst (job_env M sst1) -> *)
    ordered sst1 l js ->
    Some j = nth_error js n ->   
    okst_prefixN l js sst1 n ->
    okst_job l j sst2.
Proof.
  intros.
  eapply HighCorrect_okst_step; eauto.
Qed.


(******************************************************************)


Lemma split_okst_prefix M (sst: SchedState M) l js j :
  okst_prefix l js sst ->
  okst_job l j sst ->
  okst_prefix l (js ++ [j]) sst.
Proof.
  unfold okst_prefix.
  unfold okst_job.  
  intros.
  eapply inList_app_split_1 in H1.
  destruct H1.

  specialize (H j1 H1 c H2 H3 H4).
  eapply H; eauto.

  subst.
  eapply H0; eauto.
Qed.  

Lemma split_okst_prefix_rev M (sst: SchedState M) l js j :
  okst_prefix l (js ++ [j]) sst ->
  okst_prefix l js sst /\
  okst_job l j sst.
Proof.
  unfold okst_prefix.
  unfold okst_job.  
  intros.
  split.
  intros.
  eapply (H j1); eauto.
  eapply inList_app_left; auto.
  intros.
  eapply (H j); eauto.
  eapply inList_app_right; simpl.
  destruct (Nat.eq_dec j j); eauto.
Qed.

Lemma okst_preserve M (K0: model_algorithm M = V2) l j sst1 sst2 :
  OK (SchedState M) sst2 = buildSched_step_W M l j sst1 ->
  forall ls : list job_id,
    okst_prefix l ls sst1 ->
    okst_prefix l ls sst2.
Admitted.

Lemma okst_preserve_job M (K0: model_algorithm M = V2) l j sst1 sst2 :
  OK (SchedState M) sst2 = buildSched_step_W M l j sst1 ->
  forall j1 : job_id,
    okst_job l j1 sst1 ->
    okst_job l j1 sst2.
Admitted.

Lemma nsb_preserve M (K0: model_algorithm M = V2) l j sst1 sst2 :
  OK (SchedState M) sst2 = buildSched_step_W M l j sst1 ->
  forall ls : list job_id,
    (forall j1, is_executing M sst1 j1 ->
                is_not_strongly_blocked M sst1 j1) ->
    (forall j1, is_executing M sst2 j1 ->
                   is_not_strongly_blocked M sst2 j1).
Admitted.


(*******************************************************************)

Lemma split_okst_prefixN M (sst: SchedState M) l js n j :
  Some j = nth_error js n -> 
  okst_prefixN l js sst n ->
  okst_job l j sst ->
  okst_prefixN l js sst (S n).
Proof.
  intros.
  rewrite <- (okst_equivE l js sst n (firstn n js) eq_refl) in H0.
  rewrite <- (okst_equivE l js sst (S n) (firstn (S n) js) eq_refl).
  assert (firstn (S n) js = firstn n js ++ [j]) as w.
  admit.
  rewrite w.
  
  eapply split_okst_prefix; eauto.
  admit.
  admit.
Admitted.
  
Lemma split_okst_prefixN_rev M (sst: SchedState M) l js n j :
  Some j = nth_error js n -> 
  okst_prefixN l js sst (S n) ->
  okst_prefixN l js sst n /\
  okst_job l j sst.
Proof.
  intros.
  rewrite <- (okst_equivE l js sst n (firstn n js) eq_refl).
  rewrite <- (okst_equivE l js sst (S n) (firstn (S n) js) eq_refl) in H0.
  assert (firstn (S n) js = firstn n js ++ [j]) as w.
  admit.
  rewrite w in H0.
  
  eapply split_okst_prefix_rev; eauto.
  admit.
  admit.
Admitted.

Lemma okst_preserveN M (K0: model_algorithm M = V2) l ls j sst1 sst2 :
  OK (SchedState M) sst2 = buildSched_step_W M l j sst1 ->
  forall n,
    Some j = nth_error ls n ->       
    okst_prefixN l ls sst1 n ->
    okst_prefixN l ls sst2 n.
Admitted.


(* MAIN *)
Lemma okst_prefixN_step M (K0: model_algorithm M = V2) sst1 l
   (W0: forall j1, is_executing M sst1 j1 ->
                   is_not_strongly_blocked M sst1 j1) js j sst2 :
  OK (SchedState M) sst2 = buildSched_step_W M l j sst1 ->
  forall n,
    (*    js = map fst (job_env M sst1) -> *)
    ordered sst1 l js ->
    Some j = nth_error js n ->   
    okst_prefixN l js sst1 n ->
    okst_prefixN l js sst2 (S n).
Proof.
  intros.
  eapply split_okst_prefixN; eauto.
  eapply okst_preserveN; eauto.
  eapply okst_step; eauto.
Qed.  


Lemma okst_prefixN_full M (K0: model_algorithm M = V2) sst1 l
   (W0: forall j1, is_executing M sst1 j1 ->
                   is_not_strongly_blocked M sst1 j1) js rs sst2 :
  OK (SchedState M) sst2 = buildSched_rec_W M l rs sst1 ->
  ordered sst1 l js ->
  forall ls n,
    ls = firstn n js ->
    js = ls ++ rs -> 
    okst_prefixN l js sst1 n ->
    okst_prefixN l js sst2 (length js).
Admitted.

(*
Lemma okst_prefix_full M (K0: model_algorithm M = V2) sst1 l
   (W0: forall j1, is_executing M sst1 j1 ->
                   is_not_strongly_blocked M sst1 j1) rs sst2 :
  OK (SchedState M) sst2 = buildSched_rec_W M l rs sst1 ->
  forall ls : list job_id,
    okst_prefix l ls sst1 ->
    okst_prefix l (ls ++ rs) sst2.
Admitted.
*)

Require Import Coq.Program.Equality.


Lemma okst_prefix_main M (K0: model_algorithm M = V2) sst1 l
  (W0: forall j1, is_executing M sst1 j1 ->
                   is_not_strongly_blocked M sst1 j1) ls 
  (W1: ordered sst1 l ls) sst2
  :
  OK (SchedState M) sst2 = buildSched_rec_W M l ls sst1 ->
  okst_prefix l ls sst2.
Proof.
  intros.
  rewrite (okst_equivE l ls sst2 (length ls)); eauto.

  2: { admit. }

  remember (length ls) as n.

(*  unfold okst_prefixN. *)
  intros.

  revert W1 Heqn sst2 H.
  revert ls.
  induction n; simpl; intros.

  unfold okst_prefixN; intros. 
  assert (ls = nil) as w0.
  admit.
  inversion w0; subst.
  simpl in H0.
  congruence.

  assert (ordered sst1 l (firstn n ls)) as Y7.
  admit.
  
  specialize (IHn (firstn n ls) Y7).

  assert (n = length (firstn n ls)) as Y0.
  admit.

  specialize (IHn Y0).
  
  assert (exists j1 ls1, ls = ls1 ++ [j1]) as Y1.
  admit.
  destruct Y1 as [j2 Y1].
  destruct Y1 as [ls2 Y1].

  destruct ls.
  simpl in Heqn.
  congruence.

  rewrite Y1 in IHn.
  rewrite Y1 in H.
  rewrite Y1.
  
  simpl in Heqn.

  assert (ls2 = firstn n (ls2 ++ [j2])) as Y2.
  admit.

  assert (n = length ls2) as Y4.
  admit.  
  
  assert (firstn n (ls2 ++ [j2]) = ls2) as Y3.
  admit.

  rewrite Y3 in IHn.

  assert (buildSched_rec_W M l (ls2 ++ [j2]) sst1 =
     Bind (buildSched_rec_W M l ls2 sst1) (buildSched_step_W M l j2)) as K5.
  admit.
  rewrite K5 in H.
  simpl in H.

  remember (buildSched_rec_W M l ls2 sst1) as W6.
  destruct W6 as [sst3 | ].
  2: { simpl in H. inversion H. }
  simpl in H.
    
  specialize (IHn sst3 eq_refl).

  eapply (okst_prefixN_step M K0 sst3); eauto.
  
  (* eapply nsb_preserve; eauto. *)
  admit.
  rewrite <- Y1; auto.
  admit.
  admit.
  unfold okst_prefixN.
  rewrite <- Y2.
  unfold okst_prefixN in IHn.

  assert (firstn n ls2 = ls2) as Y5.
  admit.
  rewrite Y5 in IHn.
  auto.
Admitted.  
  

Lemma gen_sched_correct M (K0: model_algorithm M = V2)
      sst1 sst2 :
  OK (unit * SchedState M) (tt, sst2) = SM_gen_schedule M sst1 ->
  SST_correct M sst2.
Admitted.


(*******************************************************************)
(****************************************************************)

Lemma okst_prefix_lemma_Wrong M (K0: model_algorithm M = V2) sst1 l
   (W0: forall j1, is_executing M sst1 j1 ->
                   is_not_strongly_blocked M sst1 j1) ls
   (W1: ordered sst1 l ls) sst2 :
(*   (W0: forall j1, is_executing M sst1 j1 ->
                   is_not_strongly_blocked M sst1 j1) ls sst2 : *)
  OK (SchedState M) sst2 = buildSched_rec_W M l ls sst1 ->
  okst_prefix l ls sst2.
Proof.
  intros.
  revert H.
  revert sst2.
  revert W1.
  revert W0.
  revert sst1.
  induction ls.
  unfold okst_prefix.
  simpl; intros.
  congruence.

  simpl.
  unfold okst_prefix.
  intros.
  
  remember (buildSched_step_W M l a sst1) as w2.
  destruct w2 as [sst3 | ].

  2: { simpl in H. destruct sst1. inversion H. }

  specialize (IHls sst3).
  assert (ordered sst3 l ls) as W2.
  admit.
  assert (forall j1 : job_id,
        is_executing M sst3 j1 -> is_not_strongly_blocked M sst3 j1) as W3.
  admit.
  
  specialize (IHls W3 W2 sst2).
  simpl in H.
  remember sst1 as sst0.
  destruct sst1.
  rewrite Heqsst0 in H.

  assert (inList ls j1 = true \/ j1 = a) as W4.
  admit.
  destruct W4.
  
  eapply IHls; eauto.

  inversion H1; subst.
  clear H2.

  remember ({|
             task_env := task_env;
             job_env := job_env;
             core_env := core_env;
             res_env := res_env;
             cluster_env := cluster_env;
             time_mod := time_mod |}) as sst1.
  clear H0.
  unfold okst_job.
  intros.

(** This fails, because only at the top level we can guarantee that j2
    is in ls. In general, ls is only a suffix. So, using again the
    induction hypothesis or assuming j2 = a won't suffice. *)  
Admitted. 


(*

Inductive TT : nat -> Type := CC : forall n, list (TT n) -> (TT (S n)).

Fixpoint size n (ls: list (TT n)) : nat :=
  match ls with
  | nil => 0
  | x :: xs => let z := match n with
                        | 0 => 0
                        | S m => match x with
                                 | CC m ys => size m ys
                                 end
                        end
  in 1 + size n xs + z end.                        

Inductive TT := CC : list TT -> TT.

Fixpoint size (ls: list TT) (n: nat) : nat :=
  match ls with
  | nil => 0
  | x :: xs => let z := match n with
               | 0 => 0
               | S m => match x with
                        | CC ys => size ys m
                        end
               end           
  in 1 + size xs n + z
  end.  

Fixpoint size1 :=

*)





