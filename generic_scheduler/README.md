# GCS: Generic Concurrent Scheduling Model

Compiled with Coq 8.11.2. MathComp 1.10.0 used for Prosa (2020 version). 

utils_BaseAux: generic auxiliary functions.

utils_EnvAux: environments

utils_DecEqAux: decidable equality

utils_MonadAux: monads

utils_Compare: quicksort ordering algorithm

input_AttivalData: events

model_DataStruct: scheduler state

model_Policies: policies and scheduling model

lib_DataLib, lib_SchedAuxLib: functions to manage the scheduling data

lang_SchedLib: state update functions (actions)

lang_FuncSpec: scheduling algorithm

output_Traces: trace model

output_ProsaInterface: interface with Prosa 

spec_Soundness: specification of scheduler soundness

proof_SoundnessProof: soundness-related proofs

