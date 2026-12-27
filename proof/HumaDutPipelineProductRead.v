From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.

#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutPipelineIqRead HumaDutNpcDeepLdIqBusyWindow.
Module PipelineProductRead.
Definition requested := NpcDeepLdIqBusyWindow.requested.
Definition inputs := PipelineIqRead.inputs.
Definition available := PipelineIqRead.available.
Definition operands := PipelineIqRead.operands.
Definition received := PipelineIqRead.received.
Definition wake := NpcDeepLdIqBusyWindow.wake.
Definition reduce := PipelineIqRead.reduce.
Definition issued := PipelineIqRead.issued.
End PipelineProductRead.
