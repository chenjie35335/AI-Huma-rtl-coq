From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutPriority HumaDutGprOrigin HumaDutStqFastTypeQNoA.
From coqutil.Z Require Import BitOps.

#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.

From Huma Require Import HumaDutStqFastTypeQBHeldRelay.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutNpcDeepLdIqReplay HumaDutArithmetic HumaDutStqFastTypeQNoA
 HumaDutSlots.

From Huma Require Import HumaDutLdEnable HumaDutPipelineRegisterGrant.

From Huma Require Import HumaDutPipelineRegisterGrant HumaDutNpcDeepLdIqWakeWindow.
From Huma Require Import HumaDutPipelineProductRead.
Module PipelineRegisterWide.
Import PipelineRegisterGrant NpcDeepLdIqWakeWindow.

Theorem reduce init env s k i :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k -> LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 x mod 128=51 -> inputs s k i x -> PipelineRegisterGrant.available s k i x.
Proof. exact (PipelineProductRead.reduce StqFastTypeQBHeldRelay.prior (fun _ _ _ _ _ X=>proj1 X) init env s k i). Qed.
Theorem issued init env s k :
 DutTrace.legal init env s (S k) ->
 let i:=Slots.slot (env(S k)) in
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k -> Arithmetic.normal env s k i ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 x mod 128=51 -> available s k i x -> NpcDeepLdIqReplay.issued s k i.
Proof. exact (PipelineProductRead.issued StqFastTypeQBHeldRelay.prior (fun _ _ _ _ _ X=>proj1 X) init env s k). Qed.
End PipelineRegisterWide.
