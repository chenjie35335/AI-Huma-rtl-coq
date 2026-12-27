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
From Huma Require Import HumaDutGprOrigin HumaDutExAlu.

From Huma Require Import HumaDutNpcDeepLdIqReplay HumaDutArithmetic HumaDutStqFastTypeQNoA
 HumaDutSlots.
From Huma Require Import HumaDutPipelineIqRead.
Module PipelineRegisterGrant.

Definition available := PipelineIqRead.available StqFastTypeQBHeldRelay.prior.
Theorem issued init env s k c :
 DutTrace.legal init env s (S k) ->
 let i:=Slots.slot (env(S k)) in
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k -> Arithmetic.normal env s k i ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 ExAlu.encoding x c -> available s k i x -> NpcDeepLdIqReplay.issued s k i.
Proof.
 intros L i E R C x O.
 exact (PipelineIqRead.issued StqFastTypeQBHeldRelay.prior (fun _ _ _ _ _ X=>proj1 X)
   init env s k L E R C (proj1 O)).
Qed.
End PipelineRegisterGrant.
