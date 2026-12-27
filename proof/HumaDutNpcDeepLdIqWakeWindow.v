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

From Huma Require Import HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutLdEnable HumaDutPipelineRegisterGrant.
From Huma Require Import HumaDutPipelineRegisterWindow.
From Huma Require Import HumaDutPipelineIqRead.
Module NpcDeepLdIqWakeWindow.

Definition inputs := PipelineIqRead.inputs StqFastTypeQBHeldRelay.prior.
Lemma immediate s k i x : PipelineRegisterWindow.inputs s k i x -> inputs s k i x.
Proof.
 intros D t m A p P Cl u U En Y q Q G b v V.
 destruct (D t m A p P Cl u U En Y q Q G b V) as [N [W Z]].
 exact (conj N (conj W (or_introl Z))).
Qed.

Theorem reduce init env s k i c :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k -> LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 ExAlu.encoding x c -> inputs s k i x -> PipelineRegisterGrant.available s k i x.
Proof.
 intros L E R X x O. exact (PipelineIqRead.reduce StqFastTypeQBHeldRelay.prior
   (fun _ _ _ _ _ H=>proj1 H) init env s k i L E R X (proj1 O)).
Qed.
End NpcDeepLdIqWakeWindow.
