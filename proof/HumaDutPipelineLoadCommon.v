From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutFrontRetired HumaDutFrontTranslation HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutIrqWinner.

From Huma Require Import HumaDutNormalBank HumaDutPipelineLoadReport HumaDutCsrPathExact.
From Huma Require Import HumaDutPipelineLoadCsr HumaDutPipelineLoadPayload HumaDutPipelineLoadWrite
 HumaDutChecker HumaDutWalkNextMode HumaDutRefinement.
From Huma Require Import HumaDutPipelineLoadChecker HumaDutPipelineMemoryChecker HumaDutPipelineDirect HumaDutPipelineWalk
 HumaDutKnownMismatch HumaDutFaultData HumaDutStqStaMode.
Module PipelineLoadCommon.

Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Hypothesis D:PipelineDirect.direct old.
Hypothesis M:StqStaMode.direct old=true.
Hypothesis A:FaultData.aligned st.
Hypothesis Z:~KnownMismatch.seip env s j i.

Lemma ports n:(n<71 /\ n<>19 /\ n<>20)%nat ->
 ((69<=n)%nat -> bitSlice x 7 12=0) -> PhysicalEvent.passes st n.
Proof.
 intros B G. destruct (proj2 (PipelineMemoryChecker.direct_ready env s j D M) (conj A Z)) as [R C].
 refine (PipelineLoadChecker.port _ _ _ _ L E N F I K n (proj1 B) R (fun _=>C) _ ltac:(lia) _).
 - intro H. destruct D as [Y|Y].
   + exact (PipelineWalk.bypass _ _ _ _ L E N Y).
   + exact (PipelineWalk.machine _ _ _ _ L E N Y (fun _=>M)).
 - intros H NZ. exact (False_rect _ (NZ (G H))).
Qed.
Theorem direct:forall n,(n<71 /\ n<>19 /\ n<>20 /\ n<>69 /\ n<>70)%nat ->
 PhysicalEvent.passes st n.
Proof. intros n B. apply ports;lia. Qed.
Theorem zero:bitSlice x 7 12=0 ->
 forall n,(n<71 /\ n<>19 /\ n<>20)%nat -> PhysicalEvent.passes st n.
Proof. intros Y n B. exact (ports n B (fun _=>Y)). Qed.
End Report.
End PipelineLoadCommon.
