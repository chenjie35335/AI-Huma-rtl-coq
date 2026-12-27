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

From Huma Require Import HumaDutPipelineLoadBoundary HumaDutPipelineLoadChecker
 HumaDutPipelineConsumer HumaDutPipelineWalkContract HumaDutPipelineZicsrWalk
 HumaDutPipelinePulseLoad HumaDutPipelinePulseRetire HumaDutPipelineLoadWindow
 HumaDutPipelineGprReverse HumaDutGprData HumaDutWalkTrace
 HumaDutOrdinaryEntry HumaDutLdEnable HumaDutCsrIrq HumaDutEdgeRetire.
From Huma Require Import HumaDutPipelineLoadAddress HumaDutGprCommit HumaDutGprPositive.
Module PipelineLoadWriteExact.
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
Lemma exact:PipelineLoadReport.safe env s j ->
 (GprData.needs s j i <-> PipelineLoadWrite.value env s j).
Proof.
 intro S0.
 destruct (PipelineLoadAddress.address _ _ _ _ L E N F I K S0) as [B R].
 pose proof (eq_trans B (eq_sym R)) as D.
 pose proof (GprCommit.equivalent _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)) as Y.
 rewrite <-(PipelineLoadWrite.commit _ _ _ _ L E N F I K S0),Y.
 split;[intro V|intros (_&_&V);exact V].
 exact (conj (GprPositive.needs _ _ _ _ D) (conj (GprPositive.needs _ _ _ _ D) V)).
Qed.
End Report.
End PipelineLoadWriteExact.
