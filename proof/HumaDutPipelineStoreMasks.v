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
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots HumaDutCapture.
Import Frame Bus Capture.
From Huma Require Import HumaDutPriority HumaDutEdge HumaDutEdgeRetire.

From Huma Require Import HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadHistory.
From Huma Require Import HumaDutFetchLine.

From Huma Require Import HumaDutStq HumaDutGprOrigin HumaDutStqProtocol HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutStqTrace HumaDutSqNextPermit HumaDutSqNormal
 HumaDutUpstream HumaDutSlotsBank2 HumaDutCapture2.

From Huma Require Import HumaDutPipelineFetchReport HumaDutPipelineWidth HumaDutFrontRetired
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutIrqWinner HumaDutOrdinaryEntry
 HumaDutFaultData.
From Huma Require Import HumaDutPipelineStorePorts HumaDutNpcDeepTagUnited
 HumaDutStqFastTypeQBSingleChecker HumaDutSqGates HumaDutSqPrefix HumaDutStq HumaDutSqNextPermit.
Module PipelineStoreMasks.
Import StqProtocol.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Hypothesis V:PipelineFetchReport.accepts old i=true.
Hypothesis A:FaultData.aligned st.
Hypothesis D:FaultData.permitted st=true.
Lemma raw : LoadFetch.raw st i=x.
Proof.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J.
 unfold st,i. rewrite (FetchLine.previous _ _ _ _ _ L J),
   (Sequential.instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) J).
 exact (eq_sym (proj2 (PipelineWidth.instruction _ _ _ _ L N E))).
Qed.
Lemma accepted : fires st i=true.
Proof.
 pose proof (Upstream.store_fire _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)
  (PipelineStorePorts.arbitration _ _ _ _ L E N F I K V A D)) as R.
 fold old st i in R. rewrite R. unfold raw_key. rewrite raw,K. unfold old. rewrite (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)).
 reflexivity.
Qed.
Theorem masks : StqFastTypeQBSingleChecker.masks old st i.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as U.
 exact (proj2 (StqFastTypeQBSingleChecker.field _ _ _ _ L U (FrontRetired.pending _ _ _ _ P U)
   E (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) (proj1 (PipelineWidth.instruction _ _ _ _ L N E))) accepted).
Qed.
Theorem enable : DutTrace.signal st 103987 1 1.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J. fold i in J.
 destruct (PipelineStorePorts.decoded _ _ _ _ L E N F I K) as [Y Ty]. fold old i x in Y,Ty.
 pose proof (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) as T.
 assert (S0:stores (LoadHistory.key (MatchReplay.dispatched s j i))=true) by now rewrite Y.
 pose proof (NpcDeepTagUnited.ordinary _ _ _ _ _ L E T S0 N
      (FrontRetired.pending _ _ _ _ P (StqFastTypeQNoA.plain _ _ _ _ P N))) as U.
 destruct (proj1 (SqNextPermit.on_trace _ _ _ _ _ P J) U) as (B & Q & M).
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 assert (G:SqNormal.decode_ok old st i).
 { unfold SqNormal.decode_ok,raw_key. rewrite raw,K,Ty. split;[reflexivity|discriminate]. }
 pose proof (SqNormal.decoded old st i (proj2 (proj2 E)) G) as W.
 unfold raw_key in W. rewrite raw,K in W.
 change (SqGates.before old (S i)=true) in B. rewrite SqPrefix.group,W in B.
 cbn [negb orb] in B. apply andb_true_iff in B as [O Z].
 pose proof (proj2 (Priority.capture _ _ _ _ L _ _ st_en_checked st_en_ff)) as En.
 change (DutTrace.signal st 103987 1 (prior old i st_en st_en_in)) in En.
 destruct (StqTrace.on_trace _ _ _ _ i P J) as (_ & X & _).
 pose proof (StqProtocol.decoded _ _ _ _ _ P J) as Y0.
 fold old i in X,Y0,Q,M. rewrite X,Y0 in En.
 unfold committing,Stq.flush,flag in En. rewrite W,F in En.
 unfold permitted in En. rewrite (SqPrefix.ready_eq d old H i J),Q,
  (andb_comm (SqGates.aligned old i)),Z,O in En.
 destruct M as [M|M];rewrite M in En;[exact En|rewrite orb_true_r in En;exact En].
Qed.
End Report.
End PipelineStoreMasks.
