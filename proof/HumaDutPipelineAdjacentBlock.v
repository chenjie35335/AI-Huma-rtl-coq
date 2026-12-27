From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutContNextSame HumaDutMatchSource HumaDutMatchFront
 HumaDutMatchFtqRead HumaDutPclenShared HumaDutMatchDiagJoint HumaDutMatchDiagVa
 HumaDutMatchDiagField HumaDutMatchDiagTrace HumaDutMatchDiagAll HumaDutStq HumaDutEnvironment.
From Huma Require Import HumaDutPipelineExtend HumaDutPipelineLanes
 HumaDutStqFastTypeQNoA HumaDutContAdjacent HumaDutFrontRetired HumaDutFrontPacket
 HumaDutFrontOrigin HumaDutFrontSweep HumaDutMatchFtqEdge HumaDutMatchDiag.
From Huma Require Import HumaDutPipelineAdjacent HumaDutPipelineAdjacentControl
 HumaDutPipelineAdjacentPredict HumaDutNpcDeepRecord HumaDutNpcNextOrigin HumaDutNpcNextBru
 HumaDutRobDoneGrant HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineAdjacentResolution HumaDutPipelineAdjacentSpan
 HumaDutPipelineAdjacentCursor.
From Huma Require Import HumaDutPipelineAdjacentPacket HumaDutPipelineAdjacentDirection
 HumaDutPipelineFrontDirection HumaDutPipelineAdjacentRank HumaDutNpcDeepJalWriteHistory
 HumaDutNpcDeepJalRead HumaDutMatchFtqOrigin.
Module PipelineAdjacentBlock.
Import MatchFtqRead PipelineAdjacentPredict PipelineAdjacentResolution.
Section Block.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Variable i:nat.
Hypothesis I:(i<7)%nat.
Hypothesis R:rst st=true.
Hypothesis A:active st (S i)=true.
Lemma earlier:ftq st i=ftq st (S i) -> NpcDeepJalRead.dir st (ftq st i) (lane st i)=false.
Proof.
 intro F.
 destruct (PipelineAdjacentSpan.pair _ _ _ _ i L N I R A F) as (a&m&b&n&U&V&B&C&D).
 destruct (PipelineAdjacentRank.pair _ _ _ _ _ _ _ _ _ L U V F B C D) as (h&H&X&[I' J]&_&Y&_).
 destruct (FrontPacket.origin init env s j (ftq (MatchFront.cycle s j) i) L (ex_intro _ h (conj H (proj1 (proj2 X)))))
    as (r&k&t&p&P).
 assert (r=h).
 { pose proof (proj1 (proj2 (proj2 (proj2 P)))) as Z.
   destruct X as (T&W&M). destruct Z as (T'&W'&M').
   destruct (Nat.lt_trichotomy r h) as [O|[O|O]];auto.
   - rewrite (M' h ltac:(lia)) in W. discriminate.
   - rewrite (M r ltac:(lia)) in W'. discriminate. }
 subst r.
 destruct (Stq.on_trace _ _ _ _ L) as (d&G&Z).
 destruct (MatchFtqRead.read d st i G Z ltac:(lia)) as (Q&M&_).
 pose proof (proj1 (NpcDeepJalWriteHistory.latest _ _ _ _ _ _ _ L Q M X)) as W. fold st in W. rewrite W.
 pose proof (PipelineAdjacentPacket.lanes _ _ _ _ L N i I R A F) as E.
 change (lane st (S i)=lane st i+1) in E.
 change (Z.to_nat (lane st (S i))<8)%nat in J.
 replace (lane st i) with (Z.of_nat (Z.to_nat (lane st i))) by lia.
 apply (PipelineFrontDirection.earlier _ _ _ _ _ _ _ _ _ (Z.to_nat (lane st i)) L ltac:(lia) P).
 replace (S (Z.to_nat (lane st i))) with (Z.to_nat (lane st (S i))) by lia. exact Y.
Qed.
Lemma interior k l : Npc.ctl st i=true -> NpcDeepRecord.source s j st i (S k) l ->
 ftq st i=ftq st (S i) -> taken (fst(s(S k))) l=true -> miss (fst(s(S k))) l=true.
Proof.
 intros C O F T.
 destruct (PipelineAdjacentDirection.resolved _ _ _ _ _ L N I R A C) as (u&v&_&U&_&B&D&_).
 unfold NpcDeepRecord.source in O,U. unfold st in O. rewrite O in U. injection U as <- <-.
 change (predicted (fst(s(S k))) l=NpcDeepJalRead.dir st (ftq st i) (lane st i)) in D.
 rewrite (earlier F) in D. destruct (miss (fst(s(S k))) l) eqn:M;auto. specialize (B eq_refl). congruence.
Qed.
End Block.
End PipelineAdjacentBlock.
