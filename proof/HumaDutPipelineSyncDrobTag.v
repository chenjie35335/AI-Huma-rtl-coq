From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.

From Huma Require Import HumaDutExLoadPort HumaDutCapture HumaDutLdOwnerRead
 HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuPairs.
Import Select NpcDeepLdIqLsuStage.
From Huma Require Import HumaDutPipelineEpochArray HumaDutPipelineEpochAccess.
From Huma Require Import HumaDutPipelineEpoch HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutNpcDeepStaTlbPins HumaDutStqWrite.
From Huma Require Import HumaDutNpcDeepStaTlbLdArray.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutNpcDeepLdSample HumaDutWbRobRetained.
Import WbRobRetained.
From Huma Require Import HumaDutStqWrite HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory.
Import NpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdWindow HumaDutStqFastTypeQPlain.
Import NpcDeepLdWindow NpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepLdIqUnique.

From Huma Require Import HumaDutNpcDeepLdIqGuard.
Import StqWrite LdOwnerHistory NpcDeepLdIqGuard.

From Huma Require Import HumaDutWbRobNonzero.

Import WbRobRetained NpcDeepLdWindow.

From Huma Require Import HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqRelease
 HumaDutNpcDeepLdIqReturn HumaDutPipelineJoint HumaDutPipelineCoverage HumaDutLdOwnerHistory.
From Huma Require Import HumaDutExLoadLast HumaDutExLoadResolve.

From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadOrigin HumaDutExLoadObserver.

From Huma Require Import HumaDutPipelineLoadAgDecode HumaDutPipelineLoadAgLatch HumaDutPipelineAgPacket
 HumaDutPipelineLoadPaAccept HumaDutCsrPathFlow HumaDutCsrPathIqRs1 HumaDutExLoadAgIssue
 HumaDutNpcDeepLdIqLsuPort HumaDutNpcDeepLdAg HumaDutExLoadAgHistory HumaDutExLoadAgFinal HumaDutNpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdIqAgAge HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepSrcFlow.
From Huma Require Import HumaDutLdOwnerRead HumaDutWbRobGeneration HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutLdOwnerUpdate HumaDutWbRobEdge.
From Huma Require Import HumaDutPipelineDrobLd HumaDutNpcDeepStaTlbLdLive HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbPins HumaDutNpcDeepLdIqLsuFault HumaDutLdOwnerHistory HumaDutNpcDeepLdIqLsuBack.

From Huma Require Import HumaDutPipelineDrobFlag HumaDutPipelineLoadGeneration HumaDutNpcDeepStaTlbLdLive
 HumaDutNpcDeepStaTlbLdGate HumaDutPipelineRobGeneration HumaDutPipelineDrobLdAge.
From Huma Require Import HumaDutLdOwnerOrigin HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutPipelineSyncOpcode HumaDutPipelineSyncFetch HumaDutPipelineTrapStepRecords
 HumaDutStqProtocol HumaDutCsrIrq HumaDutPipelineAccess HumaDutPipelineSv32Store HumaDutPipelineSv32Load.
From Huma Require Import HumaDutWbRobGeneration HumaDutPipelineSyncClass HumaDutPipelineSyncDrive
 HumaDutPipelineTrapStepPulse HumaDutPipelineSyncSideRob HumaDutRobDonePhysical HumaDutStqFastTypeQOrigin.
From Huma Require Import HumaDutNpcDeepLoadTlbClass HumaDutPipelineDrobStaFlag HumaDutStqFastTypeQOpClass HumaDutNpcDeepStaTlbCompete.
From Huma Require Import HumaDutWbRobEnqueue HumaDutPriority HumaDutSlots HumaDutStqFastTypeQNoA.
Module PipelineSyncDrobTag.
Import ExLoadPort NpcDeepStaTlbLdArray.
Import NpcDeepLdWindow WbRobRetained.
Lemma load_span init env s j n t m k l :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat -> (14<=l<18)%nat ->
 NpcDeepStaTlbLdGate.sent (fst(s k)) l ->
 pick (fst(s k)) 7 (NpcDeepStaTlbPins.rob (lane l))=Z.of_nat n ->
 let q:=row (fst(s k)) l in
 0<=q<64 /\ LdOwnerRead.index (fst(s k)) q=Z.of_nat n /\ span s q k (S t).
Proof.
 intros L B O T I V Id.
 pose proof (prefix _ _ _ _ (S k) L ltac:(lia)) as P.
 destruct (NpcDeepStaTlbLdLive.active _ _ _ _ _ P ltac:(intros a b C;apply B;lia) ltac:(lia) I V) as (Q&Wr&G).
 set (q:=row (fst(s k)) l) in *.
 assert (E:LdOwnerRead.index (fst(s k)) q=Z.of_nat n) by congruence.
 assert (Live:present s q k=true).
 { change (negb (NpcDeepLdKeep.state (fst(s k)) q=?0)=true). destruct G as [->| ->];reflexivity. }
 assert (Span:span s q k (S t)).
 {

 assert (Iso:NpcDeepLdIqUnique.isolated s j).
 { apply (NpcDeepLdIqActiveAge.reduce _ _ _ _ L B). apply NpcDeepLdIqRelease.reduce.
   exact (proj2 (NpcDeepLdIqReturn.maintained _ _ _ _ L B
     (PipelineJoint.sufficient _ _ _ _ L B (proj1 (PipelineCoverage.combined _ _ _ _ L B))))). }
 pose proof (NpcDeepLdIqActiveAge.maintained _ _ _ _ _ L B Iso Q) as Active.
 destruct (generation _ _ _ _ q k n L ltac:(lia) Q Active Live E) as (r&W&Live0&U).
 pose proof (proj2 (allocation _ _ _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia)) Q W E)) as Alloc.
 destruct (proj1 (proj1 (WbRobGeneration.packet _ _ _ _ _ _ _ L O))) as [_ [A R]].
 unfold WbRobOwner.allocated in A. pose proof (proj1 W) as V0.
 destruct (Nat.lt_trichotomy r (S t)) as [D|[->|D]];[|exact W|].
 - rewrite (U (S t) ltac:(lia)) in A. discriminate A.
 - rewrite (R r ltac:(lia)) in Alloc. discriminate Alloc.
 }
 exact (conj Q (conj E Span)).
Qed.
Theorem load init env s j k l n t m:
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) (fst(s j)) (Slots.slot (env(S j))) ->
 StqFastTypeQNoA.rv32im s j ->
 CsrIrq.synchronous (fst(s j))=true -> PipelineTrapStepRecords.page s j ->
 n=RobPhysical.index (fst(s j)) (Slots.slot (env(S j))) ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat ->
 (14<=l<18)%nat -> NpcDeepStaTlbLdGate.sent (fst(s k)) l ->
 pick (fst(s k)) 7 (NpcDeepStaTlbPins.rob (lane l))=Z.of_nat n ->
 word (fst(s j)) 89888=32.
Proof.
 intros L E N Y Pg Eq O K I V Id.
 destruct Pg as [G|G];[|exact G].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as A.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) P ltac:(lia))) as [d D].
 destruct (load_span _ _ _ _ _ _ _ _ _ P A O K I V Id) as (Q&X&W).
 destruct (NpcDeepLoadTlbClass.owned _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k P ltac:(lia))
   Q (NpcDeepLdWindow.recent _ _ _ _ W) X) as (r&T&Ty).
 rewrite (WbRobEnqueue.same _ _ _ _ _ D T (proj2 O)) in Ty.
 pose proof (PipelineSyncOpcode.faults _ _ _ _ _ _ _ false P A O ltac:(cbv iota;lia)) as H.
 rewrite Eq,(PipelineTrapStepPulse.first _ _ _ _ L E Y) in H.
 exact (False_rect _ (PipelineSyncSideRob.excluded false _ _ _ _ P ltac:(lia) H G)).
Qed.
Theorem store init env s j k l n t m:
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) (fst(s j)) (Slots.slot (env(S j))) ->
 StqFastTypeQNoA.rv32im s j ->
 CsrIrq.synchronous (fst(s j))=true -> PipelineTrapStepRecords.page s j ->
 n=RobPhysical.index (fst(s j)) (Slots.slot (env(S j))) ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat ->
 (l<3)%nat -> NpcDeepStaTlbCompete.request (fst(s k)) l ->
 pick (fst(s k)) 7 (NpcDeepStaTlbPins.rob (NpcDeepStaTlbOwner.lane_at l))=Z.of_nat n ->
 word (fst(s j)) 89888=16.
Proof.
 intros L E N Y Pg Eq O K I V Id.
 destruct Pg as [G|G];[exact G|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as A.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) P ltac:(lia))) as [d D].
 destruct (PipelineDrobStaFlag.writer _ _ _ _ _ _ _ _ _ P A O K I V Id) as (_&(Active&F&_)&_).
 pose proof (A (S t) m ltac:(lia) Active F) as W.
 rewrite (StqFastTypeQOpClass.request _ _ _ D Active),orb_true_iff,andb_true_iff,!Z.eqb_eq in F.
 pose proof (PipelineSyncOpcode.faults _ _ _ _ _ _ _ true P A O ltac:(cbv iota;lia)) as H.
 rewrite Eq,(PipelineTrapStepPulse.first _ _ _ _ L E Y) in H.
 exact (False_rect _ (PipelineSyncSideRob.excluded true _ _ _ _ P ltac:(lia) H G)).
Qed.
End PipelineSyncDrobTag.
