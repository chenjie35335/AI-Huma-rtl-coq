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
From Huma Require Import HumaDutPipelineL1Unique HumaDutPipelineLoadPaMode HumaDutNpcDeepLdIqLsuTlMux
 HumaDutPipelineLoadPaSource HumaDutPipelineLoadPaAccept HumaDutPipelineLoadPaVa HumaDutPipelineLoadPaRead HumaDutPipelineLoadPaForward
 HumaDutPipelineAgUnique HumaDutNpcDeepLdIqRpUnique HumaDutPipelineRpUnique HumaDutNpcDeepLdIqRpResident
 HumaDutNpcDeepStaTlbLdGate HumaDutPipelineLoadAgOwner HumaDutExLoadAgUpdate HumaDutNpcDeepLdAg HumaDutExLoadMux.
From Huma Require Import HumaDutPipelineDiagLoadReq HumaDutPipelineDiagLoadPins HumaDutPipelineDiagLoadRead
 HumaDutPipelineLoadPfFlags HumaDutPipelineLoadPfPort HumaDutWbRobLanes HumaDutPipelineDrobLdAge HumaDutNpcDeepLdIqClash
 HumaDutNpcDeepLdDistinct HumaDutNpcDeepLdIntact HumaDutNpcDeepLdIqLifetime HumaDutPipelineDataMatch
 HumaDutPipelineDrobLoadVa HumaDutNpcDeepLoadTlbLane HumaDutWbRobEnqueue.
From Huma Require Import HumaDutLdOwnerShift.
Module PipelineDiagLoadVa.
Import NpcDeepStaTlbLdArray NpcDeepLdWindow WbRobRetained PipelineDiagLoadPins.
Lemma kind init env s j n t m p b (L:DutTrace.legal init env s j) (NA:StqFastTypeQPlain.no_atomic s j)
 (O:WbRobGeneration.origin env s j n t m) (P:(S t<p<j)%nat) (B:(6<=b<10)%nat)
 (F:PipelineLoadPfFlags.fault (fst(s p)) b=true)
 (R:word (fst(s p)) (ReadZero.id(rob b))=Z.of_nat n):
 LdOwnerOrigin.kind_at (fst(s(S t))) m=5 \/ LdOwnerOrigin.kind_at (fst(s(S t))) m=18.
Proof.
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as D.
 destruct (PipelineDiagLoadRead.read _ _ _ _ _ _ D B F R) as (Q&Sent&E&_).
 pose proof (PipelineDrobLdAge.alloc _ _ _ _ _ _ _ _ _ L NA O P Q Sent E) as Span.
 destruct (NpcDeepLdIqClash.owner _ _ _ _ _ _ _ D Q Span E) as (m0&W&K).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 now rewrite (WbRobEnqueue.same _ _ _ _ _ H W (proj2 O)) in K.
Qed.
Lemma same init env s j t q a r:DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 0<=q<64 -> (t<a<j)%nat -> (t<r<j)%nat ->
 LdOwnerHistory.latest s a q=Some t -> LdOwnerHistory.latest s r q=Some t ->
 ExLoadAgUpdate.accepted (fst(s a)) q=true -> ExLoadAgUpdate.accepted (fst(s r)) q=true -> a=r.
Proof.
 intros L NA Q A R X Y U V.
 pose proof (NpcDeepLdIntact.reduce _ _ _ _ L (NpcDeepLdIqUnique.reduce _ _ _ _ L
  (NpcDeepLdIqLifetime.reduce _ _ _ _ L (NpcDeepLdIqGuard.reduce _ _ _ _ L (NpcDeepLdIqLsuBack.guards _ _ _ _ L NA))))) as G.
 pose proof (NpcDeepLdArrival.prior _ _ _ _ _ (prefix _ _ _ _ a L ltac:(lia)) Q ltac:(lia) U) as Ua.
 pose proof (NpcDeepLdArrival.prior _ _ _ _ _ (prefix _ _ _ _ r L ltac:(lia)) Q ltac:(lia) V) as Vr.
 destruct (Nat.lt_trichotomy a r) as [D|[D|D]];[|exact D|].
 - destruct (proj1 G r ltac:(lia) q Q Vr) as (k&W&_&_&N). rewrite Y in W;injection W as Eq;subst k. exfalso;exact (N a ltac:(lia) Ua).
 - destruct (proj1 G a ltac:(lia) q Q Ua) as (k&W&_&_&N). rewrite X in W;injection W as Eq;subst k. exfalso;exact (N r ltac:(lia) Vr).
Qed.
Lemma agree init env s j n t m k l p b (L:DutTrace.legal init env s j) (NA:StqFastTypeQPlain.no_atomic s j)
 (O:WbRobGeneration.origin env s j n t m) (T:(S t<k<j)%nat) (I:(14<=l<18)%nat)
 (V:NpcDeepStaTlbLdGate.sent (fst(s k)) l)
 (Id:pick (fst(s k)) 7 (NpcDeepStaTlbPins.rob (lane l))=Z.of_nat n)
 (P:(S t<p<j)%nat) (B:(6<=b<10)%nat) (F:PipelineLoadPfFlags.fault (fst(s p)) b=true)
 (R:word (fst(s p)) (ReadZero.id(rob b))=Z.of_nat n):
 bitSlice (word (fst(s p)) (ReadZero.id(outp b))) 12 32=PipelineDataMatch.va (fst(s k)) (l-14)%nat.
Proof.
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as D.
 destruct (PipelineDiagLoadRead.read _ _ _ _ _ _ D B F R) as (Q&Sent&E&Data).
 pose proof (PipelineDrobLdAge.alloc _ _ _ _ _ _ _ _ _ L NA O P Q Sent E) as Span.
 destruct (PipelineDiagLoadReq.obtain _ _ _ _ _ _ _ _ _ L NA O T I V Id) as (Z&Id0&J&a&At&Latest&Ac&Va).
 set (q:=addr (fst(s p)) b) in *.
 set (w:=row (fst(s k)) l) in *.
 assert (Eq:w=q).
 { destruct (NpcDeepLdDistinct.origin_of _ _ _ _ _ _ _ D Q (recent _ _ _ _ Span) E) as (u&U&C&X).
   destruct (NpcDeepLdDistinct.origin_of _ _ _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia)) Z J Id0) as (v&W&S0&Y).
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
   pose proof (NpcDeepLdDistinct.inj _ _ _ LdOwnerShift.distinct U W (WbRobEnqueue.same _ _ _ _ _ H C S0)). congruence. }
 subst w. rewrite Eq in Latest,Ac,Va.
 destruct (NpcDeepLdIqAgAge.origin _ _ _ _ _ _ (prefix _ _ _ _ (S p) L ltac:(lia))
    ltac:(intros x y Z0;apply NA;lia) ltac:(lia) Q Sent E) as (u&r&Pa&_).
 rewrite Data,(PipelineLoadPaVa.retained _ _ _ _ _ _ _ D Q Pa).
 destruct Pa as (Last&Time&Bound&Accepted&_). rewrite (recent _ _ _ _ Span) in Last. injection Last as Es. subst u.
 assert (J0:LdOwnerHistory.latest s r q=Some(S t)).
 { apply LdOwnerHistory.most_recent. pose proof (recent _ _ _ _ Span) as L0.
   apply LdOwnerHistory.most_recent in L0 as [_ [Y0 No]]. split;[lia|]. split;[exact Y0|intros;apply No;lia]. }
 rewrite (same init env s j (S t) q a r L NA Q ltac:(lia) ltac:(lia) Latest J0 Ac Accepted) in Va.
 rewrite (PipelineDrobLoadVa.slice env s j (fst(s k)) (l-14)%nat ltac:(lia)).
 replace (NpcDeepLoadTlbLane.path_at (l-14)) with l by (unfold NpcDeepLoadTlbLane.path_at;lia). now rewrite Va.
Qed.
End PipelineDiagLoadVa.
