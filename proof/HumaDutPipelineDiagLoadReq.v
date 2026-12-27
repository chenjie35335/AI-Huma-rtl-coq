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
Module PipelineDiagLoadReq.
Import ExLoadPort NpcDeepStaTlbLdArray NpcDeepLdWindow WbRobRetained PipelineL1Unique PipelineLoadPaForward.
Lemma obtain init env s j n t m k l :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat -> (14<=l<18)%nat ->
 NpcDeepStaTlbLdGate.sent (fst(s k)) l ->
 pick (fst(s k)) 7 (NpcDeepStaTlbPins.rob (lane l))=Z.of_nat n ->
 let q:=row (fst(s k)) l in 0<=q<64 /\ LdOwnerRead.index (fst(s k)) q=Z.of_nat n /\
 LdOwnerHistory.latest s k q=Some(S t) /\
 exists a,(S t<a<=k)%nat /\ LdOwnerHistory.latest s a q=Some(S t) /\
 ExLoadAgUpdate.accepted (fst(s a)) q=true /\ PipelineLoadPaMode.virt (fst(s k)) l=PipelineLoadPaAccept.va (fst(s a)) q.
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
 pose proof (DutEdge.previous _ _ _ _ P) as M.
 destruct (ExLoadMux.frame _ _ _ _ M) as [d [H U]].
 cbv zeta. fold q.
 assert (N:StqFastTypeQPlain.no_atomic s (S k)) by (intros x y Z;apply B;lia).
 assert (Acquire:exists a,(S t<a<=k)%nat /\ LdOwnerHistory.latest s a q=Some(S t) /\
   ExLoadAgUpdate.accepted (fst(s a)) q=true /\ PipelineLoadPaMode.virt (fst(s k)) l=PipelineLoadPaAccept.va (fst(s a)) q).
 { destruct (PipelineLoadPaSource.source _ _ _ _ H I (NpcDeepStaTlbLdGate.target _ _ _ H I V)) as (u&U0&Y&R&Z&Va).
   fold q in Z. rewrite Va.
   destruct (lt_dec u 4) as [J|J].
   - destruct (agu _ _ J Y) as [A D].
     pose proof (to_hit _ _ H q _ J A (eq_sym (eq_trans Z D))) as Ac.
     exists k. split;[lia|]. split;[exact (recent _ _ _ _ Span)|]. split;[exact Ac|].
     destruct (source_of _ _ H _ Q Ac) as (r&J0&X&S0&Acc).
     assert (u=r).
     { destruct (Nat.eq_dec u r) as [Eq|Ne];[assumption|]. exfalso.
       apply (PipelineAgUnique.separated _ _ _ _ P N ltac:(lia) u r J J0 Ne A X).
       exact (eq_trans (eq_sym (eq_trans Z D)) (eq_sym S0)). }
     now subst r.
   - destruct (rp _ u ltac:(lia) Y) as [A D].
     pose proof (proj1 (PipelineRpUnique.replay _ _ (u-4)%nat H ltac:(lia) A)) as X.
     pose proof (proj1 (NpcDeepLdIqRpResident.maintained _ _ _ _ M ltac:(intros a b W;apply B;lia) ltac:(lia)) (u-4)%nat ltac:(lia) X) as Hr.
     assert (St:NpcDeepLdKeep.state (fst(s k)) q=2) by (rewrite Z,D;exact (proj1 (proj2 Hr))).
     assert (Sent:NpcDeepLdAg.sent (fst(s k)) q=true).
     { change (negb (NpcDeepLdKeep.state (fst(s k)) q=?0) && negb (NpcDeepLdKeep.state (fst(s k)) q=?1)=true).
       rewrite St;reflexivity. }
     destruct (NpcDeepLdIqAgAge.origin _ _ _ _ _ _ P N ltac:(lia) Q Sent E) as (r&a&Pa&_).
     rewrite (PipelineLoadPaRead.address _ _ q u H U Q ltac:(lia) Z).
     exists a. pose proof (PipelineLoadPaVa.retained _ _ _ _ _ _ _ M Q Pa) as Ret.
     destruct Pa as [J0 [At [Ak [Ac _]]]]. rewrite (recent _ _ _ _ Span) in J0. inversion J0;subst r.
     split;[lia|]. split;[|exact (conj Ac Ret)].
     apply LdOwnerHistory.most_recent. pose proof (recent _ _ _ _ Span) as L0.
     apply LdOwnerHistory.most_recent in L0 as [_ [Y0 No]]. split;[lia|]. split;[exact Y0|intros;apply No;lia]. }
 exact (conj Q (conj E (conj (recent _ _ _ _ Span) Acquire))).
Qed.
End PipelineDiagLoadReq.
