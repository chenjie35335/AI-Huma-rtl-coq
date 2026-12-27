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
From Huma Require Import HumaDutPipelineDiagLoadActive HumaDutPipelineSyncSideRob HumaDutPipelineSyncPfPorts
 HumaDutPipelineTrapDiagLoad HumaDutPipelineTrapDiagPorts HumaDutRobDonePhysical.
From Huma Require Import HumaDutLoadCore.
Module PipelineDiagLoadFault.
Import NpcDeepLdWindow WbRobRetained PipelineDiagLoadPins.
Lemma back init env s p q t (L:DutTrace.legal init env s p) (Q:0<=q<64)
 (Span:LdOwnerHistory.latest s p q=Some t) (F:NpcDeepLdIqLsuFault.failed (fst(s p)) q=false):
 forall r,(t<r<=p)%nat -> NpcDeepLdIqLsuFault.failed (fst(s r)) q=false.
Proof.
 apply LdOwnerHistory.most_recent in Span as [_ [_ No]].
 intros r [T D]. induction D as [|p D IH];[exact F|].
 apply IH;[exact (DutEdge.previous _ _ _ _ L)|intros;apply No;lia|exact (proj1(NpcDeepLdIqLsuFault.step _ _ _ _ _ L Q (No p ltac:(lia)) F))].
Qed.
Lemma last init env s j t m p b (L:DutTrace.legal init env s j) (NA:StqFastTypeQPlain.no_atomic s j):
 let n:=RobPhysical.index (fst(s j)) O in
 WbRobGeneration.origin env s j n t m -> (S t<p<j)%nat -> (6<=b<10)%nat ->
 LoadLogic.flag (fst(s p)) (ReadZero.id(WbRobLanes.pulse(PipelineLoadPfPort.lane b)))=true ->
 word (fst(s p)) (ReadZero.id(rob b))=Z.of_nat n ->
 (forall r,(p<r<j)%nat -> PipelineTrapDiagPorts.drive (fst(s r)) n=None) ->
 word (fst(s j)) 89888=32 -> PipelineLoadPfFlags.fault (fst(s p)) b=true.
Proof.
 intros n O P B Active R Silent Page.
 destruct (PipelineLoadPfFlags.fault (fst(s p)) b) eqn:F;[reflexivity|exfalso].
 refine (PipelineSyncSideRob.excluded true _ _ _ _ L ltac:(lia) _ Page).
 refine (PipelineSyncSideRob.window true _ _ _ _ _ _ _ L NA O _ ltac:(intros;discriminate)).
 intros r T _ c I V E.
 destruct (le_lt_dec r p) as [U|U].
 2:{ exfalso. destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ r L ltac:(lia))) as [d H].
     refine (PipelineTrapDiagLoad.fired _ _ _ H (proj1(proj2 (WbRobGeneration.held _ _ _ _ _ _ O))) _ (Silent r ltac:(lia))).
     exists (PipelineLoadPfPort.lane c). split;[|auto].
     assert (c=6%nat \/ c=7%nat \/ c=8%nat \/ c=9%nat) as [->|[->|[->| ->]]] by lia;cbn;auto. }
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as D.
 pose proof (prefix _ _ _ _ r L ltac:(lia)) as Dr.
 pose proof (proj1(proj2(proj1 O))) as Run.
 destruct (PipelineDiagLoadActive.entry _ _ _ _ _ _ D ltac:(intros x y Z;apply NA;lia)
   ltac:(lia) (proj1 (Run p ltac:(lia))) B Active R) as (Q&Sent&A&Z).
 destruct (PipelineDiagLoadActive.entry _ _ _ _ _ _ Dr ltac:(intros x y Z0;apply NA;lia)
   ltac:(lia) (proj1 (Run r ltac:(lia))) I V E) as (Qr&Sentr&Ar&Zr).
 pose proof (PipelineDrobLdAge.alloc _ _ _ _ _ _ _ _ _ L NA O P Q Sent A) as Span.
 pose proof (PipelineDrobLdAge.alloc _ _ _ _ _ _ _ _ _ L NA O T Qr Sentr Ar) as Spanr.
 set (q:=addr (fst(s p)) b) in *.
 set (w:=addr (fst(s r)) c) in *.
 assert (Eq:w=q).
 { destruct (NpcDeepLdDistinct.origin_of _ _ _ _ _ _ _ D Q (recent _ _ _ _ Span) A) as (u&U0&C&X).
   destruct (NpcDeepLdDistinct.origin_of _ _ _ _ _ _ _ Dr Qr (recent _ _ _ _ Spanr) Ar) as (v&W&S0&Y).
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
   pose proof (NpcDeepLdDistinct.inj _ _ _ LdOwnerShift.distinct U0 W (WbRobEnqueue.same _ _ _ _ _ H C S0)). congruence. }
 rewrite Zr,Eq. rewrite Z in F. exact (back _ _ _ _ _ _ D Q (recent _ _ _ _ Span) F r ltac:(lia)).
Qed.
End PipelineDiagLoadFault.
