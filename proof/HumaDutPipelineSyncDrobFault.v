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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutStq HumaDutStqUpdate HumaDutStqWrite
 HumaDutPack HumaDutEdge HumaDutLdOwnerRead HumaDutLdOwnerPins HumaDutLdOwnerUpdate
 HumaDutExLoadAgPins HumaDutExLoadArray.
Import ReadZero Bus Stq StqUpdate StqWrite Pack LoadLogic LdOwnerRead LdOwnerPins LdOwnerUpdate
 ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdEval HumaDutResultCheck HumaDutNpcBankCheck HumaDutGuard.
From Huma Require Import HumaDutStore.
Import NativeStore.
From Huma Require Import HumaDutNpcDeepLdIqLsuMark HumaDutPc.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuFaultBit HumaDutExLoadResponse.
From Huma Require Import HumaDutNpcDeepLdIqLsuFault HumaDutPipelineLoadBarePins HumaDutStqStaMode HumaDutWbRobRetained HumaDutWbRobGeneration HumaDutNpcDeepStaTlbStable.
From Huma Require Import HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuTlMux HumaDutNpcDeepLdIqLsuTlPins HumaDutReadRoute
 HumaDutNpcDeepStaTlbLdArray HumaDutNpcDeepStaTlbLdGate HumaDutNpcDeepStaTlbPins
 HumaDutNpcDeepStaTlbOwner HumaDutCsrIrq HumaDutLdOwnerHistory.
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
From Huma Require Import HumaDutPipelineSyncOpcode HumaDutPipelineSyncFetch HumaDutPipelineTrapStepRecords
 HumaDutStqProtocol HumaDutCsrIrq HumaDutPipelineAccess HumaDutPipelineSv32Store HumaDutPipelineSv32Load.
From Huma Require Import HumaDutWbRobGeneration HumaDutPipelineSyncClass HumaDutPipelineSyncDrive
 HumaDutPipelineTrapStepPulse HumaDutPipelineSyncSideRob HumaDutRobDonePhysical HumaDutStqFastTypeQOrigin.
From Huma Require Import HumaDutNpcDeepLoadTlbClass HumaDutPipelineDrobStaFlag HumaDutStqFastTypeQOpClass HumaDutNpcDeepStaTlbCompete.
From Huma Require Import HumaDutWbRobEnqueue HumaDutPriority HumaDutSlots HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineLoadPfFlags HumaDutPipelineLoadBarePort HumaDutPipelineSyncSideFold HumaDutPipelineSyncDrobTag.
From Huma Require Import HumaDutPipelineDrobLdAge.
Module PipelineSyncDrobFault.
Definition none st n :=forall i,(14<=i<18)%nat -> NpcDeepStaTlbLdGate.sent st i ->
 Bus.pick st 7 (NpcDeepStaTlbPins.rob (NpcDeepStaTlbLdArray.lane i))=n ->
 LoadLogic.flag st (ReadZero.id (NpcDeepLdIqLsuStage.fault (NpcDeepLdIqLsuStage.line1 i)))=false.

Import ReadZero NpcDeepLdIqLsuStage NpcDeepLdIqLsuTlPins NpcDeepLdIqLsuTlMux NpcDeepStaTlbLdArray.
Lemma low d st q:observed d st -> 0<=q<64 ->
 none st (LdOwnerRead.index st q) ->
 (forall i,(14<=i<18)%nat -> NpcDeepStaTlbLdGate.sent st i ->
   pick st 7 (NpcDeepStaTlbPins.rob (lane i))=LdOwnerRead.index st (row st i)) ->
 (NpcDeepLdIqLsuFault.incoming st q=?1)=false.
Proof.
 intros H Q Quiet Src.
 assert (Clean:forall i,(14<=i<18)%nat -> target st q i=true -> flag st (id(fault(line1 i)))=false).
 { intros i I T. apply not_true_iff_false. intro F.
   destruct (NpcDeepStaTlbLdGate.check _ I) as [A B].
   destruct (verified i I) as (_&_&_&_&_&_&_&_&_&_&_&V&_).
   pose proof (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _ B
     (tap_bit _ _ H _ _ _ (width_of _ _ _ A)) (tap_bit _ _ H _ _ _ (width_of _ _ _ V)))) as G.
   rewrite F,orb_true_r in G.
   assert (D:In (lane i) NpcDeepStaTlbPins.lanes).
   { unfold lane. apply nth_In. change (20-i<7)%nat. lia. }
   refine (Bool.diff_true_false (eq_trans (eq_sym F) (Quiet i I G _))). rewrite (Src i I G). unfold target in T. apply andb_prop in T as [_ R].
   apply Z.eqb_eq in R. change (row st i=q) in R. now rewrite R. }
 assert (P:forall i,(14<=i<18)%nat -> (field33 st q i =?1)=false).
 { induction i as [|i IH];intro I;[lia|].
   rewrite (NpcDeepLdIqLsuTlMux.mux d st q H Q (S i) I). destruct (target st q (S i)) eqn:T;[exact (Clean _ I T)|].
   destruct (Nat.eqb_spec (S i) 14);[reflexivity|].
   replace (S i-1)%nat with i by lia. apply IH;lia. }
 pose proof (P 17%nat ltac:(lia)) as Z. unfold field33 in Z. rewrite (proj1 (wires _ 17%nat Q ltac:(lia))) in Z. exact Z.
Qed.

Import PipelineDrobLdAge.
Lemma clear init env s j n t m k q:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat ->
 0<=q<64 -> NpcDeepLdAg.sent (fst(s k)) q=true -> LdOwnerRead.index (fst(s k)) q=Z.of_nat n ->
 (forall p,(S t<p<k)%nat -> none (fst(s p)) (Z.of_nat n)) ->
 NpcDeepLdIqLsuFault.failed (fst(s k)) q=false.
Proof.
 intros L N O T Q S0 E Avoid.
 pose proof (alloc _ _ _ _ _ _ _ _ _ L N O T Q S0 E) as A.
 pose proof (NpcDeepLdWindow.recent _ _ _ _ A) as R.
 apply LdOwnerHistory.most_recent in R as (U&G&H).
 assert (Eq:forall p,(S t<p<=k)%nat -> LdOwnerRead.index (fst(s p)) q=Z.of_nat n).
 { intros p P. rewrite <-E.
   change (fst (LdOwnerHistory.identity (fst(s p)) q)=fst (LdOwnerHistory.identity (fst(s k)) q)).
   rewrite (LdOwnerHistory.reconstructed _ _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) Q),
     (LdOwnerHistory.reconstructed _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia)) Q).
   unfold LdOwnerHistory.provenance. rewrite (NpcDeepLdWindow.recent _ _ _ _ A).
   assert (X:LdOwnerHistory.latest s p q=Some (S t)).
   { apply LdOwnerHistory.most_recent. split;[lia|split;[exact G|intros;apply H;lia]]. }
   now rewrite X. }
 assert (F:forall p,(S t<p<=k)%nat -> NpcDeepLdIqLsuFault.failed (fst(s p)) q=false).
 { intros p [B C]. induction B as [|p B IH].
   - exact (PipelineDrobLd.forward _ _ _ _ _ (prefix _ _ _ _ (S(S t)) L ltac:(lia)) Q (or_introl G) (or_introl G)).
   - pose proof (prefix _ _ _ _ (S p) L ltac:(lia)) as P.
     destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [d X].
     refine (PipelineDrobLd.forward _ _ _ _ _ P Q (or_intror _) (or_intror (IH ltac:(lia)))).
     refine (low _ _ _ X Q _ _).
     + rewrite (Eq p ltac:(lia)). exact (Avoid p ltac:(lia)).
     + intros i I V. exact (proj1 (proj2 (NpcDeepStaTlbLdLive.active _ _ _ _ _ P ltac:(intros x y B0;apply N;lia) ltac:(lia) I V))). }
 exact (F k ltac:(lia)).
Qed.

Lemma clean init env s j n t m:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n t m ->
 (forall p,(S t<p<j)%nat -> none (fst(s p)) (Z.of_nat n)) ->
 PipelineSyncSideFold.clean true (fst(s j)) n.
Proof.
 intros P NA O A0.
 refine (PipelineSyncSideRob.window true _ _ _ _ _ _ _ P NA O _ _).
 - intros k K _ b B0 _ A. destruct (PipelineLoadPfFlags.fault _ _) eqn:F;[|reflexivity].
   destruct (PipelineLoadBarePort.witness _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k P ltac:(lia)) B0 A F)
       as (q&Q&U&X&H).
   rewrite (clear _ _ _ _ _ _ _ _ _ P NA O K Q U X ltac:(intros;apply A0;lia)) in H. discriminate.
 - intros k K C. discriminate.
Qed.
End PipelineSyncDrobFault.
