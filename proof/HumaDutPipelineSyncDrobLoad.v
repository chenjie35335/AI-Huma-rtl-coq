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
From Huma Require Import HumaDutPipelineSyncDrobTag HumaDutPipelineSyncDrobFault HumaDutPipelineSyncDrobLane HumaDutPipelineSyncDrobEnd HumaDutPipelineSyncPl12 HumaDutPipelineSyncPl12Write HumaDutNpcDeepLoadTlbSession HumaDutNpcDeepLdIqRpTarget HumaDutPipelineDrobLast HumaDutPipelineDrobPulse HumaDutLoadCore HumaDutNpcDeepLdState HumaDutNpcDeepLdIqLsuPairs.
From Huma Require Import HumaDutPipelineSyncSideFold.
Module PipelineSyncDrobLoad.
Import NpcDeepLdIqLsuStage NpcDeepStaTlbLdGate NpcDeepStaTlbLdArray NpcDeepLdWindow WbRobRetained LoadLogic ReadZero NpcDeepLdKeep.
Theorem fault_at init env s j k l n t m:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat ->
 (14<=l<18)%nat -> sent (fst(s k)) l ->
 pick (fst(s k)) 7 (NpcDeepStaTlbPins.rob (lane l))=Z.of_nat n ->
 PipelineDrobLast.silent s k j n ->
 flag (fst(s k)) (id (fault (line1 l)))=false ->
 PipelineSyncSideFold.clean true (fst(s j)) n.
Proof.
 intros L N O K I V Id Sil Bad.
 destruct (PipelineSyncDrobTag.load_span _ _ _ _ _ _ _ _ _ L N O K I V Id) as (Q&X&W).
 set (q:=row (fst(s k)) l) in *.
 pose proof (recent _ _ _ _ W) as Latest.
 destruct W as (Time&Base&Take&Next).
 assert (Alive:forall r,(S t<r<=k)%nat -> present s q r=true).
 { intros [|r] T;[lia|]. destruct (Nat.eq_dec r (S t)) as [->|Ne];[exact Base|exact (proj1 (Next r ltac:(lia)))]. }
 assert (On:forall r,(S t<r<=k)%nat -> state (fst(s r)) q<>0).
 { intros r R. specialize (Alive _ R). change (negb (state (fst(s r)) q=?0)=true) in Alive. now rewrite negb_true_iff,Z.eqb_neq in Alive. }
 pose proof (prefix _ _ _ _ (S k) L ltac:(lia)) as M.
 assert (NA:StqFastTypeQPlain.no_atomic s (S k)) by (intros a b D;apply N;lia).
 destruct (NpcDeepStaTlbLdLive.active _ _ _ _ _ M NA ltac:(lia) I V) as (_&_&St). fold q in St.
 apply (PipelineSyncDrobFault.clean _ _ _ _ _ _ _ L N O).
 intros p P i J V0 Id0.
 destruct (lt_dec k p) as [D|D].
 { exfalso. exact (Sil p ltac:(lia) (lane i) ltac:(unfold lane;apply nth_In;change (20-i<7)%nat;lia) V0 Id0). }
 destruct (NpcDeepLoadTlbSession.same _ _ _ _ k q t m n p i L N ltac:(lia) Q Latest X
   (conj (proj1 (proj1 (WbRobGeneration.packet _ _ _ _ _ _ _ L O))) (proj2 O)) P J V0 Id0) as [Eq _].
 pose proof (prefix _ _ _ _ (S p) L ltac:(lia)) as R.
 assert (NP:StqFastTypeQPlain.no_atomic s (S p)) by (intros a b D0;apply N;lia).
 destruct (Nat.eq_dec p k) as [->|Earlier].
 { destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [d H].
   pose proof (target _ _ _ H J V0) as A. rewrite Eq in A.
   rewrite (PipelineSyncDrobLane.distinct _ _ _ _ i l q M NA ltac:(lia) J I A (target _ _ _ H I V)). exact Bad. }
 apply not_true_iff_false. intro F.
 destruct (PipelineSyncDrobLane.launched _ _ _ _ i q R NP ltac:(lia) J Q V0 Eq F (Alive p ltac:(lia))
   (proj2 (Next p ltac:(lia))) (Alive (S p) ltac:(lia))) as (Valid&Addr&T&Fail).
 destruct (Nat.eq_dec (S p) k) as [S1|After].
 { destruct (NpcDeepLdIqRpTarget.held _ _ _ _ _ R NP ltac:(lia) J Valid) as [_ Z]. rewrite Addr,S1 in Z.
   rewrite S1 in Valid,Addr. exact (PipelineSyncDrobLane.vacant _ _ _ _ _ q M NA ltac:(lia) I V eq_refl ltac:(lia) i J Valid Addr). }
 pose proof (prefix _ _ _ _ (S(S p)) L ltac:(lia)) as R1.
 assert (N1:StqFastTypeQPlain.no_atomic s (S(S p))) by (intros a b D0;apply N;lia).
 assert (S9:state (fst(s(S(S p)))) q=9).
 { destruct (PipelineSyncPl12.exact _ _ _ _ _ _ R1 N1 ltac:(lia) J Q Valid T Addr (On (S p) ltac:(lia))) as [Z|Z];[contradiction (On (S(S p)) ltac:(lia) Z)|exact Z]. }
 destruct (Nat.eq_dec (S(S p)) k) as [S2|After2];[rewrite S2 in S9;lia|].
 pose proof (PipelineSyncPl12Write.written _ _ _ _ _ _ R1 N1 ltac:(lia) J Q Valid T Addr (On (S p) ltac:(lia)) S9) as Write.
 assert (Fail1:NpcDeepLdIqLsuFault.failed (fst(s(S(S p)))) q=true).
 { apply Bool.not_false_iff_true. intro Y. rewrite (proj1 (NpcDeepLdIqLsuFault.step _ _ _ _ _ R1 Q (proj2 (Next (S p) ltac:(lia))) Y)) in Fail. discriminate. }
 pose proof (PipelineSyncDrobEnd.finish _ _ _ (S(S p)) q (prefix _ _ _ _ (S(S(S p))) L ltac:(lia))
   ltac:(intros a b D0;apply N;lia) ltac:(lia) Q S9 Write Fail1 (proj2 (Next (S(S p)) ltac:(lia)))) as Z.
 rewrite (Alive (S(S(S p))) ltac:(lia)) in Z. discriminate.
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
 PipelineDrobLast.silent s k j n ->
 flag (fst(s k)) (id (PipelineDrobPulse.pf (PipelineDrobPulse.row (l-14)%nat)))=true.
Proof.
 intros L E N Y Pg Eq O K I V Id Sil.
 pose proof (PipelineSyncDrobTag.load _ _ _ _ _ _ _ _ _ L E N Y Pg Eq O K I V Id) as Tag.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (F:flag (fst(s k)) (id (fault (line1 l)))=true).
 { apply Bool.not_false_iff_true. intro Z.
   pose proof (fault_at _ _ _ _ _ _ _ _ _ P (StqFastTypeQNoA.plain _ _ _ _ P N) O K I V Id Sil Z) as H.
   rewrite Eq,(PipelineTrapStepPulse.first _ _ _ _ L E Y) in H.
   exact (PipelineSyncSideRob.excluded true _ _ _ _ P ltac:(lia) H Tag). }
 assert (l=14%nat \/ l=15%nat \/ l=16%nat \/ l=17%nat) as [->|[->|[->| ->]]] by lia;exact F.
Qed.
End PipelineSyncDrobLoad.
