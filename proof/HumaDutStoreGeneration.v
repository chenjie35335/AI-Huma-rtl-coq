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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert HumaDutSqNextAlloc.
Import SqNextCert SqNextAlloc.
From Huma Require Import HumaDutSqNextValid HumaDutSqNextFields HumaDutRetire.
Import SqNextValid.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutMemStep HumaDutStqDataHistory HumaDutStqDataBridge.
From Huma Require Import HumaDutStqDataMem HumaDutSqNextPermit.
From Huma Require Import HumaDutSqNextMem HumaDutStqDataIssue HumaDutStqDataExecute.
From Huma Require Import HumaDutStqDataFinal.
From Huma Require Import HumaDutSqNextUpdate HumaDutSqNextDispatch HumaDutPriority HumaDutRobDonePhysical.
Import SqNextUpdate SqNextDispatch.
From Huma Require Import HumaDutSqNextReplay HumaDutSqNextWaveCert HumaDutSqNextWaves
 HumaDutSqNextMonitors HumaDutSqNextSignals HumaDutSqNextCollision.
From Huma Require Import HumaDutSqNextGeneration.
Import SqNextGeneration SqNextSignals.
From Huma Require Import HumaDutExLoadMux HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutExLoadObserver HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadResponse
 HumaDutExLoadFinal HumaDutReadZero HumaDutPc.
Import SqNextSensors SqNextSignals.
From Huma Require Import HumaDutLdOwnerRead.
Import LdOwnerRead.
From Huma Require Import HumaDutLdOwnerPins.
Import LdOwnerPins.
From Huma Require Import HumaDutLdOwnerPaths HumaDutLdOwnerHistory HumaDutLdOwnerUpdate HumaDutStqDataReg.
Import LdOwnerPaths LdOwnerHistory LdOwnerUpdate.
From Huma Require Import HumaDutMatchPath.
From Huma Require Import HumaDutLdOwnerMux.
Import LdOwnerMux.
From Huma Require Import HumaDutLdOwnerEnable HumaDutLdOwnerWinner.
From Huma Require Import HumaDutLdOwnerMatrix.
Import LdOwnerMatrix.
From Huma Require Import HumaDutLdOwnerClass.
Import LdOwnerClass.
From Huma Require Import HumaDutLdOwnerMatrixRead HumaDutMatchDispatch HumaDutRobDoneDispatch.
Import LdOwnerMatrixRead.
From Huma Require Import HumaDutRobDoneTally HumaDutRobDoneEnqueue HumaDutLdOwnerOrigin.
From Huma Require Import HumaDutLdOwnerRank.
Import LdOwnerRank LdOwnerOrigin.
From Huma Require Import HumaDutLdOwnerShift HumaDutRobDoneSend HumaDutRobDoneKind
 HumaDutRobDoneAllocation.
Import LdOwnerShift.
From Huma Require Import HumaDutLdOwnerUnique HumaDutLdOwnerJoined HumaDutSqNextOwnership.
Import SqNextOwnership.
From Huma Require Import HumaDutLdOwnerLive.
Module StoreGeneration.
Definition same_load s j i :=
 let a:=RobPhysical.index (fst (s j)) i in
 let b:=(a mod 8)%nat in let l:=(a/8)%nat in
 forall k,(k<j)%nat -> retained s b l k j -> LdOwnerLive.agreement s k b l.
Definition guard s j i := protected s j i \/ same_load s j i.
Theorem clear start0 env s j i :
 DutTrace.legal start0 env s (S j) ->
 Priority.event (env j) (env (S j)) (fst (s j)) i ->
 fst (SqNextReplay.selected s j i)=6 -> guard s j i -> protected s j i.
Proof.
 intros L E Y [P|G];[exact P|].
 destruct (RobPhysical.event _ _ _ _ _ L E) as [_ [_ [_ A]]].
 set (a:=RobPhysical.index (fst (s j)) i).
 assert (N:(a<128)%nat) by exact (proj1 (A i ltac:(lia))).
 assert (B:(a mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (I:(a/8<16)%nat) by (apply Nat.div_lt_upper_bound;[lia|exact N]).
 pose proof (DutEdge.previous _ _ _ _ L) as D.
 change (fst (SqNextReplay.replay s j (a mod 8) (a/8))=6) in Y.
 rewrite (SqNextReplay.history _ _ _ _ _ _ D B I) in Y. cbn [fst] in Y.
 intros k K R r M V T.
 pose proof (R k ltac:(lia)) as F. unfold keep in F.
 apply andb_true_iff in F as [W U]. apply negb_true_iff in U.
 apply (LdOwnerLive.refine _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ k D ltac:(lia)) B I
   (G k K R) W U r M V T).
 rewrite <- (LdOwnerJoined.preserve_kind _ _ _ _ _ _ _ D (Nat.lt_le_incl _ _ K) B I R).
 unfold owner. rewrite Y. reflexivity.
Qed.
End StoreGeneration.
