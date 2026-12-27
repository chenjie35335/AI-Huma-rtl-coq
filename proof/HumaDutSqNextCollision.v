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
From Huma Require Import HumaDutSqNextWaves.
Import SqNextWaves.
From Huma Require Import HumaDutSqNextWaveCert.
Import SqNextWaveCert.
From Huma Require Import HumaDutSqNextWave HumaDutSqNextMonitors HumaDutPc.
Import SqNextWave SqNextSensors.
From Huma Require Import HumaDutSqNextSignals HumaDutSqNextSensorCheck.
Import SqNextSignals SqNextSensorCheck.
Module SqNextCollision.
Lemma terminals d st n ps :
 observed d st -> (n<128)%nat ->
 Forall layout (map fst ps) -> fold_right (fun p A => phase cache n p /\ A) True ps ->
 existsb (code st) (map bundle ps) = existsb (matches_tag st n) (map fst ps).
Proof.
 intros H N. induction ps as [|[r [g t]] ps IH];[reflexivity|].
 intros W [P T]. inversion W as [|? ? L R];subst.
 cbn [existsb map]. rewrite (resolve _ _ H n r g t N L P),(IH R T). reflexivity.
Qed.
Lemma effective d st b l :
 observed d st -> (b<8)%nat -> (l<16)%nat ->
 hit st (path b l) = collision st (8*l+b).
Proof.
 intros H B L. destruct (SqNextSensorCheck.checked b l B L) as [A [Y T]].
 unfold collision. rewrite compressed,A,<- Y. apply (terminals d st (8*l+b)%nat (taps (8*l+b)) H ltac:(lia));[|exact T].
 rewrite Y. exact ports_ok.
Qed.
Lemma replayed d st b l :
 observed d st -> (b<8)%nat -> (l<16)%nat ->
 cut (word st (id (ev6 (route b l)))) 0 1 =
 Z.b2z (collision st (8*l+b) || flag st (start b l+7)).
Proof.
 intros H B L. destruct (certified _ _ B L) as [A T].
 rewrite <- A,<- (effective _ _ _ _ H B L).
 destruct (packed d st H _ _ T) as [[v [[_ V] C]] _].
 destruct (SqNextSensorCheck.checked b l B L) as [J [K _]].
 destruct (path b l) as [|x xs].
 - destruct (taps (8*l+b));[discriminate K|discriminate J].
 - cbn [valid] in T. rewrite !andb_true_iff in T. destruct T as [[_ M] _].
   cbn [top]. rewrite (Stq.result _ _ H _ _ _ _ (muxed _ _ M) V). exact C.
Qed.
End SqNextCollision.
