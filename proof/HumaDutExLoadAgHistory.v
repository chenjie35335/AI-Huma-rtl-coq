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
From Huma Require Import HumaDutLdOwnerUpdate HumaDutSqNextOwnership.
Import LdOwnerUpdate.
From Huma Require Import HumaDutLdOwnerHistory.
From Huma Require Import HumaDutExLoadAgPins.
Import ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutExLoadAgUpdate HumaDutExLoadWitness HumaDutExLoadLast
 HumaDutExLoadTree HumaDutExLoadResolve HumaDutExLoadValue HumaDutExLoadRetire HumaDutExLoadFields.
Import ExLoadAgUpdate.
Module ExLoadAgHistory.
(* A dispatch clears func3 even on simultaneous AG acceptance. The next
   accepted AG packet supplies the actual three bits. *)
Definition last_ag (snapshots:nat->IFF) k q a :=
 (a<k)%nat /\ accepted (fst (snapshots a)) q = true /\
 forall m,(a<m<k)%nat -> accepted (fst (snapshots m)) q = false.
Definition paired (snapshots:nat->IFF) k q n a :=
 LdOwnerHistory.latest snapshots k q = Some n /\ (n<a)%nat /\ last_ag snapshots k q a.
Lemma propagated start env snapshots k q n a :
 DutTrace.legal start env snapshots k -> 0<=q<64 ->
 paired snapshots k q n a ->
 stored (fst (snapshots k)) q = f3 (fst (snapshots a)) q mod 8.
Proof.
 induction k as [|k IH];intros L B [D [N [A [G E]]]];[lia|].
 apply LdOwnerHistory.most_recent in D as [U [P W]].
 unfold stored. rewrite (ExLoadAgUpdate.on_trace _ _ _ _ q L B),W by lia.
 destruct (Nat.eq_dec a k) as [->|R];[now rewrite G|].
 rewrite E by lia. unfold stored. rewrite Zmod_mod.
 apply (IH (DutEdge.previous _ _ _ _ L) B). split.
 - apply LdOwnerHistory.most_recent. split;[lia|]. split;[exact P|intros;apply W;lia].
 - split;[exact N|]. split;[lia|]. split;[exact G|intros;apply E;lia].
Qed.
Lemma decode op : LoadHistory.loads op = true ->
 HumaStore.width (LoadHistory.funct3 op mod 8 mod 4) = LoadHistory.bits op.
Proof.
 unfold LoadHistory.loads. rewrite !orb_true_iff,!Z.eqb_eq. intros [<-|[<-|[<-|[<-|<-]]]];reflexivity.
Qed.
Lemma supplied start env snapshots k q n a op :
 DutTrace.legal start env snapshots k -> 0<=q<64 ->
 paired snapshots k q n a -> LoadHistory.loads op = true ->
 f3 (fst (snapshots a)) q = LoadHistory.funct3 op ->
 HumaStore.width (word (fst (snapshots k)) (ff q 4) mod 4) = LoadHistory.bits op.
Proof.
 intros L B P O F. pose proof (propagated _ _ _ _ _ _ _ L B P) as V.
 rewrite F in V. rewrite <- (decode _ O),<- V. unfold stored.
 rewrite Z.mod_mod_divide by (try lia; exists 2;lia). reflexivity.
Qed.
End ExLoadAgHistory.
