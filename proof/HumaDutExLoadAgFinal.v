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
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadOrigin HumaDutExLoadObserver
 HumaDutExLoadFinal HumaDutExLoadPackets HumaDutExLoadQueue HumaDutExLoadResponse
 HumaDutExLoadLatest HumaDutExLoadMaskCore HumaDutExLoadSteps HumaDutExLoadAudit.
From Huma Require Import HumaDutExLoadAgIssue HumaDutExLoadAgPath HumaDutExLoadAgSelect.
Module ExLoadAgFinal.
Import ExLoadAgHistory ExLoadAgIssue ExLoadAgSelect.
Definition source (snapshots:nat->IFF) a u :=
 let st := fst (snapshots a) in (packet st (selected st u),funct st (selected st u)).
Lemma allocation snapshots k u n a : paired snapshots k u n a ->
 LdOwnerHistory.latest snapshots a u = Some n.
Proof.
 intros [D [N [A _]]]. apply LdOwnerHistory.most_recent in D as [_ [P W]].
 apply LdOwnerHistory.most_recent. split;[exact N|]. split;[exact P|intros;apply W;lia].
Qed.
Theorem same_owner start env snapshots k q b n a :
 DutTrace.legal start env snapshots k -> ExLoadLast.issued (fst (snapshots k)) q b ->
 let u := slot (fst (snapshots k)) b in
 paired snapshots k u n a ->
 let who := LdOwnerHistory.dispatched (fst (snapshots n)) u in
 fst who = q /\ source snapshots a u = (who,f3 (fst (snapshots a)) u).
Proof.
 intros L I u P who. destruct (owner _ _ _ _ _ _ L I) as [B R].
 pose proof P as K. destruct P as [D [N [A [Acc E]]]].
 pose proof (ExLoadWitness.previous _ _ _ _ a L (Nat.lt_le_incl _ _ A)) as M.
 pose proof (LdOwnerHistory.reconstructed _ _ _ _ _ L B) as X.
 pose proof (LdOwnerHistory.reconstructed _ _ _ _ _ M B) as Y.
 unfold LdOwnerHistory.provenance in X,Y. fold u in X,Y.
 rewrite D in X. rewrite (allocation _ _ _ _ _ K) in Y.
 split;[exact (eq_trans (f_equal (@fst Z Z) (eq_sym X)) R)|].
 destruct (ExLoadAgSelect.on_trace _ _ _ _ _ M B Acc) as [T F].
 fold u in F,T. unfold source. rewrite F,T,Y. reflexivity.
Qed.
Definition contract (snapshots:nat->IFF) j i address op :=
 let q := ExLoadRetire.robno (fst (snapshots j)) i in
 exists k b n a, ExLoadLast.final snapshots j q k b /\
   ExLoadResolve.pa (fst (snapshots k)) b = address /\
   let u := slot (fst (snapshots k)) b in
   paired snapshots k u n a /\
   snd (source snapshots a u) = LoadHistory.funct3 op.
Theorem retire start env snapshots j i address op :
 DutTrace.legal start env snapshots j -> (0<j)%nat -> (i<8)%nat ->
 LoadHistory.loads op = true -> contract snapshots j i address op ->
 ExLoadFields.read snapshots j i 38 32 = address /\
 ExLoadFields.read snapshots j i 0 6 = LoadHistory.bits op.
Proof.
 intros L J I O (k & b & n & a & F & P & D & T).
 apply (ExLoadAgIssue.retire _ _ _ _ _ _ _ L J I O).
 exists k,b,n,a. split;[exact F|]. split;[exact P|]. split;[exact D|].
 pose proof (same_owner _ _ _ _ _ _ _ _ (ExLoadWitness.previous _ _ _ _ k L
    (Nat.lt_le_incl _ _ (proj1 F))) (proj1 (proj2 F)) D) as [_ W].
 rewrite W in T. exact T.
Qed.
End ExLoadAgFinal.
