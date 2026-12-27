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
Module ExLoadAgIssue.
Import ExLoadAgHistory ExLoadResolve ExLoadOrigin.
Definition slot st b := ExLoadResolve.index st (ExLoadTree.meta b).
Local Opaque branches.
Lemma owner start env snapshots k q b :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in
  ExLoadLast.issued st q b ->
  0<=slot st b<64 /\ LdOwnerRead.index st (slot st b) = q.
Proof.
  intros L st [_ [p [V W]]].
  destruct (ExLoadOrigin.included _ _ _ _ _ V) as [x [N [G Q]]].
  destruct (pick_branch x p b N W) as [z [B K]].
  pose proof (zip st _ _ _ (ExLoadFinal.on_trace _ _ _ _ L) (ExLoadObserver.on_trace _ _ _ _ L)) as J.
  destruct (proj1 (Forall_forall _ _) J z B) as [S [T [X _]]].
  destruct K as [A [D [U [i [f [r [t E]]]]]]].
  cbn [fst snd] in A,U,E. rewrite W in U.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (ExLoadOrigin.selected d st _ _ _ _ _ _ H E G) as Y.
  unfold slot. rewrite U. change (0<= index st (ExLoadObserver.history (snd z)) <64 /\ LdOwnerRead.index st (index st (ExLoadObserver.history (snd z))) = q). rewrite (proj1 (Forall_forall _ _) (mapped st) _ B).
  split;[exact T|]. symmetry.
  unfold ExLoadMask.target in Q. rewrite A in Q.
  change (word st (ReadZero.id (ExLoadMux.out (ExLoadMux.rob (fst (fst z))))) = q) in Q.
  destruct S as [(_ & _ & _ & _ & R & _) _].
  unfold ExLoadPackets.chosen,ExLoadPackets.route in R. rewrite Y in R. rewrite <- Q. refine (eq_trans R _).
  cbn beta iota. unfold ExLoadResponse.number,ExLoadResponse.part. rewrite D.
  cbn [pick key offset ReadZero.t]. rewrite X.
  pose proof (ExLoadArray.fields _ T) as Z. unfold ExLoadArray.layout in Z.
  rewrite !andb_true_iff in Z. destruct Z as [[[[[[[[Z _] _] _] _] _] _] _] _].
  exact (ExLoadArray.field_value _ _ _ _ _ 7 T Z ltac:(lia) ltac:(lia)).
Qed.
Definition linked (snapshots:nat->IFF) k b n a op :=
 let u := slot (fst (snapshots k)) b in paired snapshots k u n a /\
 f3 (fst (snapshots a)) u = LoadHistory.funct3 op.
Theorem issued start env snapshots k q b n a op :
 DutTrace.legal start env snapshots k -> ExLoadLast.issued (fst (snapshots k)) q b ->
 LoadHistory.loads op = true -> linked snapshots k b n a op ->
 let u := slot (fst (snapshots k)) b in
 fst (LdOwnerHistory.dispatched (fst (snapshots n)) u) = q /\
 ExLoadResolve.width (fst (snapshots k)) b = LoadHistory.bits op.
Proof.
 intros L I O [P A] u. destruct (owner _ _ _ _ _ _ L I) as [B R]. split.
 - pose proof (LdOwnerHistory.reconstructed _ _ _ _ _ L B) as T.
   unfold LdOwnerHistory.provenance in T. rewrite (proj1 P) in T.
   exact (eq_trans (f_equal (@fst Z Z) (eq_sym T)) R).
 - exact (supplied _ _ _ _ _ _ _ _ L B P O A).
Qed.
Definition sourced (snapshots:nat->IFF) j i address op :=
 let q := ExLoadRetire.robno (fst (snapshots j)) i in
 exists k b n a, ExLoadLast.final snapshots j q k b /\
   ExLoadResolve.pa (fst (snapshots k)) b = address /\ linked snapshots k b n a op.
Theorem retire start env snapshots j i address op :
 DutTrace.legal start env snapshots j -> (0<j)%nat -> (i<8)%nat ->
 LoadHistory.loads op = true -> sourced snapshots j i address op ->
 ExLoadFields.read snapshots j i 38 32 = address /\
 ExLoadFields.read snapshots j i 0 6 = LoadHistory.bits op.
Proof.
 intros L J I O (k & b & n & a & F & P & T).
 apply (proj2 (ExLoadResolve.equivalent _ _ _ _ _ _ _ L J I O)).
 exists k,b. split;[exact F|]. split;[exact P|].
 exact (proj2 (issued _ _ _ _ _ _ _ _ _ (ExLoadWitness.previous _ _ _ _ k L
    (Nat.lt_le_incl _ _ (proj1 F))) (proj1 (proj2 F)) O T)).
Qed.
End ExLoadAgIssue.
