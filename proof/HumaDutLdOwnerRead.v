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
Module LdOwnerRead.
Definition ff q d := ExLoadArray.base q + d.
Definition index st q := word st (ff q 14) mod 128.
Definition owner_flag st q := word st (ff q 13) mod 2.
Definition observed_vio st q := word st (ff q 22) mod 2 =? 1.
Definition observed_second st q := word st (ff q 17) mod 2 =? 1.
Definition linked r (s:ExLoadObserver.lane) :=
 id (packet r) = ReadZero.id (ExLoadResponse.entry (fst (fst s))).
Lemma links : Forall2 linked ports ExLoadFinal.sources.
Proof. repeat constructor. Qed.
Lemma found st ss rs xs :
 Forall2 linked rs ss -> Forall2 (ExLoadObserver.metadata st) ss xs ->
 forall r, In r rs ->
 exists q, 0<=q<64 /\ word st (id (packet r)) = ExLoadArray.item st q.
Proof.
 intros P. revert xs. induction P as [|a b l m J K IH];intros xs R r T;[contradiction|].
 inversion R as [|? ? ? ? W Y];subst.
 destruct T as [E|T];[subst r|now apply (IH _ Y)].
 destruct W as [B [D _]]. exists (ExLoadQueue.address st (snd b)).
 split;[exact B|]. unfold linked in J. now rewrite J.
Qed.
Definition valid q := ExLoadArray.field_at q 7 17 1 && ExLoadArray.field_at q 8 22 1.
Lemma verified : forallb (fun n => valid (Z.of_nat n)) (seq 0 64) = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque ExLoadArray.item ExLoadArray.base.
Lemma decoded st q r : 0<=q<64 ->
 word st (id (packet r)) = ExLoadArray.item st q ->
 rob_tag st r = index st q /\ field_bit st r 7 = observed_second st q /\
 field_bit st r 8 = observed_vio st q.
Proof.
 intros B T. pose proof (ExLoadArray.fields q B) as D.
 unfold ExLoadArray.layout in D. rewrite !andb_true_iff in D.
 destruct D as [[[[[[[[A _] _] _] _] _] _] _] _].
 pose proof (proj1 (forallb_forall _ _) verified (Z.to_nat q) (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as C.
 cbv beta in C. rewrite Z2Nat.id in C by lia. unfold valid in C. rewrite andb_true_iff in C.
 destruct C as [X Y]. unfold rob_tag,field_bit,grab. rewrite T.
 split;[exact (ExLoadArray.field_value st q _ _ _ 7 B A ltac:(lia) ltac:(lia))|].
 split;apply (f_equal (fun v => v =? 1)).
 - exact (ExLoadArray.field_value st q _ _ _ 1 B X ltac:(lia) ltac:(lia)).
 - exact (ExLoadArray.field_value st q _ _ _ 1 B Y ltac:(lia) ltac:(lia)).
Qed.
Theorem on_trace start0 env snapshots j r :
 DutTrace.legal start0 env snapshots j -> In r ports ->
 let st := fst (snapshots j) in exists q, 0<=q<64 /\
 rob_tag st r = index st q /\ field_bit st r 7 = observed_second st q /\
 field_bit st r 8 = observed_vio st q.
Proof.
 intros L I st. destruct (found st _ _ _ links (ExLoadObserver.on_trace _ _ _ _ L) _ I) as [q [B V]].
 exists q. exact (conj B (decoded st q r B V)).
Qed.
End LdOwnerRead.
