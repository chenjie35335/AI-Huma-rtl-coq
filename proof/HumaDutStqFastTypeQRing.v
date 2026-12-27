From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace
 HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQOrigin HumaDutNpcNextGates HumaDutNpcNextExpect
 HumaDutNpcNextCarry HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb
 HumaDutSqNextFields HumaDutSqNextEntries HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.

From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray.



From Huma Require Import HumaDutRobDoneDispatch.
From Huma Require Import HumaDutRobDoneSend.

From Huma Require HumaStoreChecker.

From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.



From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity.
From Huma Require Import HumaDutNpcNextPacket HumaDutNpcDeepLaunch HumaDutNpcDeepRelay
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextDispatch.

From Huma Require Import HumaDutRobDoneStep HumaDutRobDoneOrigin HumaDutRobDoneSpan
 HumaDutRobDoneOccupancy HumaDutSqPrefix.
Module StqFastTypeQRing.
Import RobOccupancy RobCapacity RobProgress.
Definition idx st x:=Z.to_nat (address st x).
Definition age st n:=(Z.of_nat n-RobCursor.head st) mod 128.
Definition row st n:=NpcNextDispatch.ty st n mod 32.
Definition store st x:=row st (idx st x)=?6.
Definition prefix st x:=RobTally.tally (fun i=>store st (Z.of_nat i)) (Z.to_nat x).
Definition holds st next :=
 RobCursor.head next=RobHeadStep.moved st /\ valid st /\ bounded st /\
 (forall x,0<=x<Done.count st -> row next (idx st x)=row st (idx st x)).
Definition edge st next := holds st next /\
 (forall i,RobEnqueue.active st i -> row next (idx st (Done.count st+RobEnqueue.rank st i))=StqFastTypeQOrigin.kind st i).
Lemma length st x : 0<=address st x<128.
Proof. unfold address. apply Z.mod_pos_bound;lia. Qed.
Lemma index st x : (idx st x<128)%nat /\ Z.of_nat (idx st x)=address st x.
Proof. pose proof (length st x). unfold idx. lia. Qed.
Lemma relative st x : 0<=x<128 -> age st (idx st x)=x.
Proof. intro X. unfold age. rewrite (proj2 (index _ _)). unfold address.
 rewrite Zminus_mod_idemp_l,Z.add_simpl_l,Z.mod_small by lia. reflexivity. Qed.
Lemma zero st : prefix st 0=0.
Proof. reflexivity. Qed.
Lemma grow st x : 0<=x -> prefix st (x+1)=prefix st x+Z.b2z (store st x).
Proof.
 intro X. unfold prefix. replace (Z.to_nat (x+1)) with (S (Z.to_nat x)) by lia.
 cbn [RobTally.tally]. now rewrite Z2Nat.id by lia.
Qed.
Lemma moved st next x : holds st next -> 0<=x -> used st+x<=Done.count st ->
 prefix next x=prefix st (used st+x)-prefix st (used st).
Proof.
 intros [M [V [B F]]] X Y. unfold bounded in B.
 replace x with (Z.of_nat (Z.to_nat x)) in * by lia. induction (Z.to_nat x) as [|k IH].
 - change (Z.of_nat O) with 0. rewrite zero,Z.add_0_r. lia.
 - rewrite Nat2Z.inj_succ in *. unfold Z.succ in *. rewrite Z.add_assoc in Y |- *.
   rewrite grow by lia. rewrite (grow st (used st+Z.of_nat k)) by lia.
   specialize (IH ltac:(lia) ltac:(lia)). unfold store. unfold idx at 1.
   rewrite (RobOrigin.move _ _ _ M). fold (idx st (used st+Z.of_nat k)). rewrite F by lia. lia.
Qed.
Lemma appended st next i : edge st next -> (i<=8)%nat ->
 prefix next (Done.count st-used st+RobEnqueue.rank st i)=
 prefix st (Done.count st)-prefix st (used st)+
 RobTally.tally (fun k=>RobTally.take st k && (StqFastTypeQOrigin.kind st k=?6)) i.
Proof.
 intros [C A] I. destruct C as [M [V [B F]]]. pose proof B as R. unfold bounded in R.
 induction i as [|i IH].
 - change (RobEnqueue.rank st O) with 0. rewrite Z.add_0_r.
   rewrite (moved st next (Done.count st-used st) (conj M (conj V (conj B F))) ltac:(lia) ltac:(lia)).
   cbn [RobTally.tally]. replace (used st+(Done.count st-used st)) with (Done.count st) by lia. lia.
 - specialize (IH ltac:(lia)). unfold RobEnqueue.rank in *. cbn [RobTally.tally].
   destruct (RobTally.take st i) eqn:E;cbn [Z.b2z andb].
   + pose proof (RobTally.range (RobTally.take st) i) as N.
     rewrite Z.add_assoc,grow by lia. unfold store. unfold idx at 1. rewrite (RobOrigin.move _ _ _ M).
     replace (used st+(Done.count st-used st+RobTally.tally (RobTally.take st) i)) with
       (Done.count st+RobEnqueue.rank st i) by (unfold RobEnqueue.rank;lia).
     fold (idx st (Done.count st+RobEnqueue.rank st i)). specialize (A i (conj (A:=(i<8)%nat) ltac:(lia) E)). fold (RobEnqueue.rank st i) in A. rewrite A. lia.
   + now rewrite !Z.add_0_r.
Qed.
End StqFastTypeQRing.
