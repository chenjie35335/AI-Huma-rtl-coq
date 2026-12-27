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
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutExLoadBits HumaDutStqFastTypeScMask HumaDutStqFastTypeScEncoder
 HumaDutStqFastTypeScPrefix HumaDutStqFastTypeScGrow HumaDutStqFastTypeScShift.
From Huma Require Import HumaDutStqFastTypeQWbMask HumaDutStqFastTypeQWbEncode HumaDutStqFastTypeQValid.
From Huma Require Import HumaDutStqFastTypeQWbPrefix HumaDutStqFastTypeQWbBank HumaDutStqFastTypeQWbLive
 HumaDutStqFastTypeQWbRotate HumaDutMemReadyStore HumaDutSqCursor.
Module StqFastTypeQWbPort.
Import StqFastTypeScGrow ExLoadBits StqFastTypeQWbMask StqFastTypeQWbPrefix.
Definition spot i:=nth i [(ReadZero.L 95462 403 361);(ReadZero.L 95463 436 934);(ReadZero.L 95464 463 219)] (ReadZero.L 0 0 0).
Lemma pins j : (j<3)%nat ->
 atwidth (encoder j) 6 /\ drives (spot j) 6 (VExprBinOp VBinAdd (op (encoder j)) (node 247224)) /\
 forall st,StqFastTypeQValid.target st j=word st (id (spot j)).
Proof. intro J. do 3 (destruct j;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma earlier j i : (j<2)%nat -> 0<=i<64 ->
 Z.testbit (request st (S j)) i=true -> Z.testbit (request st j) i=true.
Proof.
 intros J I. set (k:=match j with O=>ReadZero.L 94938 160 317|_=>ReadZero.L 95016 217 134 end).
 assert (P:atwidth k 64 /\ drives (start_pin (S j)) 64 (both (source j) (op k))).
 { unfold k. do 2 (destruct j;[vm_compute;repeat constructor;discriminate|]);lia. }
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (proj1 P)) as U.
 pose proof (drive d st H _ 64 _ _ ltac:(lia) (proj2 P) (conjunction _ _ _ _ _ _ _
   (raw_value _ _ H j ltac:(lia)) (from_good d st 64 (op k) _ U)) i I) as V.
 unfold test in V. rewrite Z.mod_pow2_bits_low in V by lia. unfold request at 1.
 rewrite V. intro X. exact (proj1 (andb_prop _ _ X)).
Qed.
Lemma raw j i : (j<3)%nat -> 0<=i<64 ->
 Z.testbit (request st j) i=true -> Z.testbit (word st 94786) i=true.
Proof.
 intros J I. induction j as [|j IH];[trivial|]. intro X. exact (IH ltac:(lia) (earlier j i ltac:(lia) I X)).
Qed.
Lemma add j : (j<3)%nat ->
 StqFastTypeQValid.target st j=(word st (id (encoder j))+StqFastTypeQWbRotate.head st) mod 64.
Proof.
 intro J. destruct (pins _ J) as [W [D R]]. rewrite R.
 pose proof (SqCursor.add6 d st H (Stq.Pin (id (spot j)) (ReadZero.page (spot j)) (idx (spot j)))
   (op (encoder j)) (node 247224) _ _ D
   (proj2 (PhysicalPc.get d st H _ _ _ _ W))
   (proj2 (PhysicalPc.get d st H 247224 6 856 714 ltac:(vm_compute;auto)))) as X.
 exact (Stq.result d st H (Stq.Pin (id (spot j)) (ReadZero.page (spot j)) (idx (spot j))) 6
  (VExprBinOp VBinAdd (op (encoder j)) (node 247224)) _ D X).
Qed.
Theorem selected j : (j<3)%nat -> StqFastTypeQValid.ready st j=true ->
 let q:=StqFastTypeQValid.target st j in MemReadyStore.live st q=true /\ StqTrace.ff st q 24 1=1.
Proof.
 intros J R q. destruct (scheduled _ _ H j J R) as [I X].
 pose proof (raw j _ J I X) as V. rewrite (StqFastTypeQWbRotate.rotate _ _ H _ I),<-(add j J) in V.
 fold q in V. assert (Q:0<=q<64) by (unfold q;rewrite add by lia;apply Z.mod_pos_bound;lia).
 rewrite <- (Z2Nat.id _ (proj1 Q)) in V |- *. exact (StqFastTypeQWbLive.eligible _ _ H (Z.to_nat q) ltac:(lia) V).
Qed.
End Logic.
End StqFastTypeQWbPort.
