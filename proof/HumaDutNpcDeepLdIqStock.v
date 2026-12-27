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
From Huma Require Import HumaDutNpcDeepLdPickMask HumaDutNpcDeepLdPickEncode HumaDutStqFastTypeQValid.
From Huma Require Import HumaDutResultCheck HumaDutNpcBankCheck.

From Huma Require Import HumaDutNpcDeepLdState HumaDutLdOwnerRead HumaDutPc.

From Huma Require Import HumaDutNpcDeepLdIqEmpty.
Module NpcDeepLdIqStock.
Import NpcDeepLdIqEmpty ExLoadBits StqFastTypeScPrefix.
Lemma checked:ArbBus.valid empty /\ ArbBus.valid lower.
Proof. split;apply banks;cbn;lia. Qed.
Lemma entry q:0<=q<64 ->
 ArbBus.field empty q 1=Some (Some (whole (Z.to_nat q))) /\
 ArbBus.field lower q 1=Some (match Z.to_nat q with O=>None | S n=>Some (whole n) end).
Proof.
 intros Q. replace q with (Z.of_nat (Z.to_nat q)) at 1 3 by lia.
 assert (N:(Z.to_nat q<64)%nat) by lia. revert N. generalize (Z.to_nat q). intros n N.
 do 64 (destruct n;[split;reflexivity|]);lia.
Qed.
Definition first:=(L 157641 57 160).
Definition pool st:=ArbBus.val st empty.
Lemma widths:ArbBus.width empty=64 /\ ArbBus.width lower=64.
Proof. unfold empty,lower. rewrite !width. split;reflexivity. Qed.
Local Opaque empty lower.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma pick q:0<=q<64 -> Z.testbit (pool st) q=flag st (id (r (Z.to_nat q))).
Proof.
 intro Q. pose proof (ArbBus.slice _ _ _ q 1 _ H (proj1 checked) (proj1 Q) ltac:(lia)
    ltac:(rewrite (proj1 widths);lia) (proj1 (entry _ Q))) as F.
 apply (f_equal (fun z=>z=?1)) in F. unfold StqWrite.cut in F. cbn beta in F.
 rewrite Reclaim.extract in F by lia. exact F.
Qed.
Lemma shifted q:0<=q<64 -> Z.testbit (ArbBus.val st lower) q=Z.testbit (pool st) (q-1).
Proof.
 intro Q. pose proof (ArbBus.slice _ _ _ q 1 _ H (proj2 checked) (proj1 Q) ltac:(lia)
    ltac:(rewrite (proj2 widths);lia) (proj2 (entry _ Q))) as F.
 apply (f_equal (fun z=>z=?1)) in F. unfold StqWrite.cut in F. cbn beta in F.
 rewrite Reclaim.extract in F by lia.
 destruct (Z.to_nat q) as [|n] eqn:N.
 - rewrite (Z.testbit_neg_r (pool st)) by lia. exact F.
 - rewrite pick by lia. replace (Z.to_nat (q-1)) with n by lia. exact F.
Qed.
Lemma member q:0<=q<64 -> Z.testbit (pool st) q=true -> NpcDeepLdState.busy st q=false.
Proof.
 intro Q. rewrite pick by lia. set (n:=Z.to_nat q).
 destruct (pins n ltac:(unfold n;lia)) as (A&B&D). unfold n in A. rewrite Z2Nat.id in A by lia. fold n in A.
 destruct (PhysicalPc.get _ _ H _ _ _ _ B) as [X V].
 assert (R:PhysicalGuard.read d st (id (r n)) (word st (id (pin n))=?0)).
 { apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold rd in V. rewrite V. set (x:=word st (id (pin n))) in *.
   change (0<=x<16) in X. replace x with (Z.of_nat (Z.to_nat x)) by lia.
   assert (I:(Z.to_nat x<16)%nat) by lia. revert I. generalize (Z.to_nat x). intros i J. do 16 (destruct i;[reflexivity|]);lia. }
 rewrite (ReadRoute.bit_value _ _ _ _ R),A. intro W. unfold NpcDeepLdState.busy. rewrite W;reflexivity.
Qed.
Lemma raw : models d st 64 (ArbBus.expr empty) (test (pool st mod 2^64)).
Proof.
 pose proof (ArbBus.evaluate _ _ _ H (proj1 checked)) as D.
 rewrite (proj1 widths) in D. fold (pool st) in D.
 rewrite (Z.mod_small _ _ (proj1 D)). exact (from_good _ _ _ _ _ D).
Qed.
Local Transparent empty lower.
Lemma wiring:drives first 64 (either (ArbBus.expr empty) (ArbBus.expr lower)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque empty lower.
Lemma seed:span (pool st) 2 (word st (id first)).
Proof.
 pose proof (ArbBus.evaluate _ _ _ H (proj2 checked)) as D.
 rewrite (proj2 widths) in D.
 pose proof (drive _ _ H _ 64 _ _ ltac:(lia) wiring (disjunction _ _ _ _ _ _ _ raw (from_good _ _ _ _ _ D))) as R.
 intros i I. rewrite R by lia. unfold test. rewrite Z.mod_pow2_bits_low,shifted,orb_true_iff by lia.
 split.
 - intros [A|A];[exists i;repeat split;try lia;auto|]. assert (W:i>=1) by (destruct (Z_lt_ge_dec (i-1) 0);[rewrite Z.testbit_neg_r in A by lia;discriminate|lia]).
   exists (i-1);repeat split;try lia;auto.
 - intros (k&K&Y&T). destruct (Z.eq_dec k i) as [->|J];[left;exact T|right]. replace (i-1) with k by lia. exact T.
Qed.
End Net.
End NpcDeepLdIqStock.
