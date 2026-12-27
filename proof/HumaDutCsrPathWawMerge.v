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
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecZero HumaDutSpecFlush HumaDutSpecTimeline HumaDutSpecCheckpoint
 HumaDutSpecAnchor HumaDutSpecMap HumaDutSpecLast HumaDutWbRobRetained.
From Huma Require Import HumaDutSpecBank0 HumaDutSpecChoose HumaDutSpecRegister HumaDutSpecRestore HumaDutSpecSnapshot HumaDutSpecClock HumaDutMoveSample HumaDutGprPermitPins HumaDutStateNextPriority.
Import StateNextMap MatchTree.
From Huma Require Import HumaDutSpecSavePins.
Import SpecSavePins.
From Huma Require Import HumaDutSpecSaveWires HumaDutSpecSavePort.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutResult HumaDutResultCheck HumaDutCsrPathOldLaunch.
From Huma Require Import HumaDutCsrPathWawPins HumaDutStateNextExclusive.
From Huma Require Import HumaDutCsrPathWawSelect HumaDutGprPositiveBit.
Module CsrPathWawMerge.
Import CsrPathWawPins.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Variable i j:nat.
Hypothesis I:(i<8)%nat.
Hypothesis J:(j<i)%nat.
Hypothesis S0:word st (id (vec i 0))=2^Z.of_nat (7-j).
Let v:=SpecMap.fresh_tag st j.
Let m:=(7-j)%nat.
Lemma leaf k:(k<8)%nat -> good d st 7 (op (ls i k)) (if Nat.eqb k m then v else 0).
Proof.
 intros K. destruct (CsrPathWawPins.wires _ I) as (_&_&D&_&_&A&_).
 assert (T:Z.testbit (word st (id (vec i 0))) (Z.of_nat k)=Nat.eqb k m).
 { rewrite S0. destruct (Nat.eqb_spec k m) as [->|N].
   - apply Z.pow2_bits_true;lia.
   - apply Z.pow2_bits_false. unfold m in N. lia. }
 pose proof (GprPositiveBit.tap _ _ H _ 8 (Z.of_nat k) _ (width_of _ _ _ D) ltac:(lia) ltac:(lia) T) as B.
 assert (G:exists z,good d st 7 (data i k) z /\ (k=m -> z=v)).
 { unfold data. destruct (Nat.ltb_spec (7-k) i) as [Y|Y].
   - destruct (StateNextInput.ports_ok (7-k) ltac:(lia)) as (_&_&_&_&U&_).
     exists (SpecMap.fresh_tag st (7-k)). split;[exact (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ U))|].
     intros ->. unfold m. replace (7-(7-j))%nat with j by lia. reflexivity.
   - exists 0. split;[split;[lia|reflexivity]|unfold m;lia]. }
 destruct G as (z&G&E). pose proof (StateNextMerge.masked_pin _ _ H _ _ _ _ _ (A _ K) G B) as R.
 destruct (Nat.eqb_spec k m) as [Y|Y];[rewrite (E Y) in R|];exact R.
Qed.
Lemma partial k:(k<8)%nat -> good d st 7 (op (sum i k)) (if Nat.leb m k then v else 0).
Proof.
 induction k as [|k IH];intro K.
 - replace (Nat.leb m 0) with (Nat.eqb 0 m) by (destruct m;reflexivity). exact (leaf O K).
 - destruct (CsrPathWawPins.wires _ I) as (_&_&_&_&_&_&U).
   pose proof (StateNextMerge.merge_pin _ _ H _ _ _ _ _ (U k ltac:(lia)) (IH ltac:(lia)) (leaf _ K)) as R.
   assert (A:(if Nat.leb m k then v else 0)=0 \/ (if Nat.eqb (S k) m then v else 0)=0).
   { destruct (Nat.leb_spec m k),(Nat.eqb_spec (S k) m);auto;lia. }
   specialize (R A). cbn [sum].
   destruct (Nat.leb_spec m k),(Nat.eqb_spec (S k) m),(Nat.leb_spec m (S k));try lia;
   rewrite ?Z.add_0_l,?Z.add_0_r in R;exact R.
Qed.
Lemma result:CsrPathOldLaunch.bypass st i=SpecTimeline.allocation st j.
Proof.
 pose proof (partial 7 ltac:(lia)) as X.
 rewrite (proj2 (Nat.leb_le m 7) ltac:(unfold m;lia)) in X.
 change (word st (id (signal i))=SpecTimeline.allocation st j).
 rewrite <- (proj2 (proj2 (CsrPathWawSelect.layout _ I))), (MatchFtqBus.same _ _ _ _ _ X).
 exact (SpecTimeline.source _ _ j H ltac:(lia)).
Qed.
End Run.
Theorem source d st i: observed d st -> (i<8)%nat -> CsrPathOldLaunch.hit st i=true ->
 exists j,(j<i)%nat /\ flag st (id (producer j))=true /\
 CsrPathOldLaunch.bypass st i=SpecTimeline.allocation st j.
Proof.
 intros H I X. destruct (CsrPathWawSelect.select _ _ H _ I X) as (j&J&A&F).
 exists j. exact (conj J (conj F (result _ _ H _ _ I J A))).
Qed.
End CsrPathWawMerge.
