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
From Huma Require Import HumaDutStateNextGrant HumaDutStateNextWindow HumaDutReadRoute HumaDutTrapLogic.
Module StateNextDepth.
Import StateNextGrant.
Definition requests k := nth k [
 L 174999 392 7; L 175085 415 12; L 175148 428 94; L 175209 445 892;
 L 175273 456 39; L 175335 470 679; L 175397 482 587; L 175459 501 109] none.
Definition room k := L (nth k [175049;175117;175179;175241;175305;175367;175430;175480] 0) 67 (394+k).
Definition depth st := (word st 256300-StateNextWindow.head st) mod 128.
Lemma controls k : (k<8)%nat ->
  atwidth (requests k) 1 /\
  drives (room k) 1 (VExprBinOp VBinGt (node 213481) (RV.lit 7 (Z.of_nat k))) /\
  drives (available (line k)) 1 (VExprBinOp VBinBAnd (op (requests k)) (op (room k))).
Proof. do 8 (destruct k;[intro;vm_compute;repeat constructor|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma depth_pin : good d st 7 (node 213481) (depth st).
Proof.
  assert (D:drives (L 213481 16 642) 7 (VExprBinOp VBinSub (node 256300) (node 256171)))
    by (vm_compute;reflexivity).
  destruct (PhysicalPc.get d st H 256300 7 863 218 ltac:(vm_compute;auto)) as [X A].
  destruct (PhysicalPc.get d st H 256171 7 863 89 ltac:(vm_compute;auto)) as [Y B].
  split;[apply Z.mod_pos_bound;lia|]. apply (compute _ _ H _ _ _ _ _ _ D).
  change (ev d st (node 256300)=value 7 (word st 256300)) in A.
  change (ev d st (node 256171)=value 7 (word st 256171)) in B.
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,B. rewrite A,B.
  change (value 7 (Z.land (((word st 256300 mod 2^7 - word st 256171 mod 2^7) mod 2^7) mod 2^7) (Z.ones 7))
          = value 7 ((word st 256300-word st 256171) mod 2^7)).
  rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small _ _ X), (Z.mod_small _ _ Y) by lia.
  reflexivity.
Qed.
Lemma room_pin k : (k<8)%nat -> PhysicalGuard.read d st (id (room k)) (Z.gtb (depth st) (Z.of_nat k)).
Proof.
  intro K. destruct (controls k K) as [_ [D _]].
  apply (compute _ _ H _ _ _ _ _ _ D). destruct depth_pin as [V A].
  unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in A. rewrite A.
  change (value 1 (Z.land ((Z.b2z (Z.gtb (depth st mod 2^7) (Z.of_nat k mod 2^7)) mod 2) mod 2) 1) =
          value 1 (Z.b2z (Z.gtb (depth st) (Z.of_nat k)))).
  rewrite (Z.mod_small _ _ V), (Z.mod_small (Z.of_nat k) (2^7) ltac:(lia)).
  destruct (Z.gtb _ _);reflexivity.
Qed.
Theorem in_range k : (k<8)%nat -> flag st (id (available (line k)))=true ->
  Z.of_nat k < depth st < 128.
Proof.
  intros K F. destruct (controls _ K) as [A [_ D]].
  pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ D (tap_bit _ _ H _ _ _ A) (room_pin _ K)) as G.
  rewrite (ReadRoute.bit_value _ _ _ _ G) in F.
  apply andb_true_iff in F as [_ V]. apply Z.gtb_lt in V.
  exact (conj V (proj2 (proj1 depth_pin))).
Qed.
End Circuit.
End StateNextDepth.
