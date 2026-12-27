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
From Huma Require Import HumaDutStateNextGrant HumaDutStateNextMuxTree HumaDutStateNextArray.
Module StateNextWindow.
Import MatchTree StateNextArray StateNextMuxTree.
Local Opaque array.
Definition head st := word st 256171.
Definition address st k := (head st+Z.of_nat k) mod 128.
Definition ptr k := L (213483+2*Z.of_nat k) 16 (643+k).
Definition port k := VExprBinOp VBinShr (expr array) (VExprBinOp VBinMul (op (ptr k)) (RV.num 7)).
Lemma wires k : (k<8)%nat ->
  drives (ptr k) 7 (VExprBinOp VBinAdd (node 256171) (RV.lit 7 (Z.of_nat k))) /\
  drives (window k) 7 (port k).
Proof. do 8 (destruct k;[intro;vm_compute;split;reflexivity|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma address_pin k : (k<8)%nat -> good d st 7 (op (ptr k)) (address st k).
Proof.
  intro K. destruct (PhysicalPc.get d st H 256171 7 863 89 ltac:(vm_compute;auto)) as [X A].
  split;[apply Z.mod_pos_bound;lia|].
  apply (compute _ _ H _ _ _ _ _ _ (proj1 (wires k K))).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. change (ev d st (node 256171)=value 7 (word st 256171)) in A. unfold ev in A. rewrite A.
  change (value 7 (Z.land (((word st 256171 mod 2^7 + Z.of_nat k mod 2^7) mod 2^7) mod 2^7) (Z.ones 7))
          = value 7 ((word st 256171+Z.of_nat k) mod 2^7)).
  rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small _ _ X), (Z.mod_small (Z.of_nat k) (2^7)) by lia.
  reflexivity.
Qed.
Lemma shift k q :
  good d st 7 (op (ptr k)) q ->
  ev d st (RV.resize 7 (port k)) = value 7 (data st q).
Proof.
  intros [Q L]. pose proof (evaluate _ _ _ H layout) as A.
  rewrite width in A. destruct A as [B A].
  rewrite <- (read d st q H Q).
  unfold ev,RV.resize,RV.cast,port in *. cbn [evalExpr sfbits]. rewrite A,L.
  change (Sret (HMapBits (szBAnd
    (Build_SZ (Z.shiftr (contents st array mod 2^896)
      (((q mod 2^7)*7) mod 2^32) mod 2^7) 7 false)
    (Build_SZ (2^7-1) 7 false))) =
    value 7 (MatchExtract.cut (contents st array) (q*7) 7)).
  rewrite (Z.mod_small _ _ Q),(Z.mod_small (q*7) (2^32) ltac:(lia)),(Z.mod_small _ _ B).
  rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia).
  unfold MatchExtract.cut,StqWrite.cut. rewrite bitSlice_alt by lia. unfold bitSlice'.
  rewrite Z.shiftr_div_pow2 by lia. replace (q*7+7-q*7) with 7 by lia. reflexivity.
Qed.
Theorem selected k : (k<8)%nat -> tag st k=data st (address st k).
Proof.
  intro K. pose proof (address_pin _ K) as P.
  destruct (fields _ (proj1 P)) as [_ T].
  unfold tag. apply (MatchFtqBus.same d st _ 7 _).
  split;[exact (proj1 (good_tap d st H 7 _ ltac:(lia) T))|].
  exact (compute _ _ H _ _ _ _ _ _ (proj2 (wires _ K)) (shift _ _ P)).
Qed.
End Circuit.
End StateNextWindow.
