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
From Huma Require Import HumaDutStateNextExclusive HumaDutResultCheck HumaDutResult.
From Huma Require Import HumaDutCsrPathFreeChoice HumaDutCsrPathSnapSelect.
Module CsrPathSnapEnable.
Import StateNextPriority CsrPathFreeChoice.
Definition en q:=SpecRegister.enable (SpecRegister.row q).
Definition any q:=VExprUniOp VUniOr (expr (bundle q)).
Lemma wired q:(q<32)%nat -> drives (en q) 1 (any q).
Proof.
 assert (C:(let f:=ResultCheck.cache ps in forallb (fun q=>ResultCheck.drives_b f (cvt (en q)) 1 (any q)) (seq 0 32))=true)
   by (vm_compute;reflexivity).
 intro Q. cbv zeta in C. apply forallb_forall with (x:=q) in C;[|apply in_seq;lia].
 exact (ResultCheck.drives_ok _ _ _ _ C).
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma granted q:(q<32)%nat -> flag st (id (en q))=true ->
 exists i,(i<8)%nat /\ selected st q i=true.
Proof.
 intros Q0 F. destruct (wiring _ Q0) as (W&Inv&Inc&D).
 pose proof (MatchTree.evaluate _ _ _ H W) as G.
 set (z:=contents st (bundle q)).
 change (good d st 8 (expr (bundle q)) z) in G.
 pose proof G as [B Q]. change (0<=z<256) in B.
 unfold inv in Inv. unfold incr in Inc. unfold mask in D.
  assert (I : ev d st (op (pin q 9)) = value 8 (255-z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inv).
    apply resize_same;[lia|change (0<=255-z<256);lia|].
    pose proof (resize_same d st 8 _ _ ltac:(lia) B Q) as V.
    unfold ev in *. cbn [evalExpr]. now rewrite V. }
  assert (A : ev d st (op (pin q 8)) = value 8 (inc z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inc). unfold ev,RV.resize,RV.cast in *.
    cbn [evalExpr sfbits]. rewrite I.
    change (value 8 (Z.land (((255-z) mod 256 + 1) mod 256 mod 256) 255) = value 8 (inc z)).
    rewrite (Z.mod_small (255-z) 256 ltac:(lia)),Zmod_mod.
    change (value 8 (Z.land (inc z) (Z.ones 8)) = value 8 (inc z)).
    unfold inc. rewrite Z.land_ones by lia. now rewrite Zmod_mod. }
  assert (X:word st (id (ctl q))=firstbit z).
  { apply (StateNextOnehot.band _ _ H _ _ _ _ _ D G).
  split;[apply Z.mod_pos_bound;lia|exact A]. }

 assert (R:PhysicalGuard.read d st (id (en q)) (negb (z =? 0))).
 { apply (compute _ _ H _ _ _ _ _ _ (wired _ Q0)).
   unfold any,ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite Q.
   change (value 1 (Z.land ((Z.b2z (negb (z mod 256 =? 0)) mod 2) mod 2) 1) =
      value 1 (Z.b2z (negb (z =? 0)))).
   rewrite (Z.mod_small _ _ B). destruct (z =? 0);reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ R) in F. apply negb_true_iff,Z.eqb_neq in F.
 pose proof (proj1 (forallb_forall _ _) CsrPathSnapSelect.cert (Z.to_nat z) ltac:(apply in_seq;lia)) as V.
 apply existsb_exists in V as (k&K&Y). apply in_seq in K. apply Z.eqb_eq in Y. rewrite Z2Nat.id in Y by lia.
 exists k. split;[lia|]. apply Z.eqb_eq.
 change (bitSlice (word st (id (ctl q))) (Z.of_nat k) (Z.of_nat k+1)=1).
 rewrite X,Y,bitSlice_alt by lia. unfold bitSlice'. replace (Z.of_nat k+1-Z.of_nat k) with 1 by lia.
 apply Z.testbit_true;[lia|apply Z.pow2_bits_true;lia].
Qed.
End Circuit.
End CsrPathSnapEnable.
