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
From Huma Require Import HumaDutStateNextMux HumaDutStateNextArray HumaDutStateNextWindow HumaDutStateNextDepth.
From Huma Require Import HumaDutResetOffers HumaDutResetDispatch HumaDutResetRename HumaDutArbBus HumaDutNpcNextCache HumaDutRobDoneOffers HumaDutRobDoneSpan HumaDutRobDoneTally HumaDutCsrIrq.
From Huma Require Import HumaDutCsrPathFreeOffer HumaDutStateNextPriority HumaDutStateNextBalance.
From Huma Require Import HumaDutCsrPathFreeValid HumaDutCsrPathFreeBlock.
From Huma Require Import HumaDutCsrPathFreeBits HumaDutCsrPathFreeOrigin HumaDutGprPermitFlow.
From Huma Require Import HumaDutCsrPathFreeReq HumaDutStateNextExclusive HumaDutCsrPathFreeTag.
From Huma Require Import HumaDutCsrPathFreeFire HumaDutStateNextPushRank.
From Huma Require Import HumaDutCsrPathFreeSum HumaDutStateNextReusedTag.
From Huma Require Import HumaDutGprPermitPins.
Module CsrPathFreePrefix.
Import CsrPathFreeFire StateNextWindow.
Definition sumline m i :=
 let l:=CsrPathFreeSum.sum i in
 let r:=218445+9*Z.of_nat m+Z.of_nat i in
 L (if r<?218456 then r else r+1) (ReadZero.page l) (idx l+S m).
Definition partial m i:= match i with O=>RV.lit 4 0 | S j=>op (sumline m j) end.
Definition carry m i:=if Nat.leb i m then CsrPathFreeSum.carry i else RV.lit 4 0.
Definition top m:=sumline m 8.
Definition port m:=L (id (top m)) 575 (22+m).
Definition add m i:=VExprBinOp VBinAdd (partial m i) (carry m i).
Definition plus m:=VExprBinOp VBinAdd (node 256171) (join 7 4 (RV.lit 3 0) (partial m 8)).
Lemma tested:(let f:=WbRobMask.cache [537;539;540;543;564;568;570;573]%nat in forallb (fun k=>forallb (fun j=>GprPermitFast.drives_b f (sumline k j) 4 (add k j)) (seq 0 8)) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma cells_ok m i:(m<8)%nat -> (i<8)%nat ->
 drives (sumline m i) 4 (add m i).
Proof.
 pose proof tested as A. cbv zeta in A. intros M I. apply forallb_forall with (x:=m) in A;[|apply in_seq;lia].
 apply forallb_forall with (x:=i) in A;[|apply in_seq;lia].
 apply GprPermitFast.drives_ok in A. unfold WbRobMask.eqn_at in A.
 now rewrite WbRobMask.cache_ok in A.
Qed.
Lemma ports m:(m<8)%nat -> drives (port m) 7 (plus m).
Proof. intro M. do 8 (destruct m;[vm_compute;reflexivity|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Variable m:nat.
Hypothesis M:(m<8)%nat.
Definition counted i := Nat.leb i m && used st i.
Lemma value_carry i:(i<8)%nat -> ev d st (carry m i)=value 4 (Z.b2z (counted i)).
Proof.
 intro I. unfold carry,counted. destruct (Nat.leb i m);[|reflexivity].
 pose proof (tap_bit d st H _ _ _ (width_of _ _ _ (proj2 (proj2 (proj2 (CsrPathFreeFire.wires _ I)))))) as U.
 pose proof (StateNextPushRank.widen d st 3 1 _ _ ltac:(lia) ltac:(lia)
   (CsrPathFreeOffer.as_good _ _ _ _ U)) as V.
 exact V.
Qed.
Lemma count i:(i<=8)%nat -> good d st 4 (partial m i) (RobTally.tally counted i).
Proof.
 induction i as [|i IH];intro I;[split;[cbn [RobTally.tally];lia|reflexivity]|].
 destruct (IH ltac:(lia)) as [X A].
 pose proof (cells_ok m i M I) as D. pose proof (value_carry i I) as V.
 assert (K:0<=RobTally.tally counted (S i)<2^4) by (pose proof (RobTally.range counted (S i));lia).
 split;[exact K|]. apply (compute _ _ H _ _ _ _ _ _ D).
 apply Pack.resize_same;[lia|exact K|]. unfold ev,add. cbn [evalExpr]. unfold ev in A,V. rewrite A,V.
 set (x:=RobTally.tally counted i) in *. set (y:=Z.b2z (counted i)).
 assert (Y:0<=y<2^4) by (unfold y;destruct (counted i);cbn;lia).
 change (value 4 (x mod 2^4 + y mod 2^4)=value 4 (x+y)).
 now rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y).
Qed.
Lemma advanced: word st (id (port m))=(head st+RobTally.tally counted 8) mod 128.
Proof.
 pose proof (count 8 ltac:(lia)) as G.
 pose proof (StateNextPushRank.widen d st 3 4 _ _ ltac:(lia) ltac:(lia) G) as V.
 destruct (PhysicalPc.get d st H 256171 7 863 89 ltac:(vm_compute;auto)) as [X A].
 change (ev d st (node 256171)=value 7 (word st 256171)) in A.
 change (0<=word st 256171<128) in X.
 pose proof (ports _ M) as T.
 assert (Y:0<=RobTally.tally counted 8<128) by (destruct G;lia).
 assert (R:rd d st (id (port m))=value 7 ((head st+RobTally.tally counted 8) mod 128)).
 { apply (compute _ _ H _ _ _ _ _ _ T). unfold plus,ev,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in V,A. change (3+4) with 7 in V. rewrite A,V.
   change (value 7 (Z.land (((word st 256171 mod 128+RobTally.tally counted 8 mod 128) mod 128) mod 128) (Z.ones 7))=value 7 ((head st+RobTally.tally counted 8) mod 128)).
   rewrite Z.land_ones by lia. change (2^7) with 128. rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y). reflexivity. }
 rewrite Frame.read_eq in R by exact (proj1 (Frame.lookup _ _ H _ _ _ T)).
 unfold word at 1. rewrite R. reflexivity.
Qed.
End Circuit.
End CsrPathFreePrefix.
