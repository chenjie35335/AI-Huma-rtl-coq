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
From Huma Require Import HumaDutCsrPathFreeClaim HumaDutExDivTrace.
Module CsrPathFreeCursor.
Import CsrPathFreeClaim.
Definition cursor st:=word st 256170.
Definition sum i:=nth i [L 183581 316 57;L 183582 322 755;L 183588 325 203;L 183591 329 486;
  L 183597 334 231;L 183599 339 327;L 183604 343 163;L 183607 346 175] StateNextGrant.none.
Definition partial i:=match i with O=>RV.lit 4 0 | S k=>op (sum k) end.
Definition claim i:=Tap 183617 8 (Some (Z.of_nat i)) 309 302.
Definition carry i:=join 4 1 (RV.lit 3 0) (tap_expr 1 (claim i)).
Lemma cells_ok i:(i<8)%nat ->
 partial (S i)=op (sum i) /\ drives (sum i) 4 (VExprBinOp VBinAdd (partial i) (carry i)).
Proof. intro I. do 8 (destruct i;[vm_compute;split;reflexivity|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma count i:(i<=8)%nat -> good d st 4 (partial i) (RobTally.tally (alloc st) i).
Proof.
 induction i as [|i IH];intro I;[split;[cbn [RobTally.tally];lia|reflexivity]|].
 destruct (IH ltac:(lia)) as [X A].
 destruct (cells_ok _ I) as [E D].
 assert (A0:proper 1 (claim i)) by (split;[vm_compute;auto|cbn [claim offset size];lia]).
 pose proof (RobFlags.bit_at _ _ H _ A0) as U.
 change (ev d st (tap_expr 1 (claim i))=value 1 (Z.b2z (bitSlice (word st 183617) (Z.of_nat i) (Z.of_nat i+1)=?1))) in U.
 rewrite (CsrPathFreeClaim.permission _ _ H _ I) in U.
 assert (V0:good d st 1 (tap_expr 1 (claim i)) (Z.b2z (alloc st i))) by (split;[destruct (alloc st i);cbn [Z.b2z];lia|exact U]).
 pose proof (StateNextPushRank.widen d st 3 1 (tap_expr 1 (claim i)) (Z.b2z (alloc st i)) ltac:(lia) ltac:(lia)
   V0) as V.
 change (ev d st (carry i)=value 4 (Z.b2z (alloc st i))) in V.
 assert (K:0<=RobTally.tally (alloc st) (S i)<2^4) by (pose proof (RobTally.range (alloc st) (S i));lia).
 rewrite E. split;[exact K|]. apply (compute _ _ H _ _ _ _ _ _ D).
 apply Pack.resize_same;[lia|exact K|]. unfold ev. cbn [evalExpr]. unfold ev in A,V. rewrite A,V.
 set (x:=RobTally.tally (alloc st) i) in *. set (y:=Z.b2z (alloc st i)).
 assert (Y:0<=y<2^4) by (unfold y;destruct (alloc st i);cbn;lia).
 change (value 4 (x mod 2^4 + y mod 2^4)=value 4 (x+y)).
 now rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y).
Qed.
Lemma advanced: word st 218442=(cursor st+RobTally.tally (alloc st) 8) mod 128.
Proof.
 pose proof (count 8 ltac:(lia)) as G.
 pose proof (StateNextPushRank.widen d st 3 4 _ _ ltac:(lia) ltac:(lia) G) as V.
 destruct (PhysicalPc.get d st H 256170 7 863 88 ltac:(vm_compute;auto)) as [X A].
 change (ev d st (node 256170)=value 7 (word st 256170)) in A.
 change (0<=word st 256170<128) in X.
 assert (T:drives (L 218442 348 266) 7 (VExprBinOp VBinAdd (node 256170) (join 7 4 (RV.lit 3 0) (partial 8))))
  by (vm_compute;reflexivity).
 assert (Y:0<=RobTally.tally (alloc st) 8<128) by (destruct G;lia).
 assert (R:rd d st 218442=value 7 ((cursor st+RobTally.tally (alloc st) 8) mod 128)).
 { apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in V,A. change (3+4) with 7 in V. rewrite A,V.
   change (value 7 (Z.land (((word st 256170 mod 128+RobTally.tally (alloc st) 8 mod 128) mod 128) mod 128) (Z.ones 7))=value 7 ((cursor st+RobTally.tally (alloc st) 8) mod 128)).
   rewrite Z.land_ones by lia. change (2^7) with 128. rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y). reflexivity. }
 rewrite Frame.read_eq in R by exact (proj1 (Frame.lookup _ _ H _ _ _ T)).
 unfold word at 1. rewrite R. reflexivity.
Qed.
End Circuit.
Lemma step init env s j :
 DutTrace.legal init env s (S j) ->
 cursor (fst(s (S j)))=if ExDivTrace.rst env j then word (fst(s j)) 218442 else 0.
Proof.
 intro L. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [J U]].
 destruct (MatchDecodeBus.reset _ _ _ _ P) as [c [G R]].
 pose proof (MatchDecodeBus.mask c _ 278781 352 219 7 (node 218442) _ _ G R
  ltac:(vm_compute;reflexivity) ltac:(lia) (PhysicalPc.get _ _ G 218442 7 348 266 ltac:(vm_compute;auto))) as L0.
 unfold cursor. rewrite (RobCursor.capture e _ _ 256170 7 278781 863 88 352 219 J U
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)). exact L0.
Qed.
End CsrPathFreeCursor.
