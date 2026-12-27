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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutIqCount HumaDutIqCountEdge HumaDutMatchDecodeBus.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutMatchPipeEdge.
From Huma Require Import HumaDutPtabCount.

From Huma Require Import HumaDutPtabCredit HumaDutPtabIssue HumaDutPtabPipeline HumaDutPtabCountEdge
 HumaDutFaCount HumaDutFaFlow HumaDutNpcDeepJalFaShape HumaDutPtabFlow HumaDutWbRobRetained.
Module PipelineAdjacentLaunchGate.
Import MatchDecodeBus MatchFront PtabCredit.
Lemma full d st: observed d st -> 0<=FaCount.size st<16 ->
 PhysicalGuard.read d st 160223 (FaCount.size st=?15).
Proof.
 intros H E. pose proof (proj2 (PhysicalPc.get _ _ H 260572 5 866 9 ltac:(vm_compute;auto))) as A.
 apply (compute _ _ H 160223 1 14 111 (VExprBinOp VBinGe (node 260572) (RV.lit 5 15)) _ ltac:(vm_compute;reflexivity)).
 unfold ev,RV.resize,RV.cast,node. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
 unfold FaCount.size in *. set (n:=word st 260572) in *.
 destruct (Z.eq_dec n 0) as [->|H0];[reflexivity|].
 destruct (Z.eq_dec n 1) as [->|H1];[reflexivity|].
 destruct (Z.eq_dec n 2) as [->|H2];[reflexivity|].
 destruct (Z.eq_dec n 3) as [->|H3];[reflexivity|].
 destruct (Z.eq_dec n 4) as [->|H4];[reflexivity|].
 destruct (Z.eq_dec n 5) as [->|H5];[reflexivity|].
 destruct (Z.eq_dec n 6) as [->|H6];[reflexivity|].
 destruct (Z.eq_dec n 7) as [->|H7];[reflexivity|].
 destruct (Z.eq_dec n 8) as [->|H8];[reflexivity|].
 destruct (Z.eq_dec n 9) as [->|H9];[reflexivity|].
 destruct (Z.eq_dec n 10) as [->|H10];[reflexivity|].
 destruct (Z.eq_dec n 11) as [->|H11];[reflexivity|].
 destruct (Z.eq_dec n 12) as [->|H12];[reflexivity|].
 destruct (Z.eq_dec n 13) as [->|H13];[reflexivity|].
 destruct (Z.eq_dec n 14) as [->|H14];[reflexivity|].
 replace n with 15 by lia. reflexivity.
Qed.
Lemma free d st : observed d st -> PtabCount.size st=0 -> r0 st=false -> r1 st=false ->
 PhysicalGuard.read d st 168240 false.
Proof.
 intros H T R S.
 pose proof (proj2 (PhysicalPc.get _ _ H 268346 5 871 1083 ltac:(vm_compute;auto))) as P.
 pose proof (tap_bit _ _ H 262162 867 352 ltac:(vm_compute;auto)) as A.
 pose proof (tap_bit _ _ H 262258 867 448 ltac:(vm_compute;auto)) as B.
 assert (X:rd d st 168238=value 32 (0)).
 { apply (compute _ _ H 168238 32 15 83 (VExprBinOp VBinAdd (ext 5 268346) (ext 1 262162)) _
    ltac:(vm_compute;reflexivity)).
   unfold ev,ext,sg,join,RV.resize,RV.cast,node. cbn [evalExpr sfbits].
   unfold rd in P. unfold PhysicalGuard.read in A. rewrite P,A.
   unfold PtabCount.size in T. unfold r0 in R. now rewrite T,R. }
 assert (Y:rd d st 168239=value 32 0).
 { apply (compute _ _ H 168239 32 64 34 (VExprBinOp VBinAdd (sg (node 168238)) (ext 1 262258)) _
    ltac:(vm_compute;reflexivity)).
   unfold ev,ext,sg,join,RV.resize,RV.cast,node. cbn [evalExpr sfbits].
   unfold rd in X. unfold PhysicalGuard.read in B. rewrite X,B. unfold r1 in S. now rewrite S.  }
 apply (compute _ _ H 168240 1 102 51 (VExprBinOp VBinGe (sg (node 168239)) (sg (RV.lit 32 15))) _
   ltac:(vm_compute;reflexivity)).
 unfold ev,sg,RV.resize,RV.cast,node. cbn [evalExpr sfbits]. unfold rd in Y. rewrite Y. reflexivity.
Qed.

Lemma cancel d st : observed d st -> r1 st=false -> flag st 168218=false.
Proof.
 intros H S. unfold r1 in S.
 pose proof (CsrIrq.land d st H 168205 96 139 262258 172945 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit d st H 262258 867 448 ltac:(vm_compute;auto)) (tap_bit d st H 172945 57 326 ltac:(vm_compute;auto))) as F.
 pose proof (CsrIrq.land d st H 168218 335 492 168205 168217 _ _ ltac:(vm_compute;reflexivity)
   F (tap_bit d st H 168217 330 423 ltac:(vm_compute;auto))) as G.
 now rewrite (ReadRoute.bit_value _ _ _ _ G),S.
Qed.
Lemma pulse d st:observed d st -> 0<=FaCount.size st<16 ->
 (PtabCount.clear st=true \/ (PtabCount.size st=0 /\ r0 st=false /\ r1 st=false)) ->
 FaCount.push st=negb (FaCount.size st=?15).
Proof.
 intros H B V.
 pose proof (RobGrant.logical_not d st H 158762 58 3 160223 _ ltac:(vm_compute;reflexivity) (full _ _ H B)) as F0.
 pose proof (CsrIrq.lor d st H 158761 96 153 158762 158743 _ _ ltac:(vm_compute;reflexivity) F0 (PtabCount.clearing _ _ H)) as F1.
 pose proof (CsrIrq.land d st H 158763 105 647 158762 158761 _ _ ltac:(vm_compute;reflexivity) F0 F1) as M.
 pose proof (CsrIrq.land d st H 168250 110 152 158763 158743 _ _ ltac:(vm_compute;reflexivity)
   M (PtabCount.clearing _ _ H)) as J.
 rewrite (FaFlow.issue _ _ H).
 destruct (PtabCount.clear st) eqn:C.
 - pose proof (CsrIrq.land d st H 168247 357 419 168246 158763 _ _ ltac:(vm_compute;reflexivity)
     (tap_bit d st H 168246 356 420 ltac:(vm_compute;auto)) M) as F.
   pose proof (CsrIrq.land d st H 168249 358 406 168247 168248 _ _ ltac:(vm_compute;reflexivity)
     F (tap_bit _ _ H 168248 115 246 ltac:(vm_compute;auto))) as G.
   pose proof (CsrIrq.lor d st H 168251 359 167 168249 168250 _ _ ltac:(vm_compute;reflexivity) G J) as E.
   rewrite (ReadRoute.bit_value _ _ _ _ E). destruct (FaCount.size st=?15);rewrite ?orb_true_r,?andb_false_r;reflexivity.
 - destruct V as [D|(D&R&S)];[discriminate|].
   pose proof (tap_bit d st H 168218 335 492 ltac:(vm_compute;auto)) as W. rewrite (cancel _ _ H S) in W.
   pose proof (RobGrant.logical_not _ _ H 172945 57 326 158743 _ ltac:(vm_compute;reflexivity) (PtabCount.clearing _ _ H)) as OK.
   pose proof (RobGrant.logical_not d st H 168242 339 848 168218 _ ltac:(vm_compute;reflexivity) W) as N.
   pose proof (CsrIrq.land d st H 168243 343 687 172945 168242 _ _ ltac:(vm_compute;reflexivity) OK N) as X.
   pose proof (CsrIrq.land d st H 168222 346 745 168221 262162 _ _ ltac:(vm_compute;reflexivity)
     (tap_bit d st H 168221 343 686 ltac:(vm_compute;auto)) (tap_bit d st H 262162 867 352 ltac:(vm_compute;auto))) as I0.
   pose proof (CsrIrq.land d st H 168223 349 0 168222 161605 _ _ ltac:(vm_compute;reflexivity)
      I0 (tap_bit d st H 161605 122 493 ltac:(vm_compute;auto))) as I1.
   pose proof (CsrIrq.land d st H 168237 352 463 168223 168235 _ _ ltac:(vm_compute;reflexivity)
      I1 (tap_bit d st H 168235 287 188 ltac:(vm_compute;auto))) as I2.
   pose proof (RobGrant.logical_not _ _ H 168245 355 589 168237 _ ltac:(vm_compute;reflexivity) I2) as I3.
   pose proof (CsrIrq.land d st H 168246 356 420 168243 168245 _ _ ltac:(vm_compute;reflexivity) X I3) as Y.
   pose proof (CsrIrq.land _ _ H 168241 110 151 158763 168240 _ _ ltac:(vm_compute;reflexivity) M (free _ _ H D R S)) as T.
   pose proof (RobGrant.logical_not _ _ H 168248 115 246 168241 _ ltac:(vm_compute;reflexivity) T) as U.
   pose proof (CsrIrq.land d st H 168247 357 419 168246 158763 _ _ ltac:(vm_compute;reflexivity) Y M) as F.
   pose proof (CsrIrq.land d st H 168249 358 406 168247 168248 _ _ ltac:(vm_compute;reflexivity) F U) as G.
   pose proof (CsrIrq.lor d st H 168251 359 167 168249 168250 _ _ ltac:(vm_compute;reflexivity) G J) as E.
   unfold r0 in R. rewrite (ReadRoute.bit_value _ _ _ _ E),?C,R,!andb_false_r. destruct (FaCount.size st=?15);reflexivity.
Qed.
End PipelineAdjacentLaunchGate.
