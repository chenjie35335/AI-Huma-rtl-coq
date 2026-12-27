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
From Huma Require Import HumaDutPtabCredit HumaDutPtabCount.
From Huma Require Import HumaDutFaCount.
Module FaFlow.
Import PtabCredit FaCount.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma empty : PhysicalGuard.read d st 160222 (size st=?0).
Proof.
 destruct (PhysicalPc.get _ _ H 260572 5 866 9 ltac:(vm_compute;auto)) as [X A].
 apply (compute _ _ H 160222 1 14 110 (VExprUniOp VUniNot (node 260572)) _ ltac:(vm_compute;reflexivity)).
 unfold ev,RV.resize,RV.cast,node. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
 change (value 1 (Z.land ((Z.b2z ((word st 260572 mod 2^5) =? 0) mod 2) mod 2) 1)=value 1 (Z.b2z (word st 260572=?0))).
 rewrite (Z.mod_small _ _ X). destruct (word st 260572=?0);reflexivity.
Qed.
Lemma issue : push st=flag st 168251.
Proof.
 pose proof (tap_bit _ _ H 158762 58 3 ltac:(vm_compute;auto)) as X158762.
 pose proof (tap_bit _ _ H 158743 14 108 ltac:(vm_compute;auto)) as X158743.
 pose proof (CsrIrq.lor _ _ H 158761 96 153 158762 158743 _ _ ltac:(vm_compute;reflexivity) X158762 X158743) as X158761.
 pose proof (CsrIrq.land _ _ H 158763 105 647 158762 158761 _ _ ltac:(vm_compute;reflexivity) X158762 X158761) as X158763.
 pose proof (tap_bit _ _ H 168246 356 420 ltac:(vm_compute;auto)) as X168246.
 pose proof (CsrIrq.land _ _ H 168247 357 419 168246 158763 _ _ ltac:(vm_compute;reflexivity) X168246 X158763) as X168247.
 pose proof (tap_bit _ _ H 168248 115 246 ltac:(vm_compute;auto)) as X168248.
 pose proof (CsrIrq.land _ _ H 168249 358 406 168247 168248 _ _ ltac:(vm_compute;reflexivity) X168247 X168248) as X168249.
 pose proof (CsrIrq.land _ _ H 168250 110 152 158763 158743 _ _ ltac:(vm_compute;reflexivity) X158763 X158743) as X168250.
 pose proof (CsrIrq.lor _ _ H 168251 359 167 168249 168250 _ _ ltac:(vm_compute;reflexivity) X168249 X168250) as X168251.
 pose proof (CsrIrq.land _ _ H 158764 360 170 168251 158761 _ _ ltac:(vm_compute;reflexivity) X168251 X158761) as X158764.
 unfold push. rewrite (ReadRoute.bit_value _ _ _ _ X158764),(ReadRoute.bit_value _ _ _ _ X168251).
 destruct (flag st 158762),(flag st 158743);cbn;rewrite ?andb_true_r,?andb_false_r,?orb_false_r;reflexivity.
Qed.
Lemma dropped : drop st=
 (flag st 168218 && r0 st && negb (PtabCount.clear st) && negb (size st=?0)).
Proof.
 pose proof (tap_bit _ _ H 168218 335 492 ltac:(vm_compute;auto)) as X168218.
 pose proof (tap_bit _ _ H 262162 867 352 ltac:(vm_compute;auto)) as X262162.
 pose proof (CsrIrq.land _ _ H 168219 339 846 168218 262162 _ _ ltac:(vm_compute;reflexivity) X168218 X262162) as X168219.
 pose proof (tap_bit _ _ H 158743 14 108 ltac:(vm_compute;auto)) as X158743.
 pose proof (RobGrant.logical_not _ _ H 172945 57 326 158743 _ ltac:(vm_compute;reflexivity) X158743) as X172945.
 pose proof (CsrIrq.land _ _ H 160232 343 685 168219 172945 _ _ ltac:(vm_compute;reflexivity) X168219 X172945) as X160232.
 pose proof (RobGrant.logical_not _ _ H 160233 58 2 160222 _ ltac:(vm_compute;reflexivity) empty) as X160233.
 pose proof (CsrIrq.land _ _ H 160234 346 744 160232 160233 _ _ ltac:(vm_compute;reflexivity) X160232 X160233) as X160234.
 exact (ReadRoute.bit_value _ _ _ _ X160234).
Qed.
Lemma pop : take st=true ->
 ((PtabCount.clear st=false /\ size st<>0) /\ (flag st 168218 && flag st 158749)=false) /\
 (flag st 261672=false /\ flag st 158920=true).
Proof.
 pose proof (tap_bit _ _ H 261672 866 1109 ltac:(vm_compute;auto)) as X261672.
 pose proof (RobGrant.logical_not _ _ H 159128 14 136 261672 _ ltac:(vm_compute;reflexivity) X261672) as X159128.
 pose proof (tap_bit _ _ H 159127 96 183 ltac:(vm_compute;auto)) as X159127.
 pose proof (CsrIrq.land _ _ H 159129 105 667 159127 159128 _ _ ltac:(vm_compute;reflexivity) X159127 X159128) as X159129.
 pose proof (tap_bit _ _ H 159130 14 116 ltac:(vm_compute;auto)) as X159130.
 pose proof (CsrIrq.land _ _ H 159131 110 165 159129 159130 _ _ ltac:(vm_compute;reflexivity) X159129 X159130) as X159131.
 pose proof (tap_bit _ _ H 158920 14 166 ltac:(vm_compute;auto)) as X158920.
 pose proof (CsrIrq.land _ _ H 159132 115 263 159131 158920 _ _ ltac:(vm_compute;reflexivity) X159131 X158920) as X159132.
 pose proof (RobGrant.logical_not _ _ H 158746 58 1 160222 _ ltac:(vm_compute;reflexivity) empty) as X158746.
 pose proof (CsrIrq.land _ _ H 158747 119 287 159132 158746 _ _ ltac:(vm_compute;reflexivity) X159132 X158746) as X158747.
 pose proof (tap_bit _ _ H 158743 14 108 ltac:(vm_compute;auto)) as X158743.
 pose proof (RobGrant.logical_not _ _ H 158765 57 318 158743 _ ltac:(vm_compute;reflexivity) X158743) as X158765.
 pose proof (CsrIrq.land _ _ H 158748 122 275 158747 158765 _ _ ltac:(vm_compute;reflexivity) X158747 X158765) as X158748.
 pose proof (tap_bit _ _ H 168218 335 492 ltac:(vm_compute;auto)) as X168218.
 pose proof (tap_bit _ _ H 158749 343 684 ltac:(vm_compute;auto)) as X158749.
 pose proof (CsrIrq.land _ _ H 158750 346 743 168218 158749 _ _ ltac:(vm_compute;reflexivity) X168218 X158749) as X158750.
 pose proof (RobGrant.logical_not _ _ H 158751 348 794 158750 _ ltac:(vm_compute;reflexivity) X158750) as X158751.
 pose proof (CsrIrq.land _ _ H 158752 352 462 158748 158751 _ _ ltac:(vm_compute;reflexivity) X158748 X158751) as X158752.
 pose proof (RobGrant.logical_not _ _ H 172945 57 326 158743 _ ltac:(vm_compute;reflexivity) X158743) as X172945.
 pose proof (CsrIrq.land _ _ H 160229 355 588 158752 172945 _ _ ltac:(vm_compute;reflexivity) X158752 X172945) as X160229.
 pose proof (RobGrant.logical_not _ _ H 160233 58 2 160222 _ ltac:(vm_compute;reflexivity) empty) as X160233.
 pose proof (CsrIrq.land _ _ H 160230 356 419 160229 160233 _ _ ltac:(vm_compute;reflexivity) X160229 X160233) as X160230.
 unfold take,PtabCount.clear. rewrite (ReadRoute.bit_value _ _ _ _ X160230).
 rewrite !andb_true_iff,!negb_true_iff,Z.eqb_neq. tauto.
Qed.
End Net.
End FaFlow.
