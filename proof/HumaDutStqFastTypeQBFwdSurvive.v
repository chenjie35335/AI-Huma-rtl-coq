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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExMul HumaDutExMulMask HumaDutExMulWinner.
From Huma Require Import HumaDutExAluArb HumaDutRobDoneGrant HumaDutExMulResult HumaDutStatusBits HumaDutCsrIrq.
From Huma Require Import HumaDutCsrPathResult HumaDutCsrNormalData HumaDutCsrWrite HumaDutWbRobPacket HumaDutWbRob.

From Huma Require Import HumaDutStqFastTypeQBFwdConflict.
Module StqFastTypeQBFwdSurvive.
Record lane := Lane { a:tap; x:link; y:link; h:link; m:link; b:link; all:link; any:link;
 spec:link; cut:link; inv:link; live:link }.
Definition valid c :=
 proper 1 (a c) /\ atwidth (x c) 32 /\ atwidth (y c) 32 /\ atwidth (all c) 1 /\
 drives (h c) 32 (VExprBinOp VBinBAnd (op (x c)) (op (y c))) /\
 drives (m c) 32 (VExprBinOp VBinBAnd (op (x c)) (node 53565)) /\
 drives (b c) 1 (VExprUniOp VUniOr (op (m c))) /\
 drives (any c) 1 (VExprBinOp VBinLOr (op (all c)) (op (b c))) /\
 drives (spec c) 1 (la (tap_expr 1 (a c)) (node 53563)) /\
 drives (cut c) 1 (la (op (spec c)) (op (any c))) /\
 drives (inv c) 1 (VExprUniOp VUniNot (op (cut c))) /\
 drives (live c) 1 (la (tap_expr 1 (a c)) (op (inv c))).
Theorem safe d st c : observed d st -> valid c ->
 flag st 89879=false -> flag st 236994=true -> flag st (id (live c))=true ->
 Z.land (word st (id (h c))) (word st 165934)=0.
Proof.
 intros H (A&X&Y&U&D&M&B&V&S&K&I&L) F R G.
 refine (StqFastTypeQBFwdConflict.clear _ _ H _ _ _ _ X Y D _).
 destruct (good_tap _ _ H 1 _ ltac:(lia) A) as [Q T].
 destruct (bool1 _ Q) as [v E]. rewrite E in T.
 pose proof (CsrIrq.lor _ _ H 53563 288 68 89879 236994 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto))) as P.
 rewrite F,R in P.
 pose proof (StqFastTypeQBFwdConflict.conflict _ _ H
   (Tap (id (x c)) 32 None (page (x c)) (idx (x c))) _ _ (conj X eq_refl) M B) as J.
 change (PhysicalGuard.read d st (id (b c))
   (negb (Z.land (word st (id (x c))) (word st 53565)=?0))) in J.
 rewrite (StqFastTypeQBFwdConflict.choose _ _ H F) in J.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ V (tap_bit _ _ H _ _ _ U) J) as O.
 pose proof (logical _ _ H _ _ _ v true S T P) as Z.
 pose proof (logical _ _ H _ _ _ (v && true)
  (flag st (id (all c)) || negb (Z.land (word st (id (x c))) (word st 165934)=?0)) K Z O) as W.
 pose proof (ArbKill.invert _ _ H _ _ _ _ ((v && true) &&
  (flag st (id (all c)) || negb (Z.land (word st (id (x c))) (word st 165934)=?0))) I W) as N.
 pose proof (logical _ _ H _ _ _ v _ L T N) as Final.
 rewrite (ReadRoute.bit_value _ _ _ _ Final) in G.
 apply Z.eqb_eq. destruct v,(flag st (id (all c))),(Z.land _ _ =? 0);try reflexivity;discriminate G.
Qed.
Definition p0:=Lane (Tap 236944 2 (Some 0) 849 972) (ReadZero.L 236934 849 962) (ReadZero.L 56817 5 882) (ReadZero.L 56650 23 744) (ReadZero.L 56640 295 66) (ReadZero.L 56641 296 115) (ReadZero.L 56803 295 70) (ReadZero.L 56642 297 820) (ReadZero.L 56639 295 60) (ReadZero.L 56643 302 503) (ReadZero.L 56644 306 219) (ReadZero.L 56645 309 8).
Lemma valid0 : valid p0. Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition p1:=Lane (Tap 236944 2 (Some 1) 849 972) (ReadZero.L 236939 849 967) (ReadZero.L 56817 5 882) (ReadZero.L 56661 23 745) (ReadZero.L 56652 295 67) (ReadZero.L 56653 296 116) (ReadZero.L 56803 295 70) (ReadZero.L 56654 297 821) (ReadZero.L 56651 295 61) (ReadZero.L 56655 302 504) (ReadZero.L 56656 306 220) (ReadZero.L 56657 309 9).
Lemma valid1 : valid p1. Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition p2:=Lane (Tap 236957 2 (Some 0) 849 985) (ReadZero.L 236947 849 975) (ReadZero.L 56897 5 883) (ReadZero.L 56733 23 747) (ReadZero.L 56724 295 68) (ReadZero.L 56725 296 117) (ReadZero.L 56882 295 72) (ReadZero.L 56726 297 822) (ReadZero.L 56723 295 62) (ReadZero.L 56727 302 505) (ReadZero.L 56728 306 221) (ReadZero.L 56729 309 10).
Lemma valid2 : valid p2. Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition p3:=Lane (Tap 236957 2 (Some 1) 849 985) (ReadZero.L 236952 849 980) (ReadZero.L 56897 5 883) (ReadZero.L 56745 23 748) (ReadZero.L 56736 295 69) (ReadZero.L 56737 296 118) (ReadZero.L 56882 295 72) (ReadZero.L 56738 297 823) (ReadZero.L 56734 295 63) (ReadZero.L 56739 302 506) (ReadZero.L 56740 306 222) (ReadZero.L 56741 309 11).
Lemma valid3 : valid p3. Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition p4:=Lane (Tap 236917 1 None 849 945) (ReadZero.L 236916 849 944) (ReadZero.L 56817 5 882) (ReadZero.L 56818 23 746) (ReadZero.L 56804 295 71) (ReadZero.L 56805 296 119) (ReadZero.L 56803 295 70) (ReadZero.L 56806 297 824) (ReadZero.L 56802 295 64) (ReadZero.L 56807 302 507) (ReadZero.L 56808 306 223) (ReadZero.L 56809 309 12).
Lemma valid4 : valid p4. Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition p5:=Lane (Tap 236930 1 None 849 958) (ReadZero.L 236929 849 957) (ReadZero.L 56897 5 883) (ReadZero.L 56898 23 749) (ReadZero.L 56883 295 73) (ReadZero.L 56884 296 120) (ReadZero.L 56882 295 72) (ReadZero.L 56885 297 825) (ReadZero.L 56881 295 65) (ReadZero.L 56886 302 508) (ReadZero.L 56887 306 224) (ReadZero.L 56888 309 13).
Lemma valid5 : valid p5. Proof. vm_compute;repeat constructor;discriminate. Qed.
End StqFastTypeQBFwdSurvive.
