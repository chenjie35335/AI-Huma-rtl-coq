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
From Huma Require Import HumaDutLoadCore HumaDutMatchTree HumaDutMatchDispatch HumaDutMatchMux.
Import LoadLogic MatchTree MatchDispatch MatchMux.
Module MatchRoutes.
Definition routed_bank bs :=
  verified bs /\ map src_lane bs = rev dispatch.
Definition bank0 := [
  Branch (L 322219 475 292) (L 58699 460 69) lane7;
  Branch (L 322222 473 324) (L 58697 460 9) lane6;
  Branch (L 322225 471 67) (L 58695 459 236) lane5;
  Branch (L 322228 468 13) (L 58693 459 176) lane4;
  Branch (L 322231 465 225) (L 58690 459 116) lane3;
  Branch (L 322234 463 357) (L 58688 459 56) lane2;
  Branch (L 322237 458 376) (L 58686 456 875) lane1;
  Branch (L 322240 447 414) (L 58684 444 15) lane0].
Lemma valid0 : routed_bank bank0.
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition bank1 := [
  Branch (L 322195 475 295) (L 58717 460 70) lane7;
  Branch (L 322198 473 327) (L 58715 460 10) lane6;
  Branch (L 322201 471 70) (L 58712 459 237) lane5;
  Branch (L 322204 468 16) (L 58710 459 177) lane4;
  Branch (L 322207 465 228) (L 58708 459 117) lane3;
  Branch (L 322210 463 360) (L 58706 459 57) lane2;
  Branch (L 322213 458 379) (L 58704 456 876) lane1;
  Branch (L 322216 447 417) (L 58701 444 16) lane0].
Lemma valid1 : routed_bank bank1.
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition bank2 := [
  Branch (L 322171 475 298) (L 58734 460 71) lane7;
  Branch (L 322174 473 330) (L 58732 460 11) lane6;
  Branch (L 322177 471 73) (L 58730 459 238) lane5;
  Branch (L 322180 468 19) (L 58728 459 178) lane4;
  Branch (L 322183 465 231) (L 58726 459 118) lane3;
  Branch (L 322186 463 363) (L 58723 459 58) lane2;
  Branch (L 322189 458 382) (L 58721 456 877) lane1;
  Branch (L 322192 447 420) (L 58719 444 17) lane0].
Lemma valid2 : routed_bank bank2.
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition bank3 := [
  Branch (L 322147 475 301) (L 58752 460 72) lane7;
  Branch (L 322150 473 333) (L 58750 460 12) lane6;
  Branch (L 322153 471 76) (L 58748 459 239) lane5;
  Branch (L 322156 468 22) (L 58745 459 179) lane4;
  Branch (L 322159 465 234) (L 58743 459 119) lane3;
  Branch (L 322162 463 366) (L 58741 459 59) lane2;
  Branch (L 322165 458 385) (L 58739 456 878) lane1;
  Branch (L 322168 447 423) (L 58737 444 18) lane0].
Lemma valid3 : routed_bank bank3.
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition bank4 := [
  Branch (L 322123 475 304) (L 58770 460 73) lane7;
  Branch (L 322126 473 336) (L 58767 460 13) lane6;
  Branch (L 322129 471 79) (L 58765 459 240) lane5;
  Branch (L 322132 468 25) (L 58763 459 180) lane4;
  Branch (L 322135 465 237) (L 58761 459 120) lane3;
  Branch (L 322138 463 369) (L 58759 459 60) lane2;
  Branch (L 322141 458 388) (L 58756 456 879) lane1;
  Branch (L 322144 447 426) (L 58754 444 19) lane0].
Lemma valid4 : routed_bank bank4.
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition bank5 := [
  Branch (L 322099 475 307) (L 58787 460 74) lane7;
  Branch (L 322102 473 339) (L 58785 460 14) lane6;
  Branch (L 322105 471 82) (L 58783 459 241) lane5;
  Branch (L 322108 468 28) (L 58781 459 181) lane4;
  Branch (L 322111 465 240) (L 58778 459 121) lane3;
  Branch (L 322114 463 372) (L 58776 459 61) lane2;
  Branch (L 322117 458 391) (L 58774 456 880) lane1;
  Branch (L 322120 447 429) (L 58772 444 20) lane0].
Lemma valid5 : routed_bank bank5.
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition bank6 := [
  Branch (L 322074 475 310) (L 58805 460 75) lane7;
  Branch (L 322077 473 342) (L 58803 460 15) lane6;
  Branch (L 322080 471 85) (L 58800 459 242) lane5;
  Branch (L 322083 468 31) (L 58798 459 182) lane4;
  Branch (L 322086 465 243) (L 58796 459 122) lane3;
  Branch (L 322090 463 375) (L 58794 459 62) lane2;
  Branch (L 322093 458 394) (L 58792 456 881) lane1;
  Branch (L 322096 447 432) (L 58789 444 21) lane0].
Lemma valid6 : routed_bank bank6.
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition bank7 := [
  Branch (L 322050 475 313) (L 58830 460 76) lane7;
  Branch (L 322053 473 345) (L 58827 460 16) lane6;
  Branch (L 322056 471 88) (L 58824 459 243) lane5;
  Branch (L 322059 468 34) (L 58821 459 183) lane4;
  Branch (L 322062 465 246) (L 58818 459 123) lane3;
  Branch (L 322065 463 378) (L 58814 459 63) lane2;
  Branch (L 322068 458 397) (L 58811 456 882) lane1;
  Branch (L 322071 447 435) (L 58808 444 22) lane0].
Lemma valid7 : routed_bank bank7.
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition banks := [bank0;bank1;bank2;bank3;bank4;bank5;bank6;bank7].
Lemma all : Forall routed_bank banks.
Proof. unfold banks; repeat apply Forall_cons;
  first [exact valid0|exact valid1|exact valid2|exact valid3|exact valid4|exact valid5|exact valid6|exact valid7|constructor].
Qed.
End MatchRoutes.
