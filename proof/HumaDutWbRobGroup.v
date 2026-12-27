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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutMatchDispatch HumaDutNpcNextExpect HumaDutNpcNextCond HumaDutCsrIrq.
Module WbRobGroup.
Import MatchDispatch NpcNextExpect.
Definition standard x := (x =? 4) = false /\ (x =? 5) = false /\ (x =? 6) = false /\
  (x =? 18) = false /\ (x =? 19) = false.
Definition normal st r := standard (pick st 5 (f21 r)) /\ pick st 1 (f6 r)=0.
Record gates := Gates {
  ne4:link; ne5:link; ne6:link; pair45:link; triple:link;
  ne18:link; base_int:link; eq19:link; sub:link; floating:link;
  not_fp:link; int_op:link; eliminated:link; keep:link; fire:link;
  load:link; with_load:link; first:link }.
Definition different k a c := drives k 1 (VExprBinOp VBinNEq (op a) (RV.lit 5 c)).
Definition both k a b := drives k 1 (la (op a) (op b)).
Definition inv k a := drives k 1 (VExprUniOp VUniNot (op a)).
Definition certified r q g :=
  different (ne4 g) (kind q) 4 /\ different (ne5 g) (kind q) 5 /\ different (ne6 g) (kind q) 6 /\
  both (pair45 g) (ne4 g) (ne5 g) /\ both (triple g) (pair45 g) (ne6 g) /\
  inv (ne18 g) (e18 q) /\ both (base_int g) (triple g) (ne18 g) /\
  eq5 (eq19 g) (kind q) 19 /\ atwidth (sub g) 1 /\
  both (floating g) (eq19 g) (sub g) /\ inv (not_fp g) (floating g) /\
  both (int_op g) (base_int g) (not_fp g) /\ f6 r = full (eliminated g) 1 /\
  atwidth (eliminated g) 1 /\ inv (keep g) (eliminated g) /\
  both (fire g) (int_op g) (keep g) /\ atwidth (load g) 1 /\
  lor (with_load g) (fire g) (load g) /\
  drives (first g) 1 (VExprBinOp VBinLOr (op (with_load g)) (RV.lit 1 0)) /\
  drives (lsb q) 1 (VExprCond (op (first g)) (RV.lit 1 1) (RV.lit 1 0)).
Definition stages := [
  Gates (L 219879 2 406) (L 219880 2 407) (L 219883 2 408) (L 219881 17 337) (L 219884 67 440) (L 219885 17 332) (L 219886 102 778) (L 219876 2 405) (L 219877 2 398) (L 219878 17 336) (L 219887 67 439) (L 219888 107 193) (L 235520 848 879) (L 223085 2 396) (L 223086 113 124) (L 219865 67 449) (L 223094 117 578) (L 223095 120 295);
  Gates (L 219919 2 621) (L 219920 2 622) (L 219922 2 623) (L 219921 18 27) (L 219923 67 460) (L 219925 18 22) (L 219926 103 16) (L 219916 2 620) (L 219917 2 613) (L 219918 18 26) (L 219927 67 459) (L 219928 107 262) (L 235555 848 914) (L 223105 2 611) (L 223106 114 25) (L 219906 67 469) (L 223114 117 638) (L 223116 120 371);
  Gates (L 219961 2 842) (L 219962 2 843) (L 219964 2 844) (L 219963 18 135) (L 219965 67 480) (L 219966 18 130) (L 219967 103 49) (L 219958 2 841) (L 219959 2 834) (L 219960 18 134) (L 219969 67 479) (L 219970 107 293) (L 235590 848 949) (L 223126 2 832) (L 223127 114 34) (L 219947 67 489) (L 223136 117 648) (L 223137 120 390);
  Gates (L 220002 2 1069) (L 220003 2 1070) (L 220005 2 1071) (L 220004 19 36) (L 220006 67 500) (L 220007 19 31) (L 220008 103 79) (L 219998 2 1068) (L 219999 2 1061) (L 220001 19 35) (L 220009 67 499) (L 220010 107 321) (L 235625 848 984) (L 223147 2 1059) (L 223148 114 43) (L 219987 67 509) (L 223157 117 658) (L 223158 120 406);
  Gates (L 220042 2 1302) (L 220044 2 1303) (L 220046 2 1304) (L 220045 19 144) (L 220047 67 520) (L 220048 19 139) (L 220049 103 106) (L 220039 2 1301) (L 220040 2 1294) (L 220041 19 143) (L 220050 67 519) (L 220051 107 346) (L 235660 848 1019) (L 223168 2 1292) (L 223169 114 52) (L 220028 67 529) (L 223178 117 668) (L 223179 120 419);
  Gates (L 220083 3 141) (L 220084 3 142) (L 220087 3 143) (L 220085 20 51) (L 220088 67 540) (L 220089 20 46) (L 220090 103 130) (L 220080 3 140) (L 220081 3 133) (L 220082 20 50) (L 220091 67 539) (L 220092 107 368) (L 235695 848 1054) (L 223188 3 131) (L 223189 114 61) (L 220069 67 549) (L 223197 117 678) (L 223198 120 429);
  Gates (L 220124 3 386) (L 220125 3 387) (L 220127 3 388) (L 220126 20 159) (L 220128 67 560) (L 220130 20 154) (L 220131 103 151) (L 220121 3 385) (L 220122 3 378) (L 220123 20 158) (L 220132 67 559) (L 220133 107 387) (L 235730 848 1089) (L 223208 3 376) (L 223209 114 70) (L 220110 67 569) (L 223217 117 688) (L 223219 120 436);
  Gates (L 220165 3 634) (L 220166 3 635) (L 220168 3 636) (L 220167 21 64) (L 220169 67 578) (L 220170 21 59) (L 220171 103 167) (L 220162 3 633) (L 220163 3 626) (L 220164 21 63) (L 220173 67 577) (L 220174 107 397) (L 235765 848 1124) (L 223228 3 624) (L 223229 114 76) (L 220151 67 587) (L 223238 117 695) (L 223239 120 440)].
Lemma checked : Forall2 (fun rq g => certified (fst rq) (snd rq) g)
  (List.combine dispatch routes) stages.
Proof. do 8 (apply Forall2_cons; [vm_compute;repeat constructor;discriminate|]). constructor. Qed.
End WbRobGroup.
