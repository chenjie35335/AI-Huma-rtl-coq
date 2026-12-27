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
From Huma Require Import HumaDutPrfEdge.
Import PrfEdge.
Module PrfBlock3.
Definition block0 := [
  Cell (L 255949 862 1217) (L 334069 196 501) (L 334067 195 136) (L 383103 9 239) (L 334066 193 137) (L 42347 93 34) (L 42346 190 655);
  Cell (L 255950 862 1218) (L 334065 196 502) (L 334064 195 137) (L 383102 9 238) (L 334063 193 138) (L 42422 93 36) (L 42421 190 656);
  Cell (L 255951 862 1219) (L 334062 196 503) (L 334061 195 138) (L 383101 9 237) (L 334060 193 139) (L 42498 93 38) (L 42497 190 657);
  Cell (L 255952 862 1220) (L 334059 196 504) (L 334057 195 139) (L 383100 9 236) (L 334056 193 140) (L 42574 93 40) (L 42572 190 658);
  Cell (L 255827 862 1095) (L 334055 196 505) (L 334054 195 140) (L 383099 9 235) (L 334053 193 141) (L 42648 93 42) (L 42647 190 659);
  Cell (L 255828 862 1096) (L 334052 196 506) (L 334051 195 141) (L 383098 9 234) (L 334050 193 142) (L 42723 93 44) (L 42722 190 660);
  Cell (L 255829 862 1097) (L 334049 196 507) (L 334048 195 142) (L 383097 9 233) (L 334046 193 143) (L 42798 93 46) (L 42797 190 661);
  Cell (L 255830 862 1098) (L 334045 196 508) (L 334044 195 143) (L 383096 9 232) (L 334043 193 144) (L 42873 93 48) (L 42872 190 662)].
Lemma checked0 : Forall PrfEdge.certified block0.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
Definition block1 := [
  Cell (L 255831 862 1099) (L 334042 196 509) (L 334041 195 144) (L 383095 9 231) (L 334040 193 145) (L 42949 93 50) (L 42948 190 663);
  Cell (L 255832 862 1100) (L 334038 196 510) (L 334037 195 145) (L 383093 9 229) (L 334036 193 146) (L 43024 93 52) (L 43023 190 664);
  Cell (L 255833 862 1101) (L 334035 196 511) (L 334033 195 146) (L 383092 9 228) (L 334032 193 147) (L 43098 93 54) (L 43097 190 665);
  Cell (L 255834 862 1102) (L 334031 196 512) (L 334030 195 147) (L 383091 9 227) (L 334029 193 148) (L 43173 93 56) (L 43172 190 666);
  Cell (L 255835 862 1103) (L 334028 196 513) (L 334027 195 148) (L 383090 9 226) (L 334026 193 149) (L 43249 93 58) (L 43248 190 667);
  Cell (L 255836 862 1104) (L 334025 196 514) (L 334023 195 149) (L 383089 9 225) (L 334022 193 150) (L 43325 93 60) (L 43323 190 668);
  Cell (L 255838 862 1106) (L 334021 196 515) (L 334020 195 150) (L 383088 9 224) (L 334019 193 151) (L 43399 93 62) (L 43398 190 669);
  Cell (L 255839 862 1107) (L 334018 196 516) (L 334017 195 151) (L 383087 9 223) (L 334016 193 152) (L 43475 93 64) (L 43474 190 670)].
Lemma checked1 : Forall PrfEdge.certified block1.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
Definition block2 := [
  Cell (L 255840 862 1108) (L 334015 196 517) (L 334014 195 152) (L 383086 9 222) (L 334012 193 153) (L 43551 93 66) (L 43550 190 671);
  Cell (L 255841 862 1109) (L 334011 196 518) (L 334010 195 153) (L 383085 9 221) (L 334009 193 154) (L 43628 93 68) (L 43627 190 672);
  Cell (L 255842 862 1110) (L 334008 196 519) (L 334007 195 154) (L 383084 9 220) (L 334006 193 155) (L 43705 93 70) (L 43704 190 673);
  Cell (L 255843 862 1111) (L 334004 196 520) (L 334003 195 155) (L 383083 9 219) (L 334002 193 156) (L 43781 93 72) (L 43780 190 674);
  Cell (L 255844 862 1112) (L 334001 196 521) (L 334000 195 156) (L 383082 9 218) (L 333999 193 157) (L 43857 93 74) (L 43856 190 675);
  Cell (L 255845 862 1113) (L 333998 196 522) (L 333997 195 157) (L 383081 9 217) (L 333996 193 158) (L 43935 93 76) (L 43932 190 676);
  Cell (L 255846 862 1114) (L 333995 196 523) (L 333993 195 158) (L 383080 9 216) (L 333992 193 159) (L 44011 93 78) (L 44009 190 677);
  Cell (L 255847 862 1115) (L 333991 196 524) (L 333990 195 159) (L 383079 9 215) (L 333989 193 160) (L 44088 93 80) (L 44086 190 678)].
Lemma checked2 : Forall PrfEdge.certified block2.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
Definition block3 := [
  Cell (L 255849 862 1117) (L 333988 196 525) (L 333987 195 160) (L 383078 9 214) (L 333985 193 161) (L 44163 93 82) (L 44161 190 679);
  Cell (L 255850 862 1118) (L 333984 196 526) (L 333983 195 161) (L 383077 9 213) (L 333982 193 162) (L 44237 93 84) (L 44236 190 680);
  Cell (L 255851 862 1119) (L 333981 196 527) (L 333980 195 162) (L 383076 9 212) (L 333979 193 163) (L 44312 93 86) (L 44311 190 681);
  Cell (L 255852 862 1120) (L 333978 196 528) (L 333977 195 163) (L 383075 9 211) (L 333976 193 164) (L 44387 93 88) (L 44386 190 682);
  Cell (L 255853 862 1121) (L 333974 196 529) (L 333973 195 164) (L 383074 9 210) (L 333972 193 165) (L 44461 93 90) (L 44460 190 683);
  Cell (L 255854 862 1122) (L 333971 196 530) (L 333970 195 165) (L 383073 9 209) (L 333969 193 166) (L 44536 93 92) (L 44535 190 684);
  Cell (L 255855 862 1123) (L 333968 196 531) (L 333967 195 166) (L 383072 9 208) (L 333966 193 167) (L 44611 93 94) (L 44610 190 685);
  Cell (L 255856 862 1124) (L 333965 196 532) (L 333962 195 167) (L 383070 9 206) (L 333961 193 168) (L 44687 93 96) (L 44685 190 686)].
Lemma checked3 : Forall PrfEdge.certified block3.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
Definition rows := ((block0 ++ block1) ++ (block2 ++ block3))%list.
Lemma checked : Forall PrfEdge.certified rows.
Proof. unfold rows. rewrite !Forall_app. exact (conj (conj checked0 checked1) (conj checked2 checked3)). Qed.
Lemma layout st : ReadBank.words st PrfBank.group3 = map (old st) rows.
Proof. reflexivity. Qed.
End PrfBlock3.
