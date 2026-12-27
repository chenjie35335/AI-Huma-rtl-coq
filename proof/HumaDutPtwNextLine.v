From Coq Require Import btauto.Btauto.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutCapture HumaDutMatchFtqLogic.
Module PtwLine.
Import ArbBus.
Record ports:=Line {top:ReadZero.link; lane:ReadZero.link; lev:ReadZero.link}.
Definition row n := match n with
  | 0%nat => Line (ReadZero.L 159862 157 328) (ReadZero.L 159862 157 328) (ReadZero.L 261679 866 1116)
  | 1%nat => Line (ReadZero.L 159864 160 449) (ReadZero.L 159863 157 329) (ReadZero.L 261756 866 1193)
  | 2%nat => Line (ReadZero.L 159867 161 502) (ReadZero.L 159865 157 330) (ReadZero.L 261833 867 23)
  | 3%nat => Line (ReadZero.L 159869 162 398) (ReadZero.L 159868 157 331) (ReadZero.L 261910 867 100)
  | 4%nat => Line (ReadZero.L 159871 168 5) (ReadZero.L 159870 157 332) (ReadZero.L 261987 867 177)
  | 5%nat => Line (ReadZero.L 159873 190 131) (ReadZero.L 159872 157 333) (ReadZero.L 262064 867 254)
  | 6%nat => Line (ReadZero.L 159875 191 113) (ReadZero.L 159874 157 334) (ReadZero.L 262099 867 289)
  | 7%nat => Line (ReadZero.L 159877 193 392) (ReadZero.L 159876 157 335) (ReadZero.L 262106 867 296)
  | 8%nat => Line (ReadZero.L 159879 196 47) (ReadZero.L 159878 157 336) (ReadZero.L 262113 867 303)
  | 9%nat => Line (ReadZero.L 159881 197 82) (ReadZero.L 159880 157 337) (ReadZero.L 262120 867 310)
  | 10%nat => Line (ReadZero.L 159883 198 183) (ReadZero.L 159882 157 338) (ReadZero.L 261686 866 1123)
  | 11%nat => Line (ReadZero.L 159885 217 190) (ReadZero.L 159884 157 339) (ReadZero.L 261693 866 1130)
  | 12%nat => Line (ReadZero.L 159887 221 706) (ReadZero.L 159886 157 340) (ReadZero.L 261700 866 1137)
  | 13%nat => Line (ReadZero.L 159889 246 140) (ReadZero.L 159888 158 0) (ReadZero.L 261707 866 1144)
  | 14%nat => Line (ReadZero.L 159891 247 404) (ReadZero.L 159890 158 1) (ReadZero.L 261714 866 1151)
  | 15%nat => Line (ReadZero.L 159893 250 425) (ReadZero.L 159892 158 2) (ReadZero.L 261721 866 1158)
  | 16%nat => Line (ReadZero.L 159895 251 375) (ReadZero.L 159894 158 3) (ReadZero.L 261728 866 1165)
  | 17%nat => Line (ReadZero.L 159897 266 210) (ReadZero.L 159896 158 4) (ReadZero.L 261735 866 1172)
  | 18%nat => Line (ReadZero.L 159899 267 752) (ReadZero.L 159898 158 5) (ReadZero.L 261742 866 1179)
  | 19%nat => Line (ReadZero.L 159901 268 175) (ReadZero.L 159900 158 6) (ReadZero.L 261749 866 1186)
  | 20%nat => Line (ReadZero.L 159903 268 551) (ReadZero.L 159902 158 7) (ReadZero.L 261763 866 1200)
  | 21%nat => Line (ReadZero.L 159905 269 665) (ReadZero.L 159904 158 8) (ReadZero.L 261770 866 1207)
  | 22%nat => Line (ReadZero.L 159907 270 497) (ReadZero.L 159906 158 9) (ReadZero.L 261777 866 1214)
  | 23%nat => Line (ReadZero.L 159909 277 162) (ReadZero.L 159908 158 10) (ReadZero.L 261784 866 1221)
  | 24%nat => Line (ReadZero.L 159911 278 724) (ReadZero.L 159910 158 11) (ReadZero.L 261791 866 1228)
  | 25%nat => Line (ReadZero.L 159913 279 579) (ReadZero.L 159912 158 12) (ReadZero.L 261798 866 1235)
  | 26%nat => Line (ReadZero.L 159915 286 106) (ReadZero.L 159914 158 13) (ReadZero.L 261805 866 1242)
  | 27%nat => Line (ReadZero.L 159918 287 166) (ReadZero.L 159916 158 14) (ReadZero.L 261812 867 2)
  | 28%nat => Line (ReadZero.L 159920 288 266) (ReadZero.L 159919 158 15) (ReadZero.L 261819 867 9)
  | 29%nat => Line (ReadZero.L 159922 295 271) (ReadZero.L 159921 158 16) (ReadZero.L 261826 867 16)
  | 30%nat => Line (ReadZero.L 159924 296 587) (ReadZero.L 159923 158 17) (ReadZero.L 261840 867 30)
  | 31%nat => Line (ReadZero.L 159926 298 1119) (ReadZero.L 159925 158 18) (ReadZero.L 261847 867 37)
  | 32%nat => Line (ReadZero.L 159928 302 895) (ReadZero.L 159927 158 19) (ReadZero.L 261854 867 44)
  | 33%nat => Line (ReadZero.L 159930 306 566) (ReadZero.L 159929 158 20) (ReadZero.L 261861 867 51)
  | 34%nat => Line (ReadZero.L 159932 309 336) (ReadZero.L 159931 158 21) (ReadZero.L 261868 867 58)
  | 35%nat => Line (ReadZero.L 159934 318 441) (ReadZero.L 159933 158 22) (ReadZero.L 261875 867 65)
  | 36%nat => Line (ReadZero.L 159936 323 288) (ReadZero.L 159935 158 23) (ReadZero.L 261882 867 72)
  | 37%nat => Line (ReadZero.L 159938 325 553) (ReadZero.L 159937 158 24) (ReadZero.L 261889 867 79)
  | 38%nat => Line (ReadZero.L 159940 330 117) (ReadZero.L 159939 158 25) (ReadZero.L 261896 867 86)
  | 39%nat => Line (ReadZero.L 159942 335 187) (ReadZero.L 159941 158 26) (ReadZero.L 261903 867 93)
  | 40%nat => Line (ReadZero.L 159944 339 669) (ReadZero.L 159943 158 27) (ReadZero.L 261917 867 107)
  | 41%nat => Line (ReadZero.L 159946 343 505) (ReadZero.L 159945 158 28) (ReadZero.L 261924 867 114)
  | 42%nat => Line (ReadZero.L 159949 346 549) (ReadZero.L 159947 158 29) (ReadZero.L 261931 867 121)
  | 43%nat => Line (ReadZero.L 159951 348 609) (ReadZero.L 159950 158 30) (ReadZero.L 261938 867 128)
  | 44%nat => Line (ReadZero.L 159953 352 427) (ReadZero.L 159952 158 31) (ReadZero.L 261945 867 135)
  | 45%nat => Line (ReadZero.L 159955 355 566) (ReadZero.L 159954 158 32) (ReadZero.L 261952 867 142)
  | 46%nat => Line (ReadZero.L 159957 356 388) (ReadZero.L 159956 158 33) (ReadZero.L 261959 867 149)
  | 47%nat => Line (ReadZero.L 159960 357 400) (ReadZero.L 159958 158 34) (ReadZero.L 261966 867 156)
  | 48%nat => Line (ReadZero.L 159962 358 390) (ReadZero.L 159961 158 35) (ReadZero.L 261973 867 163)
  | 49%nat => Line (ReadZero.L 159964 359 152) (ReadZero.L 159963 158 36) (ReadZero.L 261980 867 170)
  | 50%nat => Line (ReadZero.L 159966 360 151) (ReadZero.L 159965 158 37) (ReadZero.L 261994 867 184)
  | 51%nat => Line (ReadZero.L 159968 360 583) (ReadZero.L 159967 158 38) (ReadZero.L 262001 867 191)
  | 52%nat => Line (ReadZero.L 159970 365 191) (ReadZero.L 159969 158 39) (ReadZero.L 262008 867 198)
  | 53%nat => Line (ReadZero.L 159972 378 91) (ReadZero.L 159971 158 40) (ReadZero.L 262015 867 205)
  | 54%nat => Line (ReadZero.L 159974 380 268) (ReadZero.L 159973 158 41) (ReadZero.L 262022 867 212)
  | 55%nat => Line (ReadZero.L 159976 381 643) (ReadZero.L 159975 158 42) (ReadZero.L 262029 867 219)
  | 56%nat => Line (ReadZero.L 159978 383 812) (ReadZero.L 159977 158 43) (ReadZero.L 262036 867 226)
  | 57%nat => Line (ReadZero.L 159980 384 1226) (ReadZero.L 159979 158 44) (ReadZero.L 262043 867 233)
  | 58%nat => Line (ReadZero.L 159982 387 250) (ReadZero.L 159981 158 45) (ReadZero.L 262050 867 240)
  | 59%nat => Line (ReadZero.L 159984 389 133) (ReadZero.L 159983 158 46) (ReadZero.L 262057 867 247)
  | 60%nat => Line (ReadZero.L 159986 391 728) (ReadZero.L 159985 158 47) (ReadZero.L 262071 867 261)
  | 61%nat => Line (ReadZero.L 159988 393 148) (ReadZero.L 159987 158 48) (ReadZero.L 262078 867 268)
  | 62%nat => Line (ReadZero.L 159990 400 4) (ReadZero.L 159989 158 49) (ReadZero.L 262085 867 275)
  | _ => Line (ReadZero.L 159992 403 381) (ReadZero.L 159991 158 50) (ReadZero.L 262092 867 282)
  end.
Definition which n:=Tap 159859 64 (Some (Z.of_nat n)) 156 360.
Definition payload n w o:=let k:=lev (row n) in
  Tap (ReadZero.id k+o) w None (ReadZero.page k) (ReadZero.idx k+Z.to_nat o).
Definition fields n:=Cat (Wire 1 (payload n 1 0))
  (Cat (Wire 20 (payload n 20 2)) (Wire 8 (payload n 8 1))).
Fixpoint repeat_bit (n k:nat) :=
  match k with O=>Wire 1 (which n)|S j=>Cat (repeat_bit n j) (repeat_bit n j) end.
Definition copies n:=Cat (Cat (Cat (repeat_bit n 0) (repeat_bit n 2)) (repeat_bit n 3)) (repeat_bit n 4).
Definition cell n := ReadZero.drives (lane (row n)) 29
    (VExprBinOp VBinBAnd (expr (fields n)) (expr (copies n))) /\
    match n with
    | O => top (row n)=lane (row n)
    | S m => ReadZero.drives (top (row n)) 29
       (VExprBinOp VBinBOr (ReadZero.op (top (row m))) (ReadZero.op (lane (row n))))
    end.
Definition pos n := (63-Z.of_nat n)*60.
Definition din n o:=Tap 330363 3840 (Some (pos n+o)) 400 36.
Definition flops n :=
  Capture.ff 1 (payload n 1 0) (din n 28) /\
  Capture.ff 20 (payload n 20 2) (din n 8) /\
  Capture.ff 8 (payload n 8 1) (din n 0).
Lemma mask_ok n : (n<64)%nat -> valid (copies n).
Proof.
  intro N. assert (Q:valid (repeat_bit n 0)).
  { split;[lia|]. split;[vm_compute;auto|]. cbn [which Bus.offset Bus.size]. lia. }
  assert (D:forall x,valid x -> 0<ArbBus.width x<2^32 -> valid (Cat x x)).
  { intros x V W. exact (conj V (conj V (conj (proj1 W) W))). }
  assert (A:valid (repeat_bit n 2)) by (do 2 (apply D;[|vm_compute;repeat split;discriminate]);exact Q).
  assert (B:valid (repeat_bit n 3)) by (apply D;[exact A|vm_compute;repeat split;discriminate]).
  assert (C:valid (repeat_bit n 4)) by (apply D;[exact B|vm_compute;repeat split;discriminate]).
  unfold copies. split;[|split;[exact C|vm_compute;repeat split;discriminate]].
  split;[|split;[exact B|vm_compute;repeat split;discriminate]].
  split;[exact Q|]. split;[exact A|vm_compute;repeat split;discriminate].
Qed.
Lemma fields_ok n : flops n -> valid (fields n).
Proof.
  intros [X [Y Z0]].
  assert (L:forall w o t,0<w -> Capture.ff w (payload n w o) t -> valid (Wire w (payload n w o))).
  { intros w o t W [_ [_ [_ J]]]. split;[exact W|]. split;[unfold located;rewrite J;split;reflexivity|].
    cbn [payload Bus.offset Bus.size];lia. }
  split;[exact (L 1 _ _ ltac:(lia) X)|]. split.
  - split;[exact (L 20 _ _ ltac:(lia) Y)|]. split;[exact (L 8 _ _ ltac:(lia) Z0)|vm_compute;repeat split;discriminate].
  - vm_compute;repeat split;discriminate.
Qed.
End PtwLine.
