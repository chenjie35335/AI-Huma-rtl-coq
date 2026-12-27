From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobMask HumaDutReadRoute.

From Huma Require Import HumaDutGprPermitPins HumaDutCsrIrq.
Import GprPermitFast.
From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutNpcDeepIqLayout HumaDutNpcDeepIqStage.
Module PipelineBruBusyReady.
Import ReadZero.
Record row := Row {valid:link; c0:link; r0:link; c1:link; r1:link; c2:link; ready:link}.
Definition rows:=[
Row (L 243892 854 526) (L 32863 103 868) (L 32864 107 679) (L 32865 103 869) (L 32866 114 355) (L 32868 103 870) (L 32869 118 173);
Row (L 244255 854 889) (L 32924 103 871) (L 32925 107 680) (L 32926 103 872) (L 32927 114 356) (L 32928 103 873) (L 32929 118 174);
Row (L 244618 854 1252) (L 32983 103 874) (L 32984 107 681) (L 32985 103 875) (L 32986 114 357) (L 32987 103 876) (L 32988 118 175);
Row (L 244717 854 1351) (L 33043 103 877) (L 33044 107 682) (L 33045 103 878) (L 33046 114 358) (L 33047 103 879) (L 33048 118 176);
Row (L 244750 854 1384) (L 33104 103 880) (L 33105 107 683) (L 33106 103 881) (L 33107 114 359) (L 33108 103 882) (L 33109 118 177);
Row (L 244783 854 1417) (L 33166 103 883) (L 33167 107 684) (L 33168 103 884) (L 33169 114 360) (L 33171 103 885) (L 33172 118 178);
Row (L 244816 854 1450) (L 33227 103 886) (L 33228 107 685) (L 33230 103 887) (L 33231 114 361) (L 33232 103 888) (L 33233 118 179);
Row (L 244849 854 1483) (L 33290 103 889) (L 33291 107 686) (L 33292 103 890) (L 33293 114 362) (L 33294 103 891) (L 33295 118 180);
Row (L 244882 855 31) (L 33352 103 892) (L 33353 107 687) (L 33354 103 893) (L 33355 114 363) (L 33356 103 894) (L 33357 118 181);
Row (L 244915 855 64) (L 33413 103 895) (L 33414 107 688) (L 33415 103 896) (L 33416 114 364) (L 33417 103 897) (L 33418 118 182);
Row (L 243925 854 559) (L 33474 103 898) (L 33475 107 689) (L 33476 103 899) (L 33477 114 365) (L 33478 103 900) (L 33479 118 183);
Row (L 243958 854 592) (L 33535 103 901) (L 33536 107 690) (L 33537 103 902) (L 33538 114 366) (L 33539 103 903) (L 33540 118 184);
Row (L 243991 854 625) (L 33595 103 904) (L 33596 107 691) (L 33597 103 905) (L 33598 114 367) (L 33599 103 906) (L 33600 118 185);
Row (L 244024 854 658) (L 33655 103 907) (L 33656 107 692) (L 33657 103 908) (L 33658 114 368) (L 33659 103 909) (L 33660 118 186);
Row (L 244057 854 691) (L 33714 103 910) (L 33715 107 693) (L 33716 103 911) (L 33717 114 369) (L 33718 103 912) (L 33719 118 187);
Row (L 244090 854 724) (L 33773 103 913) (L 33774 107 694) (L 33775 103 914) (L 33776 114 370) (L 33778 103 915) (L 33779 118 188);
Row (L 244123 854 757) (L 33833 103 916) (L 33834 107 695) (L 33835 103 917) (L 33836 114 371) (L 33837 103 918) (L 33838 118 189);
Row (L 244156 854 790) (L 33892 103 919) (L 33893 107 696) (L 33894 103 920) (L 33895 114 372) (L 33896 103 921) (L 33897 118 190);
Row (L 244189 854 823) (L 33952 103 922) (L 33953 107 697) (L 33954 103 923) (L 33955 114 373) (L 33956 103 924) (L 33957 118 191);
Row (L 244222 854 856) (L 34012 103 925) (L 34013 107 698) (L 34014 103 926) (L 34015 114 374) (L 34016 103 927) (L 34017 118 192);
Row (L 244288 854 922) (L 34072 103 928) (L 34073 107 699) (L 34074 103 929) (L 34075 114 375) (L 34077 103 930) (L 34078 118 193);
Row (L 244321 854 955) (L 34133 103 931) (L 34134 107 700) (L 34135 103 932) (L 34136 114 376) (L 34137 103 933) (L 34138 118 194);
Row (L 244354 854 988) (L 34192 103 934) (L 34193 107 701) (L 34194 103 935) (L 34195 114 377) (L 34196 103 936) (L 34197 118 195);
Row (L 244387 854 1021) (L 34252 103 937) (L 34253 107 702) (L 34254 103 938) (L 34255 114 378) (L 34256 103 939) (L 34257 118 196);
Row (L 244420 854 1054) (L 34312 103 940) (L 34313 107 703) (L 34314 103 941) (L 34315 114 379) (L 34316 103 942) (L 34317 118 197);
Row (L 244453 854 1087) (L 34372 103 943) (L 34373 107 704) (L 34374 103 944) (L 34375 114 380) (L 34377 103 945) (L 34378 118 198);
Row (L 244486 854 1120) (L 34432 103 946) (L 34433 107 705) (L 34434 103 947) (L 34435 114 381) (L 34436 103 948) (L 34437 118 199);
Row (L 244519 854 1153) (L 34491 103 949) (L 34492 107 706) (L 34493 103 950) (L 34494 114 382) (L 34495 103 951) (L 34496 118 200);
Row (L 244552 854 1186) (L 34552 103 952) (L 34553 107 707) (L 34554 103 953) (L 34555 114 383) (L 34556 103 954) (L 34557 118 201);
Row (L 244585 854 1219) (L 34612 103 955) (L 34613 107 708) (L 34614 103 956) (L 34615 114 384) (L 34616 103 957) (L 34617 118 202);
Row (L 244651 854 1285) (L 34672 103 958) (L 34673 107 709) (L 34674 103 959) (L 34675 114 385) (L 34677 103 960) (L 34678 118 203);
Row (L 244684 854 1318) (L 34733 103 961) (L 34734 107 710) (L 34736 103 962) (L 34737 114 386) (L 34738 103 963) (L 34739 118 204)].
Definition ps:=[103;107;114;118;854;855]%nat.
Definition z:=L 0 0 0.
Definition at_row i := nth i rows (Row z z z z z z z).
Definition stage f a b c:=shape_b f b 1 && drives_b f c 1 (la (op a) (op b)).
Definition check f p:= shape_b f (valid p) 1 &&
 stage f (valid p) (c0 p) (r0 p) && stage f (r0 p) (c1 p) (r1 p) && stage f (r1 p) (c2 p) (ready p).
Lemma cert : let f:=WbRobMask.cache ps in forallb (check f) rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma open2 (side:bool) d st i : observed d st -> (i<32)%nat ->
 flag st (id (ready (at_row i)))=true -> flag st (id ((if side then c1 else c0) (at_row i)))=true.
Proof.
 intros H I. pose proof (proj1 (forallb_forall _ _) cert _ (@nth_In _ i rows (Row z z z z z z z) I)) as T.
 change (check (WbRobMask.cache PipelineBruBusyReady.ps) (at_row i)=true) in T.
 unfold check,stage in T. rewrite !andb_true_iff in T. destruct T as (((V & [C0 R0]) & [C1 R1]) & [C2 R2]).
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ R0)
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ V))
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ C0))) as A.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ R1) A
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ C1))) as B.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ R2) B
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ C2))) as C.
 rewrite (ReadRoute.bit_value _ _ _ _ C),!andb_true_iff. intros [[[_ U] W] _]. destruct side;assumption.
Qed.
End PipelineBruBusyReady.

