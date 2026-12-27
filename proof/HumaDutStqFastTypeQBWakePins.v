From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutStqFastTypeQBDReady.

From Huma Require Import HumaDutStqFastTypeQBDMask HumaDutStqFastTypeQBDFf HumaDutStqFastTypeQBDRow
 HumaDutStqFastTypeQBStdCond HumaDutStqFastTypeQBStdWire HumaDutGprPermitPins.
Import ReadZero StqFastTypeQBDReady.
Module StqFastTypeQBWakePins.
Import WbRobMask StqFastTypeQBDFf StqFastTypeQBDMask.
Record chain:=R {latched:link;cancel:link;blocked:link;rst:link;choice:link;birth:link;stay:link;off:link;wake:link}.
Definition table:=[R (L 243366 854 0) (L 31549 23 522) (L 31550 68 1160) (L 342614 764 601) (L 31567 762 730) (L 31563 756 32) (L 31566 532 690) (L 31565 527 853) (L 31564 526 22);
R (L 243597 854 231) (L 31607 23 525) (L 31608 68 1163) (L 342604 764 602) (L 31625 762 731) (L 31621 756 33) (L 31624 532 693) (L 31623 527 856) (L 31622 526 25);
R (L 243630 854 264) (L 31666 23 528) (L 31667 68 1166) (L 342429 764 603) (L 31684 762 732) (L 31680 756 34) (L 31683 532 696) (L 31682 527 859) (L 31681 526 28);
R (L 243663 854 297) (L 31725 23 531) (L 31726 68 1169) (L 342311 764 604) (L 31743 762 733) (L 31739 756 35) (L 31742 532 699) (L 31741 527 862) (L 31740 526 31);
R (L 243696 854 330) (L 31783 23 534) (L 31784 68 1172) (L 342226 764 605) (L 31801 762 734) (L 31797 756 36) (L 31800 532 702) (L 31799 527 865) (L 31798 526 34);
R (L 243729 854 363) (L 31841 23 537) (L 31842 68 1175) (L 342178 764 606) (L 31859 762 735) (L 31855 756 37) (L 31858 532 705) (L 31857 527 868) (L 31856 526 37);
R (L 243762 854 396) (L 31899 23 540) (L 31900 68 1178) (L 342168 764 607) (L 31917 762 736) (L 31913 756 38) (L 31916 532 708) (L 31915 527 871) (L 31914 526 40);
R (L 243795 854 429) (L 31957 23 543) (L 31958 68 1181) (L 342152 764 608) (L 31975 762 737) (L 31971 756 39) (L 31974 532 711) (L 31973 527 874) (L 31972 526 43);
R (L 243828 854 462) (L 32014 23 546) (L 32015 68 1184) (L 341906 764 609) (L 32032 762 738) (L 32027 756 40) (L 32030 532 714) (L 32029 527 877) (L 32028 526 46);
R (L 243861 854 495) (L 32070 23 549) (L 32071 68 1187) (L 341831 764 610) (L 32088 762 739) (L 32084 756 41) (L 32087 532 717) (L 32086 527 880) (L 32085 526 49);
R (L 243399 854 33) (L 32127 23 552) (L 32128 68 1190) (L 341741 764 611) (L 32145 762 740) (L 32141 756 42) (L 32144 532 720) (L 32143 527 883) (L 32142 526 52);
R (L 243432 854 66) (L 32185 23 555) (L 32186 68 1193) (L 341717 764 612) (L 32202 762 741) (L 32198 756 43) (L 32201 532 723) (L 32200 527 886) (L 32199 526 55);
R (L 243465 854 99) (L 32242 23 558) (L 32243 68 1196) (L 341704 764 613) (L 32260 762 742) (L 32256 756 44) (L 32259 532 726) (L 32258 527 889) (L 32257 526 58);
R (L 243498 854 132) (L 32298 23 561) (L 32299 68 1199) (L 341466 764 614) (L 32316 762 743) (L 32312 756 45) (L 32315 532 729) (L 32314 527 892) (L 32313 526 61);
R (L 243531 854 165) (L 32355 23 564) (L 32356 68 1202) (L 341409 764 615) (L 32372 762 744) (L 32368 756 46) (L 32371 532 732) (L 32370 527 895) (L 32369 526 64);
R (L 243564 854 198) (L 32412 23 567) (L 32413 68 1205) (L 341312 764 616) (L 32430 762 745) (L 32425 756 47) (L 32429 532 735) (L 32428 527 898) (L 32427 526 67)].
Definition pages:=[23;68;103;526;527;532;756;762;764;854]%nat.
Definition line i:=nth i table (R z z z z z z z z z).
Definition addr i:=StqFastTypeQBDRow.Tag.cell i.
Definition we i:=StqFastTypeQBStdCond.enable (StqFastTypeQBStdWire.item i).
Definition access e:=VExprBinOp VBinShr (node 14319) (VExprBinOp VBinMul e (RV.num 1)).
Definition neg e:=VExprUniOp VUniNeg (RV.resize 1 e).
Definition check f i := let p:=line i in
 GprPermitFast.shape_b f (cancel p) 1 && GprPermitFast.shape_b f (birth p) 1 &&
 ff_b f (latched p) (rst p) &&
 wired f (rst p) (node 2) (op (choice p)) (RV.lit 1 0) &&
 wired f (choice p) (op (we i)) (op (birth p)) (op (stay p)) &&
 drives_b f (stay p) 1 (VExprBinOp VBinBAnd (op (blocked p)) (op (off p))) &&
 drives_b f (off p) 1 (neg (op (wake p))) &&
 drives_b f (wake p) 1 (access (op (addr i))) &&
 drives_b f (blocked p) 1 (VExprBinOp VBinLOr (op (latched p)) (op (cancel p))) &&
 drives_b f (c1 (StqFastTypeQBDReady.at_row i)) 1 (VExprUniOp VUniNot (op (blocked p))).
Lemma cert : let f:=cache pages in forallb (check f) (seq 0 16)=true.
Proof. vm_compute;reflexivity. Qed.
End StqFastTypeQBWakePins.
