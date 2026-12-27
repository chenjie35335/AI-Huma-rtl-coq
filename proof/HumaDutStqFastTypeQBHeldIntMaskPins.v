From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobMask HumaDutReadRoute.

From Huma Require Import HumaDutArbKill HumaDutCsrIrq.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutGprIqStage.
From Huma Require Import HumaDutCsrPathRowFf.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutStqFastTypeQPins.
Module StqFastTypeQBHeldIntMaskPins.
Import ReadZero GprIqStage WbRobMask.
Definition drives_b (f:lookup_fn) l w e :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn j u false None x) => (j =? id l) && (u =? w) && StqFastTypeQPins.same x (RV.resize w e)
 | _=>false end.
Lemma drives_ok ps l w e : drives_b (cache ps) l w e=true -> drives l w e.
Proof.
 unfold drives_b,drives. rewrite cache_ok.
 destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (StqFastTypeQPins.sound _ _ X).
Qed.
Record chain:=R {land32:link; conflict:link; killed:link}.
Definition rows:=[
R (L 17304 777 367) (L 17305 778 626) (L 17306 779 208);
R (L 17377 777 372) (L 17378 778 628) (L 17379 779 209);
R (L 17452 777 377) (L 17453 778 630) (L 17454 779 210);
R (L 17527 777 382) (L 17528 778 632) (L 17529 779 211);
R (L 17600 777 387) (L 17601 778 634) (L 17602 779 212);
R (L 17674 777 392) (L 17675 778 636) (L 17676 779 213);
R (L 17748 777 397) (L 17749 778 638) (L 17750 779 214);
R (L 17823 777 402) (L 17824 778 640) (L 17825 779 215);
R (L 17897 777 407) (L 17898 778 642) (L 17899 779 216);
R (L 17970 777 412) (L 17971 778 644) (L 17972 779 217);
R (L 18045 777 417) (L 18046 778 646) (L 18047 779 218);
R (L 18119 777 422) (L 18120 778 648) (L 18121 779 219);
R (L 18193 777 427) (L 18194 778 650) (L 18195 779 220);
R (L 18267 777 432) (L 18268 778 652) (L 18269 779 221);
R (L 18340 777 437) (L 18341 778 654) (L 18342 779 222);
R (L 18414 777 442) (L 18415 778 656) (L 18416 779 223);
R (L 18487 777 447) (L 18488 778 658) (L 18489 779 224);
R (L 18562 777 452) (L 18563 778 660) (L 18564 779 225);
R (L 18637 777 457) (L 18638 778 662) (L 18639 779 226);
R (L 18711 777 462) (L 18712 778 664) (L 18713 779 227);
R (L 18785 777 467) (L 18786 778 666) (L 18787 779 228);
R (L 18858 777 472) (L 18859 778 668) (L 18860 779 229);
R (L 18935 777 477) (L 18936 778 670) (L 18937 779 230);
R (L 19012 777 482) (L 19013 778 672) (L 19014 779 231);
R (L 19087 777 487) (L 19088 778 674) (L 19089 779 232);
R (L 19163 777 492) (L 19164 778 676) (L 19166 779 233);
R (L 19240 777 497) (L 19241 778 678) (L 19242 779 234);
R (L 19315 777 502) (L 19316 778 680) (L 19317 779 235);
R (L 19390 777 507) (L 19391 778 682) (L 19392 779 236);
R (L 19465 777 512) (L 19466 778 684) (L 19467 779 237);
R (L 19540 777 517) (L 19541 778 686) (L 19542 779 238);
R (L 19614 777 522) (L 19615 778 688) (L 19616 779 239);
R (L 19687 777 527) (L 19688 778 690) (L 19689 779 240);
R (L 19762 777 532) (L 19763 778 692) (L 19764 779 241);
R (L 19837 777 537) (L 19838 778 694) (L 19839 779 242);
R (L 19910 777 542) (L 19911 778 696) (L 19912 779 243);
R (L 19984 777 547) (L 19985 778 698) (L 19986 779 244);
R (L 20059 777 552) (L 20060 778 700) (L 20061 779 245);
R (L 20133 777 557) (L 20134 778 702) (L 20135 779 246);
R (L 20207 777 562) (L 20208 778 704) (L 20209 779 247);
R (L 20282 777 567) (L 20283 778 706) (L 20284 779 248);
R (L 20357 777 572) (L 20358 778 708) (L 20359 779 249);
R (L 20430 777 577) (L 20431 778 710) (L 20432 779 250);
R (L 20504 777 582) (L 20505 778 712) (L 20506 779 251);
R (L 20578 777 587) (L 20579 778 714) (L 20580 779 252);
R (L 20651 777 592) (L 20652 778 716) (L 20653 779 253);
R (L 20725 777 597) (L 20726 778 718) (L 20727 779 254);
R (L 20798 777 602) (L 20799 778 720) (L 20800 779 255);
R (L 20873 777 607) (L 20874 778 722) (L 20875 779 256);
R (L 20951 777 612) (L 20952 778 724) (L 20953 779 257);
R (L 21026 777 617) (L 21027 778 726) (L 21029 779 258);
R (L 21102 777 622) (L 21103 778 728) (L 21104 779 259);
R (L 21178 777 627) (L 21179 778 730) (L 21180 779 260);
R (L 21255 777 632) (L 21256 778 732) (L 21257 779 261);
R (L 21330 777 637) (L 21331 778 734) (L 21332 779 262);
R (L 21405 777 642) (L 21406 778 736) (L 21408 779 263);
R (L 21480 777 647) (L 21481 778 738) (L 21482 779 264);
R (L 21554 777 652) (L 21555 778 740) (L 21556 779 265);
R (L 21628 777 657) (L 21629 778 742) (L 21630 779 266);
R (L 21703 777 662) (L 21704 778 744) (L 21705 779 267);
R (L 21777 777 667) (L 21778 778 746) (L 21779 779 268);
R (L 21852 777 672) (L 21853 778 748) (L 21854 779 269);
R (L 21925 777 677) (L 21926 778 750) (L 21927 779 270);
R (L 22000 777 682) (L 22001 778 752) (L 22002 779 271)].
Definition ps:=[777;778;779]%nat.
Definition z:=L 0 0 0.
Definition at_row i:=nth i rows (R z z z).
Definition deps i:=let x:=GprIqStage.source (cell i) in Tap (id x) 165 (Some 38) (ReadZero.page x) (idx x).
Definition accept i:=CsrPathRowFf.allow (CsrPathRowFf.state i).
Definition check f i:=
 let p:=at_row i in
 drives_b f (land32 p) 32 (VExprBinOp VBinBAnd (tap_expr 32 (deps i)) (node 165934)) &&
 drives_b f (conflict p) 1 (VExprUniOp VUniOr (op (land32 p))) &&
 drives_b f (killed p) 1 (la (node 7241) (op (conflict p))) &&
 drives_b f (accept i) 1 (VExprUniOp VUniNot (op (killed p))).
Lemma cert : let f:=cache ps in forallb (check f) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma detected d st i : observed d st -> (i<64)%nat ->
 flag st (id (accept i))=true -> flag st 89879=false -> flag st 236994=true ->
 Z.land (pick st 32 (deps i)) (word st 165934)=0.
Proof.
 intros H I Y F K.
 pose proof (proj1 (forallb_forall _ _) cert _ (proj2 (in_seq 64 0 i) ltac:(lia))) as T.
 unfold check in T. cbv zeta in T. rewrite !andb_true_iff in T.
 destruct T as [[[A B] C] D].
 assert (P:proper 32 (deps i)).
 { split;[exact (width_of _ _ _ (proj1 (proj2 (proj2 (GprIqStage.verified _ I)))))|].
   change (0<=38 /\ 38+32<=165 /\ 165<2^32);lia. }
 pose proof (ArbKill.conflict _ _ H _ _ _ P (drives_ok _ _ _ _ A)
   (drives_ok _ _ _ _ B)) as W.
 pose proof (ArbKill.invert _ _ H 175015 288 208 89879 _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))) as N.
 pose proof (CsrIrq.land _ _ H 7241 295 220 236994 175015 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) N) as M.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (drives_ok _ _ _ _ C) M W) as G.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ (drives_ok _ _ _ _ D) G) as L0.
 rewrite (ReadRoute.bit_value _ _ _ _ L0),F,K,!andb_true_l,negb_involutive,Z.eqb_eq in Y.
 exact Y.
Qed.
End StqFastTypeQBHeldIntMaskPins.
