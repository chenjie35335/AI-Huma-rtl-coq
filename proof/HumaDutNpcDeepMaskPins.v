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

From Huma Require Import HumaDutNpcDeepIqStage.
From Huma Require Import HumaDutNpcDeepBackFf.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutStqFastTypeQPins.
Module NpcDeepMaskPins.
Import ReadZero NpcDeepIqStage WbRobMask.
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
 R (L 32853 764 633) (L 32854 765 683) (L 32855 766 489);
 R (L 32913 764 635) (L 32914 765 685) (L 32915 766 490);
 R (L 32972 764 637) (L 32974 765 687) (L 32975 766 491);
 R (L 33032 764 639) (L 33033 765 689) (L 33034 766 492);
 R (L 33093 764 641) (L 33094 765 691) (L 33095 766 493);
 R (L 33155 764 643) (L 33156 765 693) (L 33157 766 494);
 R (L 33216 764 645) (L 33217 765 695) (L 33218 766 495);
 R (L 33277 764 647) (L 33279 765 697) (L 33280 766 496);
 R (L 33340 764 649) (L 33341 765 699) (L 33342 766 497);
 R (L 33402 764 651) (L 33403 765 701) (L 33404 766 498);
 R (L 33463 764 653) (L 33464 765 703) (L 33465 766 499);
 R (L 33523 764 655) (L 33524 765 705) (L 33525 766 500);
 R (L 33583 764 657) (L 33585 765 707) (L 33586 766 501);
 R (L 33644 764 659) (L 33645 765 709) (L 33646 766 502);
 R (L 33703 764 661) (L 33704 765 711) (L 33705 766 503);
 R (L 33763 764 663) (L 33764 765 713) (L 33765 766 504);
 R (L 33822 764 665) (L 33823 765 715) (L 33824 766 505);
 R (L 33881 764 667) (L 33883 765 717) (L 33884 766 506);
 R (L 33941 764 669) (L 33942 765 719) (L 33943 766 507);
 R (L 34001 764 671) (L 34002 765 721) (L 34003 766 508);
 R (L 34062 764 673) (L 34063 765 723) (L 34064 766 509);
 R (L 34122 765 1) (L 34123 765 725) (L 34124 766 510);
 R (L 34181 765 3) (L 34183 765 727) (L 34184 766 511);
 R (L 34241 765 5) (L 34242 765 729) (L 34243 766 512);
 R (L 34301 765 7) (L 34302 765 731) (L 34303 766 513);
 R (L 34362 765 9) (L 34363 765 733) (L 34364 766 514);
 R (L 34421 765 11) (L 34422 765 735) (L 34423 766 515);
 R (L 34480 765 13) (L 34482 765 737) (L 34483 766 516);
 R (L 34541 765 15) (L 34542 765 739) (L 34543 766 517);
 R (L 34601 765 17) (L 34602 765 741) (L 34603 766 518);
 R (L 34661 765 19) (L 34662 765 743) (L 34663 766 519);
 R (L 34722 765 21) (L 34723 765 745) (L 34724 766 520)].
Definition ps:=[764;765;766;767]%nat.
Definition z:=L 0 0 0.
Definition at_row i:=nth i rows (R z z z).
Definition deps i:=let x:=NpcDeepIqStage.source (cell i) in Tap (id x) 165 (Some 38) (ReadZero.page x) (idx x).
Definition accept i:=NpcDeepBackFf.allow (NpcDeepBackFf.state i).
Definition check f i:=
 let p:=at_row i in
 drives_b f (land32 p) 32 (VExprBinOp VBinBAnd (tap_expr 32 (deps i)) (node 165934)) &&
 drives_b f (conflict p) 1 (VExprUniOp VUniOr (op (land32 p))) &&
 drives_b f (killed p) 1 (la (node 7241) (op (conflict p))) &&
 drives_b f (accept i) 1 (VExprUniOp VUniNot (op (killed p))).
Lemma cert : let f:=cache ps in forallb (check f) (seq 0 32)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma detected d st i : observed d st -> (i<32)%nat ->
 flag st (id (accept i))=true -> flag st 89879=false -> flag st 236994=true ->
 Z.land (pick st 32 (deps i)) (word st 165934)=0.
Proof.
 intros H I Y F K.
 pose proof (proj1 (forallb_forall _ _) cert _ (proj2 (in_seq 32 0 i) ltac:(lia))) as T.
 unfold check in T. cbv zeta in T. rewrite !andb_true_iff in T.
 destruct T as [[[A B] C] D].
 assert (P:proper 32 (deps i)).
 { split;[exact (width_of _ _ _ (proj1 (proj2 (proj2 (NpcDeepIqStage.verified _ I)))))|].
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
End NpcDeepMaskPins.
