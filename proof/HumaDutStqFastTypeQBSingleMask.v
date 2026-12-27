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

From Huma Require Import HumaDutGprPermitPins HumaDutArbKill HumaDutCsrIrq.
Import GprPermitFast.
From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutStqFastTypeQBSingleFf.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutStqFastTypeQPins.
From Huma Require Import HumaDutStqFastTypeAmoWire HumaDutStqFastTypeAmoCond HumaDutStqFastTypeQBSingleFf HumaDutNpcDeepTagBits.
Module StqFastTypeQBSingleMask.
Import ReadZero WbRobMask.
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
Local Definition pin_at (k p i:Z) := ReadZero.L k (Z.to_nat p) (Z.to_nat i).
Definition rows:=[
 R (pin_at 27568 762 362) (pin_at 27569 764 233) (pin_at 27570 765 603);
 R (pin_at 27624 762 364) (pin_at 27625 764 235) (pin_at 27626 765 604);
 R (pin_at 27682 762 366) (pin_at 27683 764 237) (pin_at 27684 765 605);
 R (pin_at 27739 762 368) (pin_at 27740 764 239) (pin_at 27741 765 606);
 R (pin_at 27795 762 370) (pin_at 27796 764 241) (pin_at 27797 765 607);
 R (pin_at 27851 762 372) (pin_at 27852 764 243) (pin_at 27853 765 608);
 R (pin_at 27909 762 374) (pin_at 27910 764 245) (pin_at 27911 765 609);
 R (pin_at 27966 762 376) (pin_at 27967 764 247) (pin_at 27968 765 610);
 R (pin_at 28022 762 378) (pin_at 28023 764 249) (pin_at 28024 765 611);
 R (pin_at 28079 762 380) (pin_at 28080 764 251) (pin_at 28081 765 612);
 R (pin_at 28135 762 382) (pin_at 28136 764 253) (pin_at 28137 765 613);
 R (pin_at 28191 762 384) (pin_at 28192 764 255) (pin_at 28193 765 614);
 R (pin_at 28248 762 386) (pin_at 28249 764 257) (pin_at 28250 765 615);
 R (pin_at 28304 762 388) (pin_at 28305 764 259) (pin_at 28306 765 616);
 R (pin_at 28361 762 390) (pin_at 28362 764 261) (pin_at 28363 765 617);
 R (pin_at 28418 762 392) (pin_at 28419 764 263) (pin_at 28420 765 618);
 R (pin_at 28476 762 394) (pin_at 28477 764 265) (pin_at 28478 765 619);
 R (pin_at 28533 762 396) (pin_at 28534 764 267) (pin_at 28535 765 620);
 R (pin_at 28591 762 398) (pin_at 28592 764 269) (pin_at 28593 765 621);
 R (pin_at 28650 762 400) (pin_at 28651 764 271) (pin_at 28652 765 622);
 R (pin_at 28709 762 402) (pin_at 28710 764 273) (pin_at 28711 765 623);
 R (pin_at 28767 762 404) (pin_at 28768 764 275) (pin_at 28769 765 624);
 R (pin_at 28825 762 406) (pin_at 28826 764 277) (pin_at 28827 765 625);
 R (pin_at 28883 762 408) (pin_at 28885 764 279) (pin_at 28886 765 626);
 R (pin_at 28942 762 410) (pin_at 28943 764 281) (pin_at 28944 765 627);
 R (pin_at 28998 762 412) (pin_at 28999 764 283) (pin_at 29000 765 628);
 R (pin_at 29054 762 414) (pin_at 29055 764 285) (pin_at 29056 765 629);
 R (pin_at 29112 762 416) (pin_at 29113 764 287) (pin_at 29114 765 630);
 R (pin_at 29169 762 418) (pin_at 29170 764 289) (pin_at 29171 765 631);
 R (pin_at 29225 762 420) (pin_at 29226 764 291) (pin_at 29227 765 632);
 R (pin_at 29282 762 422) (pin_at 29283 764 293) (pin_at 29284 765 633);
 R (pin_at 29339 762 424) (pin_at 29340 764 295) (pin_at 29341 765 634);
 R (pin_at 29396 762 426) (pin_at 29397 764 297) (pin_at 29398 765 635);
 R (pin_at 29452 762 428) (pin_at 29454 764 299) (pin_at 29455 765 636);
 R (pin_at 29509 762 430) (pin_at 29510 764 301) (pin_at 29511 765 637);
 R (pin_at 29566 762 432) (pin_at 29567 764 303) (pin_at 29568 765 638);
 R (pin_at 29623 762 434) (pin_at 29624 764 305) (pin_at 29625 765 639);
 R (pin_at 29680 762 436) (pin_at 29681 764 307) (pin_at 29682 765 640);
 R (pin_at 29736 762 438) (pin_at 29737 764 309) (pin_at 29738 765 641);
 R (pin_at 29793 762 440) (pin_at 29794 764 311) (pin_at 29795 765 642);
 R (pin_at 29851 762 442) (pin_at 29852 764 313) (pin_at 29853 765 643);
 R (pin_at 29907 762 444) (pin_at 29908 764 315) (pin_at 29909 765 644);
 R (pin_at 29963 762 446) (pin_at 29964 764 317) (pin_at 29965 765 645);
 R (pin_at 30019 762 448) (pin_at 30021 764 319) (pin_at 30022 765 646);
 R (pin_at 30076 762 450) (pin_at 30077 764 321) (pin_at 30079 765 647);
 R (pin_at 30134 762 452) (pin_at 30135 764 323) (pin_at 30136 765 648);
 R (pin_at 30192 762 454) (pin_at 30193 764 325) (pin_at 30194 765 649);
 R (pin_at 30251 762 456) (pin_at 30252 764 327) (pin_at 30253 765 650);
 R (pin_at 30310 762 458) (pin_at 30311 764 329) (pin_at 30312 765 651);
 R (pin_at 30369 762 460) (pin_at 30370 764 331) (pin_at 30371 765 652);
 R (pin_at 30427 762 462) (pin_at 30428 764 333) (pin_at 30429 765 653);
 R (pin_at 30485 762 464) (pin_at 30486 764 335) (pin_at 30487 765 654);
 R (pin_at 30542 762 466) (pin_at 30543 764 337) (pin_at 30544 765 655);
 R (pin_at 30599 762 468) (pin_at 30601 764 339) (pin_at 30602 765 656);
 R (pin_at 30656 762 470) (pin_at 30657 764 341) (pin_at 30658 765 657);
 R (pin_at 30712 762 472) (pin_at 30713 764 343) (pin_at 30714 765 658);
 R (pin_at 30769 762 474) (pin_at 30770 764 345) (pin_at 30771 765 659);
 R (pin_at 30827 762 476) (pin_at 30828 764 347) (pin_at 30829 765 660);
 R (pin_at 30883 762 478) (pin_at 30884 764 349) (pin_at 30885 765 661);
 R (pin_at 30939 762 480) (pin_at 30940 764 351) (pin_at 30941 765 662);
 R (pin_at 30997 762 482) (pin_at 30998 764 353) (pin_at 30999 765 663);
 R (pin_at 31054 762 484) (pin_at 31055 764 355) (pin_at 31056 765 664);
 R (pin_at 31110 762 486) (pin_at 31111 764 357) (pin_at 31112 765 665);
 R (pin_at 31166 762 488) (pin_at 31168 764 359) (pin_at 31169 765 666)].
Definition ps:=[762;764;765;766]%nat.
Definition z:=L 0 0 0.
Definition at_row i:=nth i rows (R z z z).
Definition deps i:=let x:=StqFastTypeAmoCond.result (StqFastTypeAmoWire.item i) in Tap (id x) 165 (Some 38) (ReadZero.page x) (idx x).
Definition accept i:=StqFastTypeQBSingleFf.allow (StqFastTypeQBSingleFf.state i).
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
 { split;[exact (width_of _ _ _ (proj1 (proj2 (proj2 (StqFastTypeAmoWire.wires _ I)))))|].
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
Definition bits i := StqFastTypeAmoCond.flags (StqFastTypeAmoWire.item i).
Definition gates f i:=GprPermitFast.drives_b f (bits i) 32 (NpcDeepTagBits.gate (deps i)).
Lemma all : let f:=WbRobMask.cache [762;763]%nat in forallb (gates f) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins i : (i<64)%nat -> drives (bits i) 32 (NpcDeepTagBits.gate (deps i)).
Proof.
 intros I. exact (GprPositiveMask.extract _ _ _ _ (proj1 (forallb_forall _ _) all i (proj2 (in_seq 64 0 i) ltac:(lia)))).
Qed.
End StqFastTypeQBSingleMask.
