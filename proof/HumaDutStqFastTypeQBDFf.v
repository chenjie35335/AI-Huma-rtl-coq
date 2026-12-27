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

From Huma Require Import HumaDutGprPermitPins.
Import GprPermitFast.
From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutStqFastTypeQBDReady.
From Huma Require Import HumaDutStqFastTypeQBStdCond HumaDutStqFastTypeQBStdWire.
Module StqFastTypeQBDFf.
Import ReadZero GprPermitFast WbRobMask StqFastTypeQBDReady.
Record row := Row {keep:link; kept:link; add:link; open_:link; pass:link; allow:link; accepted:link; reset:link}.
Definition ps:=[288;511;514;621;624;766;767;768]%nat.
Definition rows:=[Row (ReadZero.L 31578 511 1018) (ReadZero.L 31579 514 85) (ReadZero.L 31580 621 1073) (ReadZero.L 53168 288 67) (ReadZero.L 31581 624 274) (ReadZero.L 31582 766 473) (ReadZero.L 31583 767 744) (ReadZero.L 342617 768 436);
Row (ReadZero.L 31636 511 1019) (ReadZero.L 31637 514 86) (ReadZero.L 31638 621 1074) (ReadZero.L 53168 288 67) (ReadZero.L 31639 624 275) (ReadZero.L 31640 766 474) (ReadZero.L 31641 767 745) (ReadZero.L 342607 768 437);
Row (ReadZero.L 31695 511 1020) (ReadZero.L 31696 514 87) (ReadZero.L 31697 621 1075) (ReadZero.L 53168 288 67) (ReadZero.L 31698 624 276) (ReadZero.L 31699 766 475) (ReadZero.L 31700 767 746) (ReadZero.L 342432 768 438);
Row (ReadZero.L 31754 511 1021) (ReadZero.L 31755 514 88) (ReadZero.L 31756 621 1076) (ReadZero.L 53168 288 67) (ReadZero.L 31757 624 277) (ReadZero.L 31758 766 476) (ReadZero.L 31759 767 747) (ReadZero.L 342314 768 439);
Row (ReadZero.L 31812 511 1022) (ReadZero.L 31813 514 89) (ReadZero.L 31814 621 1077) (ReadZero.L 53168 288 67) (ReadZero.L 31815 624 278) (ReadZero.L 31816 766 477) (ReadZero.L 31817 767 748) (ReadZero.L 342229 768 440);
Row (ReadZero.L 31870 511 1023) (ReadZero.L 31871 514 90) (ReadZero.L 31872 621 1078) (ReadZero.L 53168 288 67) (ReadZero.L 31873 624 279) (ReadZero.L 31874 766 478) (ReadZero.L 31875 767 749) (ReadZero.L 342182 768 441);
Row (ReadZero.L 31928 511 1024) (ReadZero.L 31929 514 91) (ReadZero.L 31930 621 1079) (ReadZero.L 53168 288 67) (ReadZero.L 31931 624 280) (ReadZero.L 31932 766 479) (ReadZero.L 31933 767 750) (ReadZero.L 342171 768 442);
Row (ReadZero.L 31986 511 1025) (ReadZero.L 31987 514 92) (ReadZero.L 31988 621 1080) (ReadZero.L 53168 288 67) (ReadZero.L 31989 624 281) (ReadZero.L 31990 766 480) (ReadZero.L 31991 767 751) (ReadZero.L 342155 768 443);
Row (ReadZero.L 32042 511 1026) (ReadZero.L 32043 514 93) (ReadZero.L 32044 621 1081) (ReadZero.L 53168 288 67) (ReadZero.L 32045 624 282) (ReadZero.L 32046 766 481) (ReadZero.L 32047 767 752) (ReadZero.L 341909 768 444);
Row (ReadZero.L 32098 511 1027) (ReadZero.L 32099 514 94) (ReadZero.L 32100 621 1082) (ReadZero.L 53168 288 67) (ReadZero.L 32101 624 283) (ReadZero.L 32102 766 482) (ReadZero.L 32103 767 753) (ReadZero.L 341834 768 445);
Row (ReadZero.L 32155 511 1028) (ReadZero.L 32156 514 95) (ReadZero.L 32158 621 1083) (ReadZero.L 53168 288 67) (ReadZero.L 32159 624 284) (ReadZero.L 32160 766 483) (ReadZero.L 32161 767 754) (ReadZero.L 341744 768 446);
Row (ReadZero.L 32213 511 1029) (ReadZero.L 32214 514 96) (ReadZero.L 32215 621 1084) (ReadZero.L 53168 288 67) (ReadZero.L 32216 624 285) (ReadZero.L 32217 766 484) (ReadZero.L 32218 767 755) (ReadZero.L 341720 768 447);
Row (ReadZero.L 32270 511 1030) (ReadZero.L 32271 514 97) (ReadZero.L 32272 621 1085) (ReadZero.L 53168 288 67) (ReadZero.L 32273 624 286) (ReadZero.L 32274 766 485) (ReadZero.L 32275 767 756) (ReadZero.L 341707 768 448);
Row (ReadZero.L 32326 511 1031) (ReadZero.L 32327 514 98) (ReadZero.L 32328 621 1086) (ReadZero.L 53168 288 67) (ReadZero.L 32329 624 287) (ReadZero.L 32331 766 486) (ReadZero.L 32332 767 757) (ReadZero.L 341469 768 449);
Row (ReadZero.L 32383 511 1032) (ReadZero.L 32384 514 99) (ReadZero.L 32385 621 1087) (ReadZero.L 53168 288 67) (ReadZero.L 32386 624 288) (ReadZero.L 32387 766 487) (ReadZero.L 32388 767 758) (ReadZero.L 341412 768 450);
Row (ReadZero.L 32440 511 1033) (ReadZero.L 32441 514 100) (ReadZero.L 32442 621 1088) (ReadZero.L 53168 288 67) (ReadZero.L 32443 624 289) (ReadZero.L 32444 766 488) (ReadZero.L 32445 767 759) (ReadZero.L 341316 768 451)].

Definition state i := nth i rows (Row z z z z z z z z).
Definition occ i:=valid (at_row i).
Definition enabled:=L 53168 288 67.
Definition wired (f:lookup_fn) l a b c :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k w false None (VExprBinOp VBinBAnd (VExprCast n (VExprCond x y z)) m)) =>
    (k=?id l) && (w=?1) && same n (RV.num 1) && same m (RV.lit 1 (2^1-1)) &&
     same x a && same y b && same z c
 | _=>false end.
Lemma mux ps l a b c : wired (cache ps) l a b c=true ->
 drives l 1 (VExprCond a b c).
Proof.
 unfold wired,drives. rewrite cache_ok.
 destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
 destruct e;try discriminate. repeat match goal with
 | |- context [match ?x with _=>_ end] => is_var x;destruct x;try discriminate
 end.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[[[[[-> ->] A] B] C] D] E].
 now rewrite (same_ok _ _ A),(same_ok _ _ B),(same_ok _ _ C),(same_ok _ _ D),(same_ok _ _ E).
Qed.

Definition ff_b (f:lookup_fn) k l :=
 match f (ReadZero.page k) (idx k) with
 | Some (RV.Eqn j 1 true None e) => (j=?id k) && same e (RV.resize 1 (op l))
 | _=>false end.
Lemma save ps k l : ff_b (cache ps) k l=true -> saves k 1 l.
Proof.
 unfold ff_b,saves. rewrite cache_ok.
 destruct (row_at _ _ _) as [[j n c a e]|];try discriminate.
 destruct n as [|[p|p|]|];try discriminate. destruct c,a;try discriminate.
 rewrite andb_true_iff,Z.eqb_eq. intros [-> E]. now rewrite (same_ok _ _ E).
Qed.
Definition check f i:=let p:=state i in
 shape_b f (occ i) 1 && shape_b f (keep p) 1 &&
 drives_b f (kept p) 1 (la (op (occ i)) (op (keep p))) &&
 drives_b f (add p) 1 (VExprBinOp VBinLOr (op (kept p)) (op (StqFastTypeQBStdCond.enable (StqFastTypeQBStdWire.item i)))) &&
 shape_b f (allow p) 1 && drives_b f (pass p) 1 (la (op (add p)) (op enabled)) &&
 drives_b f (accepted p) 1 (la (op (pass p)) (op (allow p))) &&
 wired f (reset p) (node 2) (op (accepted p)) (RV.lit 1 0) &&
 ff_b f (occ i) (reset p).
Definition pages:=(620%nat::853%nat::854%nat::288%nat::ps).
Lemma cert : let f:=cache pages in forallb (check f) (seq 0 16)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ports i : (i<16)%nat -> let p:=state i in
 atwidth (occ i) 1 /\ atwidth (keep p) 1 /\
 drives (kept p) 1 (la (op (occ i)) (op (keep p))) /\
 drives (add p) 1 (VExprBinOp VBinLOr (op (kept p)) (op (StqFastTypeQBStdCond.enable (StqFastTypeQBStdWire.item i)))) /\
 atwidth (allow p) 1 /\ drives (pass p) 1 (la (op (add p)) (op enabled)) /\
 drives (accepted p) 1 (la (op (pass p)) (op (allow p))) /\
 drives (reset p) 1 (ReadZero.keep 1 (op (accepted p))) /\
 saves (occ i) 1 (reset p).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) cert i (proj2 (in_seq 16 0 i) ltac:(lia))) as T.
 unfold check in T. rewrite !andb_true_iff in T. destruct T as ((((((((A&B)&C)&D)&E)&F)&G)&J)&K).
 refine (conj (GprPositiveMask.width _ _ _ A) (conj (GprPositiveMask.width _ _ _ B) _)).
 refine (conj (GprPositiveMask.extract _ _ _ _ C) (conj (GprPositiveMask.extract _ _ _ _ D) _)).
 refine (conj (GprPositiveMask.width _ _ _ E) (conj (GprPositiveMask.extract _ _ _ _ F) _)).
 exact (conj (GprPositiveMask.extract _ _ _ _ G) (conj (mux _ _ _ _ _ J) (save _ _ _ K))).
Qed.
End StqFastTypeQBDFf.
