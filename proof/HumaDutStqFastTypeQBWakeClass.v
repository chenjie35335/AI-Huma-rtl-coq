From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutArbKill.
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback HumaDutStqFastTypeQBHeldClass.

From Huma Require Import HumaDutStqFastTypeQBWakeBroadcast.
From Huma Require Import HumaDutStqFastTypeQBWakePlans.
From Huma Require Import HumaDutStqFastTypeQBHeldDecode.
Module StqFastTypeQBWakeClass.
Import StqFastTypeQBHeldClass StqFastTypeQBHeldDecode StqFastTypeQBWakePlans.
Definition slow l:=nth l [(L 7246 405 24);(L 7253 425 124);(L 7261 445 904);(L 7269 457 954);(L 7275 474 880);(L 7281 487 99)] (L 0 0 0).
Definition mult l:=nth l [(L 7244 402 113);(L 7251 419 479);(L 7259 442 52);(L 7266 456 117);(L 7273 472 948);(L 7279 485 258)] (L 0 0 0).
Definition divi l:=nth l [(L 7245 402 114);(L 7252 419 480);(L 7260 442 53);(L 7268 456 118);(L 7274 472 949);(L 7280 485 259)] (L 0 0 0).
Definition checkbits l:=nth l [(L 16325 405 26);(L 16484 425 126);(L 16643 445 906);(L 16800 457 956);(L 16957 474 882);(L 17113 487 101)] (L 0 0 0).
Definition allowed_ l:=nth l [(L 53385 383 745);(L 53388 357 301);(L 53390 381 581);(L 53392 357 302);(L 53394 324 65);(L 53395 324 66)] (L 0 0 0).
Definition category st l:=which st (port l).
Lemma pins l : (l<6)%nat ->
 drives (mult l) 1 (compare (port l) 14) /\ drives (divi l) 1 (compare (port l) 15) /\
 drives (slow l) 1 (VExprBinOp VBinLOr (op (mult l)) (op (divi l))) /\
 drives (normal l) 1 (VExprUniOp VUniNot (op (slow l))).
Proof. intro I. do 6 (destruct l;[vm_compute;repeat split|]);lia. Qed.
Lemma short d st l : observed d st -> (l<6)%nat -> flag st (id (ack l))=true ->
 0<=category st l<32 /\ category st l<>14 /\ category st l<>15.
Proof.
 intros H I E. destruct (spec _ I) as (_&_&_&Y&_&A&B&_).
 pose proof (proj2 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ B (width_of _ _ _ A) Y E)) as N.
 destruct (pins _ I) as [C [D [O S0]]].
 pose proof (proj1 (circuit _ I)) as W.
 pose proof (decode _ _ _ 14 _ H W ltac:(lia) C) as T.
 pose proof (decode _ _ _ 15 _ H W ltac:(lia) D) as U.
 pose proof (StqFastTypeQBWakeBroadcast.merged H false _ _ _ _ _ O T U) as R.
 rewrite (ReadRoute.bit_value _ _ _ _ (ArbKill.invert _ _ H _ _ _ _ _ S0 R)),
    negb_true_iff,orb_false_iff,!Z.eqb_neq in N.
 split;[exact (proj1 (good_tap _ _ H 5 _ ltac:(lia) (proj1 W)))|exact N].
Qed.
Definition masks:=[0;64;81794;81858;16384;16448;98178;98242;32768;114562].
Definition possible n:=existsb (Z.eqb n) masks=true.
Definition decision n x := (x=?14) || (x=?15) || (x=?6) || (lane_bit 81794 x=?1) || (Z.land n (hot x)=?0).
Lemma table:forallb (fun n=>forallb (fun i=>decision n (Z.of_nat i)) (seq 0 32)) masks=true.
Proof. vm_compute;reflexivity. Qed.
Lemma admitted n x : possible n -> 0<=x<32 -> x<>14 -> x<>15 -> x<>6 ->
 lane_bit 81794 x<>1 -> Z.land n (hot x)=0.
Proof.
 intros P I A B C D. unfold possible in P. apply existsb_exists in P as [m [M T]].
 apply Z.eqb_eq in T. subst m. pose proof (proj1 (forallb_forall _ _) table n M) as F.
 pose proof (proj1 (forallb_forall _ _) F (Z.to_nat x) ltac:(apply in_seq;lia)) as X.
 unfold decision in X. rewrite Z2Nat.id,!orb_true_iff,!Z.eqb_eq in X by lia. tauto.
Qed.
End StqFastTypeQBWakeClass.
