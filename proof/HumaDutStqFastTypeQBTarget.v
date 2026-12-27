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

Import Bus.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutWbRobMask HumaDutReadRoute.
From Huma Require Import HumaDutStq.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutStqUpdate.
Import Stq StqWrite.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqDataMatch HumaDutStqDataHit.
From Huma Require Import HumaDutStqDataRows.

From Huma Require Import HumaDutStqStaTrRows.
From Huma Require Import HumaDutStqDataMatch HumaDutStqDataHit HumaDutStqFastTypeQBPayloadPins.
Module StqFastTypeQBTarget.

Import StqStaTrRows StqUpdate StqFastTypeQBPayloadPins (row_b,row_sound).
Local Opaque StqUpdate.port_at StqUpdate.all tab.
Record path:=Path {address:pin;enabled:pin;test:Z->pin;hit:tree->pin}.
Definition c0 q:=nth (Z.to_nat q) [(Pin 117769 512 109);(Pin 117945 512 110);(Pin 118124 512 111);(Pin 118305 512 112);(Pin 118481 512 113);(Pin 118659 512 114);(Pin 118838 512 115);(Pin 119018 512 116);(Pin 119197 512 117);(Pin 119375 512 118);(Pin 119556 512 119);(Pin 119733 512 120);(Pin 119911 512 121);(Pin 120094 512 122);(Pin 120269 512 123);(Pin 120449 512 124);(Pin 120626 512 125);(Pin 120805 512 126);(Pin 120984 512 127);(Pin 121161 512 128);(Pin 121341 512 129);(Pin 121521 512 130);(Pin 121697 512 131);(Pin 121879 512 132);(Pin 122055 512 133);(Pin 122234 512 134);(Pin 122414 512 135);(Pin 122591 512 136);(Pin 122768 512 137);(Pin 122947 512 138);(Pin 123126 512 139);(Pin 123306 512 140);(Pin 123482 512 141);(Pin 123663 512 142);(Pin 123841 512 143);(Pin 124019 512 144);(Pin 124200 512 145);(Pin 124376 512 146);(Pin 124555 512 147);(Pin 124733 512 148);(Pin 124910 512 149);(Pin 125086 512 150);(Pin 125270 512 151);(Pin 125453 512 152);(Pin 125635 512 153);(Pin 125812 512 154);(Pin 125987 512 155);(Pin 126166 512 156);(Pin 126342 512 157);(Pin 126523 512 158);(Pin 126698 512 159);(Pin 126871 512 160);(Pin 127053 512 161);(Pin 127229 512 162);(Pin 127406 512 163);(Pin 127584 512 164);(Pin 127756 512 165);(Pin 127913 512 166);(Pin 128070 512 167);(Pin 128226 512 168);(Pin 128382 512 169);(Pin 128540 512 170);(Pin 128700 512 171);(Pin 128875 512 172)] (Pin 0 0 0).
Definition p0 := Path (Pin 282257 510 1157) (Pin 282259 510 1159) c0 h0.
Definition c1 q:=nth (Z.to_nat q) [(Pin 117777 512 400);(Pin 117952 512 401);(Pin 118132 512 402);(Pin 118312 512 403);(Pin 118489 512 404);(Pin 118666 512 405);(Pin 118846 512 406);(Pin 119025 512 407);(Pin 119205 512 408);(Pin 119382 512 409);(Pin 119564 512 410);(Pin 119740 512 411);(Pin 119919 512 412);(Pin 120101 512 413);(Pin 120277 512 414);(Pin 120456 512 415);(Pin 120633 512 416);(Pin 120812 512 417);(Pin 120992 512 418);(Pin 121168 512 419);(Pin 121349 512 420);(Pin 121528 512 421);(Pin 121705 512 422);(Pin 121886 512 423);(Pin 122062 512 424);(Pin 122241 512 425);(Pin 122422 512 426);(Pin 122598 512 427);(Pin 122776 512 428);(Pin 122954 512 429);(Pin 123134 512 430);(Pin 123313 512 431);(Pin 123490 512 432);(Pin 123670 512 433);(Pin 123848 512 434);(Pin 124026 512 435);(Pin 124208 512 436);(Pin 124383 512 437);(Pin 124563 512 438);(Pin 124740 512 439);(Pin 124918 512 440);(Pin 125093 512 441);(Pin 125278 512 442);(Pin 125460 512 443);(Pin 125643 512 444);(Pin 125819 512 445);(Pin 125995 512 446);(Pin 126173 512 447);(Pin 126350 512 448);(Pin 126530 512 449);(Pin 126705 512 450);(Pin 126878 512 451);(Pin 127061 512 452);(Pin 127236 512 453);(Pin 127414 512 454);(Pin 127591 512 455);(Pin 127763 512 456);(Pin 127920 512 457);(Pin 128077 512 458);(Pin 128233 512 459);(Pin 128389 512 460);(Pin 128547 512 461);(Pin 128708 512 462);(Pin 128882 512 463)] (Pin 0 0 0).
Definition p1 := Path (Pin 282246 510 1161) (Pin 282248 510 1163) c1 h1.
Definition c2 q:=nth (Z.to_nat q) [(Pin 117786 512 691);(Pin 117960 512 692);(Pin 118140 512 693);(Pin 118319 512 694);(Pin 118497 512 695);(Pin 118674 512 696);(Pin 118853 512 697);(Pin 119033 512 698);(Pin 119213 512 699);(Pin 119390 512 700);(Pin 119572 512 701);(Pin 119748 512 702);(Pin 119927 512 703);(Pin 120109 512 704);(Pin 120285 512 705);(Pin 120464 512 706);(Pin 120641 512 707);(Pin 120820 512 708);(Pin 121000 512 709);(Pin 121176 512 710);(Pin 121358 512 711);(Pin 121535 512 712);(Pin 121713 512 713);(Pin 121894 512 714);(Pin 122070 512 715);(Pin 122249 512 716);(Pin 122429 512 717);(Pin 122606 512 718);(Pin 122784 512 719);(Pin 122961 512 720);(Pin 123142 512 721);(Pin 123321 512 722);(Pin 123498 512 723);(Pin 123679 512 724);(Pin 123856 512 725);(Pin 124034 512 726);(Pin 124215 512 727);(Pin 124391 512 728);(Pin 124571 512 729);(Pin 124747 512 730);(Pin 124927 512 731);(Pin 125101 512 732);(Pin 125286 512 733);(Pin 125468 512 734);(Pin 125651 512 735);(Pin 125827 512 736);(Pin 126002 512 737);(Pin 126181 512 738);(Pin 126358 512 739);(Pin 126537 512 740);(Pin 126713 512 741);(Pin 126886 512 742);(Pin 127069 512 743);(Pin 127244 512 744);(Pin 127422 512 745);(Pin 127599 512 746);(Pin 127770 512 747);(Pin 127927 512 748);(Pin 128084 512 749);(Pin 128240 512 750);(Pin 128396 512 751);(Pin 128555 512 752);(Pin 128716 512 753);(Pin 128889 512 754)] (Pin 0 0 0).
Definition p2 := Path (Pin 282235 510 1165) (Pin 282237 510 1167) c2 h2.

Definition valid_p p := at_pin (address p) 6 /\ at_pin (enabled p) 1.
Lemma pins : valid_p p0 /\ valid_p p1 /\ valid_p p2.
Proof. vm_compute;repeat constructor. Qed.
Definition unit p:=StqDataRows.Src (enabled p) (address p) (address p) (address p) (address p).
Definition cond p q := VExprBinOp VBinLAnd (ref (enabled p)) (ref (test p q)).
Definition run f p q := row_b f (test p q) 1 (StqDataMatch.slot_test (unit p) q) &&
 row_b f (hit p (gates q)) 1 (cond p q).
Local Definition memo := WbRobMask.cache [512;514;515]%nat.
Lemma checked : forallb (fun n=>let q:=Z.of_nat n in run memo p0 q && run memo p1 q && run memo p2 q) (seq 0 64)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma rows p q : 0<=q<64 -> (p=p0 \/ p=p1 \/ p=p2) ->
 drives (test p q) 1 (StqDataMatch.slot_test (unit p) q) /\
 drives (hit p (gates q)) 1 (cond p q).
Proof.
 intros Q P.
 pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as K.
 cbv beta zeta in K. rewrite Z2Nat.id,!andb_true_iff in K by lia.
 assert (A:run memo p q=true) by (destruct P as [-> | [-> | -> ]]; tauto).
 unfold run in A;rewrite andb_true_iff in A.
 destruct A as [A B]. apply row_sound in A,B. unfold route_eq,memo in A,B.
 rewrite WbRobMask.cache_ok in A,B. exact (conj A B).
Qed.
Lemma decode d st p q : observed d st -> 0<=q<64 -> (p=p0 \/ p=p1 \/ p=p2) ->
 flag_of st (hit p (gates q))=true ->
 flag_of st (enabled p)=true /\ word st (id (address p))=q.
Proof.
 intros H Q P V. destruct (rows _ _ Q P) as [A B].
 assert (C:valid_p p) by (destruct P as [-> | [-> | -> ]];pose proof pins;tauto).
 destruct C as [S T]. pose proof (StqDataHit.slot_eq _ _ H (unit p) q _ Q S A) as G.
 pose proof (ReadRoute.bit_value _ _ _ _ (Stq.conjunction _ _ H _ _ _ _ _ B
    (flagbit _ _ H _ T) G)) as W.
 change (flag_of st (hit p (gates q))=(flag_of st (enabled p) && (word st (id (address p)) =? q))) in W.
 rewrite W,andb_true_iff,Z.eqb_eq in V. exact V.
Qed.
End StqFastTypeQBTarget.
