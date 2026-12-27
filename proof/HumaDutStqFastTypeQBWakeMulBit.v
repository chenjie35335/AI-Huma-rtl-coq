From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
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
From Huma Require Import HumaDutPrfEdge HumaDutReadRoute.
Import PrfEdge.

From Huma Require Import HumaDutStatusBits.

From Huma Require Import HumaDutExMulResult HumaDutExMulCapture HumaDutCapture.

From Huma Require Import HumaDutExMulIdle.

Module StqFastTypeQBWakeMulBit.
Import ExMulResult StatusBits ExMulCapture.
Lemma projected x y : field (packed x y) 111 1=field x 33 1.
Proof.
  unfold packed. repeat split; apply field_ext;try lia;try (apply range_field;lia);
    intros i I; rewrite part_bit by lia;
    match goal with |- context [ ?a <? ?b ] => destruct (a <? b) eqn:D;
      [apply Z.ltb_lt in D|apply Z.ltb_ge in D];try lia end;
    rewrite !field_bit by lia;f_equal;lia.
Qed.
Lemma latch st after k a b x :
 PrfEdge.timing st after -> bank k a b -> Capture.ff 1 (direct x 1) (ReadZero.t k 158 111) ->
 word after (id x)=field (word st (id a)) 33 1.
Proof.
  intros (d & f & H & _ & R & J & U) (A & B & L & D) X.
  pose proof (good_tap _ _ H 79 _ ltac:(lia) A) as [_ V].
  pose proof (good_tap _ _ H 79 _ ltac:(lia) B) as [_ Q].
  pose proof (join_value d st 79 79 _ _ _ _ ltac:(lia) ltac:(lia) V Q) as T.
  pose proof (masked_value d st H k 158 _ true _ D ltac:(lia)
    (StatusBits.bound _ _ 79 79 ltac:(lia) ltac:(lia)) R T) as K.
  rewrite (proj1 (typed _ _ H _ _ _ _ L)) in K.
  assert (M:word st (id k) = packed (word st (id a)) (word st (id b))).
  { unfold word at 1. rewrite K. reflexivity. }

 pose proof (Capture.capture _ _ _ J U _ _ _ X) as AX.
 change (word after (id x) = field (word st (id k)) 111 1) in AX.
 rewrite AX,M. apply projected.
Qed.
Import ExMulIdle.
Lemma accepted d st p : observed d st -> table p -> flag st (id (survivor1 p))=false ->
 flag st (id (en p))=true -> flag st (id (accept p))=true.
Proof.
 intros H (V & A & B & R & K & E & X & Y & T & F & S & P) N M.
 pose proof (tap_bit _ _ H _ _ _ E) as O. rewrite M in O.
 assert (U:atwidth (survivor1 p) 1) by exact (width_of _ _ _ Y).
 assert (L:atwidth (survivor0 p) 1) by exact (width_of _ _ _ X).
 pose proof (tap_bit _ _ H _ _ _ U) as Z. rewrite N in Z.
 pose proof (join_value d st 1 1 (op (survivor1 p)) (op (survivor0 p)) 0 (Z.b2z (flag st (id (survivor0 p))))
    ltac:(lia) ltac:(lia) Z (tap_bit _ _ H _ _ _ L)) as G.
 assert (D1:PhysicalGuard.read d st (id (full p)) false).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ F). unfold ev,RV.resize,RV.cast.
    cbn [evalExpr]. fold (ev d st). unfold survivors. replace (1+1) with 2 in G by reflexivity. rewrite G. destruct (flag st (id (survivor0 p)));reflexivity. }
 assert (D2:PhysicalGuard.read d st (id (space p)) true).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ S). unfold ev,op,node,RV.resize,RV.cast.
    cbn [evalExpr]. unfold PhysicalGuard.read in D1. rewrite D1. reflexivity. }
 exact (ReadRoute.bit_value _ _ _ true (logical _ _ H _ _ _ true true P O D2)).
Qed.
End StqFastTypeQBWakeMulBit.
