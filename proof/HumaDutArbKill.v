From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
Module ArbKill.
Record request := Request {
  valid_in : link; dest_en : tap; deps : tap;
  live : link; selected : link; intersection : link;
  overlap : link; killed : link; survives : link; pulse : link }.
Definition certified r :=
  atwidth (valid_in r) 1 /\ proper 1 (dest_en r) /\ proper 32 (deps r) /\
  drives (live r) 1 (la (node 35021) (op (valid_in r))) /\
  drives (selected r) 1 (la (op (live r)) (tap_expr 1 (dest_en r))) /\
  drives (intersection r) 32 (VExprBinOp VBinBAnd (tap_expr 32 (deps r)) (node 165934)) /\
  drives (overlap r) 1 (VExprUniOp VUniOr (op (intersection r))) /\
  drives (killed r) 1 (la (node 236994) (op (overlap r))) /\
  drives (survives r) 1 (VExprUniOp VUniNot (op (killed r))) /\
  drives (pulse r) 1 (la (op (selected r)) (op (survives r))).
Definition keep st r :=
  (negb (flag st 89879) && flag st (id (valid_in r)) && (pick st 1 (dest_en r) =? 1)) &&
  negb (flag st 236994 && negb (Z.land (pick st 32 (deps r)) (word st 165934) =? 0)).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma invert k p n g b :
  row_at cells p n = Some (assignment k 1 (VExprUniOp VUniNot (node g))) ->
  B g b -> B k (negb b).
Proof.
  intros R G. apply (compute _ _ H _ _ _ _ _ _ R).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in G.
  rewrite G. destruct b;reflexivity.
Qed.
Lemma conflict x m b :
  proper 32 x ->
  drives m 32 (VExprBinOp VBinBAnd (tap_expr 32 x) (node 165934)) ->
  drives b 1 (VExprUniOp VUniOr (op m)) ->
  B (id b) (negb (Z.land (pick st 32 x) (word st 165934) =? 0)).
Proof.
  intros X M T. destruct (good_tap _ _ H 32 x ltac:(lia) X) as [V A].
  destruct (PhysicalPc.get _ _ H 165934 32 14 707 ltac:(vm_compute;auto)) as [W D].
  set (r:=Z.land (pick st 32 x) (word st 165934)).
  assert (L:r mod 2^32=r).
  { unfold r. rewrite <- Z.land_ones,<- Z.land_assoc,Z.land_ones,(Z.mod_small _ _ W) by lia. reflexivity. }
  assert (G:rd d st (id m)=value 32 r).
  { apply (compute _ _ H _ _ _ _ _ _ M). apply Pack.resize_same;[lia| |].
    - rewrite <- L. apply Z.mod_pos_bound;lia.
    - unfold ev. cbn [evalExpr]. fold (ev d st). rewrite A.
      change (ev d st (node 165934) = value 32 (word st 165934)) in D. rewrite D.
      change (value 32 (Z.land ((pick st 32 x mod 2^32) mod 2^32) ((word st 165934 mod 2^32) mod 2^32)) = value 32 r).
      rewrite !Z.mod_mod,(Z.mod_small _ _ V),(Z.mod_small _ _ W) by lia. reflexivity. }
  apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,op,node,RV.resize,RV.cast.
  cbn [evalExpr]. unfold rd in G. rewrite G.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (r mod 2^32 =? 0))))) =
    value 1 (Z.b2z (negb (r =? 0)))).
  rewrite L. destruct (r =? 0);reflexivity.
Qed.
Lemma permit r : certified r -> flag st (id (pulse r)) = keep st r.
Proof.
  intros (V & D & P & L & S & M & T & K & Y & R).
  pose proof (invert 35021 288 66 89879 _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))) as F.
  pose proof (logical _ _ H _ _ _ (negb (flag st 89879)) (flag st (id (valid_in r))) L F
    (tap_bit _ _ H _ _ _ V)) as A.
  destruct (good_tap _ _ H 1 _ ltac:(lia) D) as [Q E].
  assert (U:ev d st (tap_expr 1 (dest_en r)) = value 1 (Z.b2z (pick st 1 (dest_en r) =? 1))).
  { rewrite E. change (0<=pick st 1 (dest_en r)<2) in Q.
    assert (pick st 1 (dest_en r)=0 \/ pick st 1 (dest_en r)=1) as [->| ->] by lia;reflexivity. }
  pose proof (logical d st H _ _ _ _ _ S A U) as J.
  pose proof (conflict _ _ _ P M T) as C.
  pose proof (logical d st H _ _ _ _ _ K (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) C) as I.
  pose proof (invert _ _ _ _ _ Y I) as N.
  exact (ReadRoute.bit_value _ _ _ _ (logical d st H _ _ _ _ _ R J N)).
Qed.
End Circuit.
End ArbKill.
