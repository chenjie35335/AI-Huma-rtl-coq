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
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux Select.
Module ExLoadResponse.
Record packet := Packet {
  entry:link; is_load:bool;
  enabled:link; dest:link; result_word:link; inverse:link; nonzero:link; reply:link }.
Definition part p a b := if is_load p then t (entry p) 185 a else t (entry p) 166 b.
Definition masked p := part p 68 162.
Definition preg p := part p 138 45.
Definition forwarded p := part p 103 119.
Definition depends p := part p 145 5.
Definition number p := part p 178 38.
Definition certified p :=
  proper 1 (masked p) /\ proper 7 (preg p) /\ proper 32 (forwarded p) /\
  atwidth (reply p) 32 /\
  drives (inverse p) 1 (VExprUniOp VUniNot (tap_expr 1 (masked p))) /\
  drives (nonzero p) 1 (VExprUniOp VUniOr (tap_expr 7 (preg p))) /\
  drives (enabled p) 1 (la (op (inverse p)) (op (nonzero p))) /\
  drives (dest p) 7 (VExprCond (tap_expr 1 (masked p)) (RV.lit 7 0) (tap_expr 7 (preg p))) /\
  drives (result_word p) 32 (VExprCond (tap_expr 1 (masked p)) (tap_expr 32 (forwarded p)) (op (reply p))).
Definition blocked st p := pick st 1 (masked p) =? 1.
Definition target_tag st p := if blocked st p then 0 else pick st 7 (preg p).
Definition target_data st p := if blocked st p then pick st 32 (forwarded p) else word st (id (reply p)).
Definition decoded st p :=
  word st (id (enabled p)) = Z.b2z (negb (target_tag st p =? 0)) /\
  word st (id (dest p)) = target_tag st p /\ word st (id (result_word p)) = target_data st p.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Lemma conditional l w q a b f x y :
  0 < w -> drives l w (VExprCond q a b) ->
  ev d st q = value 1 (Z.b2z f) ->
  good d st w a x -> good d st w b y ->
  word st (id l) = if f then x else y.
Proof.
  intros W T F [U X] [V Y]. apply (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ T)).
  apply (compute _ _ H _ _ _ _ _ _ T).
  apply Pack.resize_same;[exact W|destruct f;assumption|].
  unfold ev. cbn [evalExpr]. unfold ev in F,X,Y. rewrite F,X,Y. destruct f;reflexivity.
Qed.
Lemma packet_value p : certified p -> decoded st p.
Proof.
  intros (M & P & F & R & I & N & E & T & D).
  destruct (good_tap _ _ H 1 _ ltac:(lia) M) as [U V].
  pose proof (good_tap _ _ H 7 _ ltac:(lia) P) as X.
  assert (B : ev d st (tap_expr 1 (masked p)) = value 1 (Z.b2z (blocked st p))).
  { unfold blocked. rewrite V. destruct (bool1 _ U) as [b ->]. destruct b;reflexivity. }
  assert (A : rd d st (id (inverse p)) = value 1 (Z.b2z (negb (blocked st p)))).
  { apply (compute _ _ H _ _ _ _ _ _ I).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in B. rewrite B.
    destruct (blocked st p);reflexivity. }
  assert (Z0 : rd d st (id (nonzero p)) = value 1 (Z.b2z (negb (pick st 7 (preg p) =? 0)))).
  { apply (compute _ _ H _ _ _ _ _ _ N). destruct X as [C Y].
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in Y. rewrite Y.
    set (x := pick st 7 (preg p)) in *.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (x mod 2^7 =? 0))))) =
      value 1 (Z.b2z (negb (x =? 0)))).
    rewrite (Z.mod_small _ _ C). destruct (x =? 0);reflexivity. }
  split.
  - pose proof (logical d st H _ _ _ _ _ E A Z0) as En.
    rewrite (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ E) En).
    unfold target_tag. destruct (blocked st p);reflexivity.
  - split.
    + apply (conditional _ 7 _ _ _ _ 0 (pick st 7 (preg p)) ltac:(lia) T B); [split;[cbn;lia|reflexivity]|exact X].
    + exact (conditional _ 32 _ _ _ _ _ _ ltac:(lia) D B
        (good_tap _ _ H 32 _ ltac:(lia) F) (PhysicalPc.get _ _ H _ _ _ _ R)).
Qed.
End Circuit.
End ExLoadResponse.
