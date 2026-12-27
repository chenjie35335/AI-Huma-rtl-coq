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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExMul HumaDutExMulMask.

From Huma Require Import HumaDutExMulWinner.
Module StqFastTypeQBFwdNext.
Import ExMul ExMulMask ExMulWinner.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Ltac arithmetic_step :=
  intros; unfold ev,RV.resize,RV.cast in *; cbn [evalExpr] in *;
  repeat match goal with
  | K : evalExpr _ _ _ _ _ _ = _ |- _ => progress rewrite K
  end; reflexivity.
Lemma second a b i j k v :
 network 2 (join 2 1 (node a) (node b)) i j k ->
 PhysicalGuard.read d st a v -> PhysicalGuard.read d st b false ->
 rd d st (id k) = value 2 (if v then 2 else 0).
Proof.
 intros T A D.
 pose proof (join_value d st 1 1 (node a) (node b) (Z.b2z v) 0 ltac:(lia) ltac:(lia) A D) as X.
 destruct v.
 - exact (priority _ _ H _ _ _ _ _ _ 1 2 _ T X ltac:(arithmetic_step) ltac:(arithmetic_step) ltac:(arithmetic_step)).
 - exact (priority _ _ H _ _ _ _ _ _ 3 0 _ T X ltac:(arithmetic_step) ltac:(arithmetic_step) ltac:(arithmetic_step)).
Qed.
Lemma combine w l a b x : 0<w -> drives l w (VExprBinOp VBinBOr (op a) (op b)) ->
  Select.good d st w (op a) 0 -> Select.good d st w (op b) x -> Select.good d st w (op l) x.
Proof.
  intros W T [_ P] [X Q]. split;[exact X|].
  apply (Frame.compute _ _ H _ _ _ _ _ _ T). apply Pack.resize_same;[exact W|exact X|].
  unfold ev. cbn [evalExpr]. fold (ev d st). rewrite P,Q.
  change (Sret (HMapBits (szBOr (Build_SZ 0 w false) (Build_SZ x w false))) = value w x).
  unfold szBOr,szNorm,szNormZ. cbn [zof szof snof].
  rewrite Z.max_id,!Z.mod_0_l,Z.lor_0_l,!Z.mod_mod,(Z.mod_small _ _ X)
    by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
End Run.
Lemma alternate0 d st (H:observed d st) : flag st 56645=false ->
 word st 56669 = if flag st 56657 then data st packet56668 else 0.
Proof.
 intro M. pose proof (tap_bit _ _ H 56645 309 8 ltac:(vm_compute;auto)) as D.
  rewrite M in D.
  pose proof (second _ _ H 56657 56645 (L 56662 315 295) (L 56664 322 693) (L 56665 325 112) _
    ltac:(vm_compute;repeat constructor) (tap_bit _ _ H 56657 309 9 ltac:(vm_compute;auto)) D) as P. cbn [id] in P. unfold rd in P.
  assert (S0:ev d st (gate 56665 0) = value 1 (Z.b2z false)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. destruct (flag st 56657);reflexivity. }
  pose proof (masked _ _ H 79 _ _ _ _ _ ltac:(lia) (expand79 d st) row56667 S0) as A0.
  assert (S1:ev d st (gate 56665 1) = value 1 (Z.b2z (flag st 56657))).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. destruct (flag st 56657);reflexivity. }
  pose proof (masked _ _ H 79 _ _ _ _ _ ltac:(lia) (expand79 d st) row56668 S1) as A1.
  pose proof (combine _ _ H 79 (L 56669 333 390) (L 56667 329 380) (L 56668 329 381) _ ltac:(lia)
    ltac:(vm_compute;reflexivity) A0 A1) as F.
  exact (read_word _ _ H (L 56669 333 390) 79 _ ltac:(vm_compute;auto) F).
Qed.
Lemma alternate2 d st (H:observed d st) : flag st 56729=false ->
 word st 56752 = if flag st 56741 then data st packet56751 else 0.
Proof.
 intro M. pose proof (tap_bit _ _ H 56729 309 10 ltac:(vm_compute;auto)) as D.
  rewrite M in D.
  pose proof (second _ _ H 56741 56729 (L 56746 315 298) (L 56747 322 695) (L 56748 325 114) _
    ltac:(vm_compute;repeat constructor) (tap_bit _ _ H 56741 309 11 ltac:(vm_compute;auto)) D) as P. cbn [id] in P. unfold rd in P.
  assert (S0:ev d st (gate 56748 0) = value 1 (Z.b2z false)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. destruct (flag st 56741);reflexivity. }
  pose proof (masked _ _ H 79 _ _ _ _ _ ltac:(lia) (expand79 d st) row56750 S0) as A0.
  assert (S1:ev d st (gate 56748 1) = value 1 (Z.b2z (flag st 56741))).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. destruct (flag st 56741);reflexivity. }
  pose proof (masked _ _ H 79 _ _ _ _ _ ltac:(lia) (expand79 d st) row56751 S1) as A1.
  pose proof (combine _ _ H 79 (L 56752 333 392) (L 56750 329 383) (L 56751 329 384) _ ltac:(lia)
    ltac:(vm_compute;reflexivity) A0 A1) as F.
  exact (read_word _ _ H (L 56752 333 392) 79 _ ltac:(vm_compute;auto) F).
Qed.
End StqFastTypeQBFwdNext.
