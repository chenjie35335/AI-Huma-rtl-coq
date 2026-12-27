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
From Huma Require Import HumaDutExLoadRob HumaDutExLoadResponse.
Module ExLoadMask.
Import Select.
Record mark := Mark { address : tap; revtag : link; lower : link; upper : link;
  both : link; block : link; wide : link }.
Definition inv t := VExprUniOp VUniNeg (RV.resize 8 (join 8 7 (RV.lit 1 0) (tap_expr 7 t))).
Definition negative k :=
  VExprBinOp VBinLt (sign (node k)) (RV.cast 8 (sign (RV.lit 1 0))).
Definition shift k b :=
  VExprBinOp VBinShl (RV.cast 13312 (node b)) (VExprBinOp VBinMul (low k 7) (RV.num 104)).
Definition wired m :=
  proper 7 (address m) /\
  drives (revtag m) 8 (inv (address m)) /\
  drives (lower m) 1 (PrfPort.legal_index (id (revtag m))) /\
  drives (upper m) 1 (negative (id (revtag m))) /\
  drives (both m) 1 (la (op (lower m)) (op (upper m))) /\
  drives (block m) 104 (VExprCond (op (both m)) (RV.lit 104 (2^104-1)) (RV.lit 104 0)) /\
  drives (wide m) 13312 (shift (id (revtag m)) (id (block m))).
Definition target st m := pick st 7 (address m).
Definition mask a := Z.shiftl (Z.ones 104) (ExLoadRob.start a) mod 2^13312.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Lemma rev t a : 0 <= a < 128 -> ev d st (tap_expr 7 t) = value 7 a ->
  ev d st (RV.resize 8 (inv t)) = value 8 (255-a).
Proof.
  intros A D. unfold ev,inv,join,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in D. rewrite D.
  assert (K : a = Z.of_nat (Z.to_nat a)) by lia.
  assert (N : (Z.to_nat a < 128)%nat) by lia.
  rewrite K. remember (Z.to_nat a) as i. do 128 (destruct i; [reflexivity|]). lia.
Qed.
Lemma neg k a : 0 <= a < 128 -> rd d st k = value 8 (255-a) ->
  ev d st (RV.resize 1 (negative k)) = value 1 1.
Proof.
  intros A R. unfold ev,negative,sign,RV.resize,RV.cast,node.
  cbn [evalExpr]. unfold rd in R. rewrite R.
  assert (K : a = Z.of_nat (Z.to_nat a)) by lia.
  assert (N : (Z.to_nat a < 128)%nat) by lia.
  rewrite K. remember (Z.to_nat a) as i. do 128 (destruct i;[reflexivity|]). lia.
Qed.
Lemma truncate w e x : 0<w -> ev d st e = value w x ->
  ev d st (RV.resize w e) = value w (x mod 2^w).
Proof.
  intros W E. unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite E.
  change (Sret (HMapBits (szBAnd (szCastV (Build_SZ w 32 false) (Build_SZ x w false))
     (Build_SZ (2^w-1) w false))) = value w (x mod 2^w)).
  unfold szCastV. cbn [zof szof]. rewrite Z.eqb_refl.
  unfold szBAnd,szNorm,szNormZ. cbn [zof szof snof].
  rewrite Z.max_id, !Z.mod_mod by (apply Z.pow_nonzero;lia).
  assert (P:0<2^w) by (apply Z.pow_pos_nonneg;lia).
  rewrite (Z.mod_small (2^w-1) (2^w) ltac:(lia)).
  replace (2^w-1) with (Z.ones w) by (rewrite Z.ones_equiv; lia).
  rewrite Z.land_ones by lia. now rewrite Zmod_mod.
Qed.
Lemma moved k b a : 0 <= a < 128 ->
  ev d st (low k 7) = value 7 (127-a) -> rd d st b = value 104 (2^104-1) ->
  ev d st (RV.resize 13312 (shift k b)) = value 13312 (mask a).
Proof.
  intros Q X Y. apply truncate; [lia|]. unfold ev,shift,RV.cast,node. cbn [evalExpr sfbits].
  unfold ev in X. unfold rd in Y. rewrite X,Y.
  change (value 13312 (Z.shiftl ((2^104-1) mod 2^13312)
    (((127-a) mod 2^7 * 104) mod 2^32)) = value 13312 (Z.shiftl (Z.ones 104) (ExLoadRob.start a))).
  rewrite (Z.mod_small (127-a) (2^7) ltac:(lia)), (Z.mod_small ((127-a)*104) (2^32) ltac:(lia)).
  rewrite (Z.mod_small (2^104-1) (2^13312)).
  - reflexivity.
  - split;[lia|]. apply Z.lt_le_trans with (2^104);[lia|apply Z.pow_le_mono_r;lia].
Qed.
Lemma ready m : wired m -> 0 <= target st m < 128 /\
  good d st 13312 (op (wide m)) (mask (target st m)).
Proof.
  intros (P & I & L & U & B & F & W).
  destruct (good_tap _ _ H 7 _ ltac:(lia) P) as [A D].
  set (a:=target st m). change (0 <= a < 128) in A. split;[exact A|].
  pose proof (compute _ _ H _ _ _ _ _ _ I (rev _ _ A D)) as R.
  destruct (PrfPort.controls d st _ _ A R) as [X [_ G]].
  pose proof (compute _ _ H _ _ _ _ _ _ L G) as T.
  pose proof (compute _ _ H _ _ _ _ _ _ U (neg _ _ A R)) as S.
  pose proof (logical _ _ H _ _ _ true true B T S) as V.
  assert (Z0:rd d st (id (block m)) = value 104 (2^104-1)).
  { apply (compute _ _ H _ _ _ _ _ _ F). unfold ev,op,node,RV.resize,RV.cast.
    cbn [evalExpr sfbits]. unfold rd in V. now rewrite V. }
  split;[apply Z.mod_pos_bound;apply Z.pow_pos_nonneg;lia|].
  exact (compute _ _ H _ _ _ _ _ _ W (moved _ _ _ A X Z0)).
Qed.
End Circuit.
End ExLoadMask.
