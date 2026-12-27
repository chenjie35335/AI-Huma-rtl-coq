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
From Huma Require Import HumaDutExLoadMux HumaDutExLoadMaskCore HumaDutExLoadRob.
Module ExLoadBits.
Definition bitfun := Z -> bool.
Definition test x : bitfun := Z.testbit x.
Definition covers a j := (ExLoadRob.start a <=? j) && (j <? ExLoadRob.start a + 104).
Definition both (a b:RV.expr) := VExprBinOp VBinBAnd a b.
Definition either (a b:RV.expr) := VExprBinOp VBinBOr a b.
Definition invert (a:RV.expr) := VExprUniOp VUniNeg a.
Section Gate.
Variables d st : State.
Hypothesis H : observed d st.
Definition models w e (f:bitfun) := exists x, ev d st e = value w x /\
  forall i, 0 <= i < w -> Z.testbit x i = f i.
Lemma from_good w e x : Select.good d st w e x -> models w e (test x).
Proof. intros [_ E]. exists x. split;[exact E|reflexivity]. Qed.
Lemma conjunction w a b x y : models w a x -> models w b y ->
  models w (both a b) (fun i => x i && y i).
Proof.
  intros [u [P X]] [v [Q Y]].
  exists (Z.land ((u mod 2^w) mod 2^w) ((v mod 2^w) mod 2^w)). split.
  - unfold ev,both. cbn [evalExpr sfbits]. unfold ev in P,Q. rewrite P,Q.
    change ((Sret (HMapBits (szBAnd (Build_SZ u w false) (Build_SZ v w false))) : trsOk State) = value w (Z.land ((u mod 2^w) mod 2^w) ((v mod 2^w) mod 2^w))).
    unfold szBAnd. cbn [szof]. rewrite Z.max_id. reflexivity.
  - intros i I. rewrite Z.land_spec,!Z.mod_pow2_bits_low,X,Y by lia. reflexivity.
Qed.
Lemma disjunction w a b x y : models w a x -> models w b y ->
  models w (either a b) (fun i => x i || y i).
Proof.
  intros [u [P X]] [v [Q Y]].
  exists (Z.lor ((u mod 2^w) mod 2^w) ((v mod 2^w) mod 2^w)). split.
  - unfold ev,either. cbn [evalExpr sfbits]. unfold ev in P,Q. rewrite P,Q.
    change ((Sret (HMapBits (szBOr (Build_SZ u w false) (Build_SZ v w false))) : trsOk State) = value w (Z.lor ((u mod 2^w) mod 2^w) ((v mod 2^w) mod 2^w))).
    unfold szBOr. cbn [szof]. rewrite Z.max_id. reflexivity.
  - intros i I. rewrite Z.lor_spec,!Z.mod_pow2_bits_low,X,Y by lia. reflexivity.
Qed.
Lemma inverted w e x : models w e x -> models w (invert e) (fun i => negb (x i)).
Proof.
  intros [u [P X]]. exists (2^w-1-u). split.
  - unfold ev,invert. cbn [evalExpr sfbits]. unfold ev in P. now rewrite P.
  - intros i I. replace (2^w-1-u) with (Z.lnot u + 1*2^w) by (unfold Z.lnot;lia).
    rewrite <- Z.mod_pow2_bits_low with (n:=w) by lia.
    rewrite Z.mod_add by (apply Z.pow_nonzero;lia).
    rewrite Z.mod_pow2_bits_low,Z.lnot_spec,X by lia. reflexivity.
Qed.
Lemma sized w e x : 0<w -> models w e x -> models w (RV.resize w e) x.
Proof.
  intros W [z [E V]]. exists (z mod 2^w). split.
  - exact (ExLoadMask.truncate d st _ _ _ W E).
  - intros i I. now rewrite Z.mod_pow2_bits_low,V by lia.
Qed.
Lemma drive l w e x : 0<w -> drives l w e -> models w e x ->
  forall i, 0 <= i < w -> test (word st (id l)) i = x i.
Proof.
  intros W D G. destruct (sized _ _ _ W G) as [z [E V]].
  rewrite (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ D)
    (compute _ _ H _ _ _ _ _ _ D E)). exact V.
Qed.
Lemma referenced l w x : atwidth l w ->
  (forall i, 0 <= i < w -> test (word st (id l)) i = x i) -> models w (op l) x.
Proof. intros T B. exists (word st (id l)). exact (conj (proj2 (PhysicalPc.get _ _ H _ _ _ _ T)) B). Qed.
Lemma mask m : ExLoadMask.wired m -> models 13312 (op (ExLoadMask.wide m))
  (covers (ExLoadMask.target st m)).
Proof.
  intro W. destruct (ExLoadMask.ready _ _ H _ W) as [A [_ E]].
  exists (ExLoadMask.mask (ExLoadMask.target st m)). split;[exact E|].
  intros i I. unfold ExLoadMask.mask,covers. rewrite Z.mod_pow2_bits_low by lia.
  destruct (_ <=? i) eqn:G.
  - apply Z.leb_le in G. rewrite Z.shiftl_spec by lia. cbn [andb].
    destruct (i <? _) eqn:L.
    + apply Z.ltb_lt in L. apply Z.ones_spec_low;lia.
    + apply Z.ltb_ge in L. apply Z.ones_spec_high;lia.
  - apply Z.leb_gt in G. rewrite Z.shiftl_spec_low by lia. reflexivity.
Qed.
End Gate.
End ExLoadBits.
