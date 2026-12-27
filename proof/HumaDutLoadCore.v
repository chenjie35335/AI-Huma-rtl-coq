From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
Module LoadLogic.
Definition flag st k := word st k =? 1.
Definition parts upper lower w n :=
  Z.lor (Z.shiftl (upper mod 2^w) n) (lower mod 2^n).
Definition pieces a b :=
  join 32 12 (join 20 3 (RV.lit 17 0) a) (join 12 7 (RV.lit 5 0) b).
Definition code_expr := pieces
  (tap_expr 3 (Tap 209152 32 (Some 12) 197%nat 62%nat))
  (tap_expr 7 (Tap 209152 32 (Some 0) 197%nat 62%nat)).
Definition decode st := parts (parts 0 (bitSlice (word st 209152) 12 15) 17 3)
  (parts 0 (bitSlice (word st 209152) 0 7) 5 7) 20 12.
Section Gates.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation E := (ev d st).
Local Notation R := (rd d st).
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma join_value w n a b x y :
  0 < w -> 0 < n < 2^32 -> E a = value w x -> E b = value n y ->
  E (join (w+n) n a b) = value (w+n) (parts x y w n).
Proof.
  intros W N A Y. unfold ev,join,RV.cast in *. cbn [evalExpr sfbits]. rewrite A,Y.
  change (Sret (HMapBits (szBOr (szBShl (szCastV (Build_SZ (w+n) 32 false)
    (Build_SZ x w false)) (Build_SZ n 32 false)) (Build_SZ y n false))) =
    value (w+n) (parts x y w n)).
  assert (K : szCastV (Build_SZ (w+n) 32 false) (Build_SZ x w false) =
              Build_SZ (x mod 2^w) (w+n) false).
  { unfold szCastV,szCast'. cbn [szof snof zof].
    rewrite (proj2 (Z.eqb_neq (w+n) w) ltac:(lia)), (proj2 (Z.leb_le w (w+n)) ltac:(lia)).
    reflexivity. }
  rewrite K. unfold szBOr,szBShl,szNorm,szNormZ. cbn [szof snof zof]. rewrite Z.max_l by lia.
  rewrite (Z.mod_small n (2^32) ltac:(lia)).
  assert (P : 0 < 2^w) by (apply Z.pow_pos_nonneg;lia).
  assert (Bnd : 0 <= x mod 2^w < 2^(w+n)).
  { destruct (Z.mod_pos_bound x _ P). split; [lia|].
    eapply Z.lt_le_trans; [eassumption|apply Z.pow_le_mono_r;lia]. }
  rewrite !Z.mod_mod by (apply Z.pow_nonzero;lia).
  rewrite (Z.mod_small _ _ Bnd).
  assert (T : 0 <= Z.shiftl (x mod 2^w) n < 2^(w+n)).
  { rewrite Z.shiftl_mul_pow2,Z.pow_add_r by lia.
    pose proof (Z.mod_pos_bound x _ P). pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) ltac:(lia)). nia. }
  rewrite (Z.mod_small _ _ T).
  rewrite (Z.mod_small (y mod 2^n)); [reflexivity|].
  destruct (Z.mod_pos_bound y (2^n) (Z.pow_pos_nonneg 2 n ltac:(lia) ltac:(lia))).
  split; [lia|]. eapply Z.lt_le_trans; [eassumption|apply Z.pow_le_mono_r;lia].
Qed.
Lemma decoded : E code_expr = value 32 (decode st).
Proof.
  unfold code_expr,pieces,decode.
  apply (join_value 20 12); try lia.
  - apply (join_value 17 3); [lia|lia|reflexivity|].
    exact (proj2 (good_tap _ _ H 3 (Tap 209152 32 (Some 12) 197%nat 62%nat)
      ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))).
  - apply (join_value 5 7); [lia|lia|reflexivity|].
    exact (proj2 (good_tap _ _ H 7 (Tap 209152 32 (Some 0) 197%nat 62%nat)
      ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))).
Qed.
Definition hit c := c =? (decode st mod 2^32).
Lemma decode_eq k p n c :
  row_at cells p n = Some (eqn k (test (RV.lit 32 c) code_expr)) ->
  0 <= c < 2^32 -> B k (hit c).
Proof.
  intros T W. apply (compute _ _ H _ _ _ _ _ _ T). unfold test,ev,RV.resize,RV.cast.
  cbn [evalExpr sfbits]. fold (ev d st). rewrite decoded.
  change (E (RV.resize 1 (RV.lit 1 (Z.b2z ((c mod 2^32) =? (decode st mod 2^32))))) =
          value 1 (Z.b2z (hit c))).
  rewrite (Z.mod_small c _ W). unfold hit. destruct (c =? _);reflexivity.
Qed.
Lemma tap_bit k p n :
  located p n k 1 -> B k (flag st k).
Proof.
  intros T. destruct (typed _ _ H _ _ _ _ T) as [D [x [W X]]].
  unfold flag,word. rewrite X. change (0 <= x < 2) in W.
  unfold PhysicalGuard.read. unfold rd in D. rewrite D,X.
  assert (x=0 \/ x=1) as [-> | ->] by lia;reflexivity.
Qed.
Lemma gate_or k p n a b x y :
  row_at cells p n = Some (eqn k (VExprBinOp VBinBOr (node a) (node b))) ->
  B a x -> B b y -> B k (x || y).
Proof.
  intros T X Y. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
  unfold PhysicalGuard.read in X,Y. rewrite X,Y. destruct x,y;reflexivity.
Qed.
Lemma gate_and k p n a b x y :
  row_at cells p n = Some (eqn k (VExprBinOp VBinBAnd (node a) (node b))) ->
  B a x -> B b y -> B k (x && y).
Proof. apply (PhysicalGuard.and_pin d st (drive _ _ H) (lookup _ _ H)). Qed.
Lemma gate_drop k p n a b x y :
  row_at cells p n = Some (eqn k (VExprCond (node a) (RV.lit 1 0) (node b))) ->
  B a x -> B b y -> B k (negb x && y).
Proof.
  intros T X Y. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
  unfold PhysicalGuard.read in X,Y. rewrite X,Y. destruct x,y;reflexivity.
Qed.
Lemma gate_neg k p n a x :
  row_at cells p n = Some (eqn k (VExprUniOp VUniNeg (RV.resize 1 (node a)))) ->
  B a x -> B k (negb x).
Proof.
  intros T X. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
  unfold PhysicalGuard.read in X. rewrite X. destruct x;reflexivity.
Qed.
Lemma mux k p n w a b c (x:bool) y z :
  row_at cells p n = Some (assignment k w (VExprCond (node a) b c)) ->
  0 < w -> B a x -> G w b y -> G w c z -> G w (node k) (if x then y else z).
Proof.
  intros T W X [Y U] [Z0 V].
  assert (M : 0 <= (if x then y else z) < 2^w) by (destruct x;assumption).
  split; [exact M|]. apply (compute _ _ H _ _ _ _ _ _ T).
  apply resize_same; [exact W|exact M|].
  unfold ev. cbn [evalExpr]. fold (ev d st). rewrite U,V.
  unfold ev,node. cbn [evalExpr]. unfold PhysicalGuard.read in X. rewrite X.
  destruct x;reflexivity.
Qed.
End Gates.
End LoadLogic.
