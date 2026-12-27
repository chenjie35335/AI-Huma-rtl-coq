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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutStqPack HumaDutLoadCore HumaDutLoadAddress .
From Huma Require HumaStoreChecker.
Import StqPack MatchFtq MatchFtqView MatchFtqLatch LoadLogic.
Module MatchFtqBus.
Definition enabled st := flag st 108082.
Definition mask st := word st 177188.
Definition payload st := word st 177203.
Fixpoint width (n:nat) := match n with O=>447 | S m => width m + width m end.
Fixpoint fanout (n:nat) := match n with O=>node 177203 | S m =>
  join (width n) (width m) (fanout m) (fanout m) end.
Fixpoint copies x (n:nat) := match n with O=>x | S m =>
  parts (copies x m) (copies x m) (width m) (width m) end.
Definition write_bus := VExprBinOp VBinBOr
  (VExprBinOp VBinBAnd (node 177188) (fanout 6))
  (VExprBinOp VBinBAnd (VExprUniOp VUniNeg (node 177188)) (expr array)).
Lemma circuit : row_at cells 131 143 = Some (assignment 177189 28608 write_bus).
Proof. vm_compute. reflexivity. Qed.
Lemma latch : row_at cells 362 0 =
  Some (assignment 329271 28608 (VExprCond (node 108082) (node 177189) (expr array))).
Proof. vm_compute. reflexivity. Qed.
Local Opaque array.
Definition updated st := Z.lor (Z.land (mask st) (copies (payload st) 6))
  (Z.land (2^28608-1-mask st) (pack st array)).
Definition data st := if enabled st then updated st else pack st array.
Section Check.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Lemma same k w y : G w (node k) y -> word st k = y.
Proof.
  intros [_ X]. unfold ev,node in X. cbn [evalExpr] in X.
  unfold wfind,declfind in X. cbn [hpos] in X. destruct (haccessO d k);[|discriminate].
  change (sfind k st = value w y) in X. unfold word. now rewrite X.
Qed.
Lemma wiring k w p n e x :
  row_at cells p n = Some (assignment k w e) -> 0<w ->
  G w e x -> G w (node k) x.
Proof.
  intros R W [X A]. split; [exact X|]. apply (compute _ _ H _ _ _ _ _ _ R).
  exact (resize_same d st w e x W X A).
Qed.
Lemma contents t : ok t -> G (size t) (expr t) (pack st t).
Proof.
  induction t as [k w|a A b B];intro T;cbn [size expr pack].
  - destruct (known _ _ T) as [W [p [n P]]].
    exact (good_tap d st H w (Tap k w None p n) W (conj P eq_refl)).
  - destruct (divide _ _ T) as [X [Y L]].
    exact (LoadAddress.combine d st _ _ _ _ _ _ (positive _ X)
      (conj (positive _ Y) L) (A X) (B Y)).
Qed.
Lemma outputs n : width n < 2^32 ->
  G (width n) (fanout n) (copies (payload st) n).
Proof.
  assert (P:forall n, 0 < width n) by (intro m;induction m;cbn [width];lia).
  induction n;cbn [width fanout copies];intro W.
  - exact (good_tap _ _ H 447 (Tap 177203 447 None 129 859) ltac:(lia) ltac:(vm_compute;auto)).
  - specialize (P n). specialize (IHn ltac:(lia)).
    exact (LoadAddress.combine d st (width n) (width n) _ _ _ _ P ltac:(lia) IHn IHn).
Qed.
Section Bits.
Variable w:Z.
Hypothesis W:0<w.
Local Notation V := (good d st w).
Lemma set_bits a b x y :
  V a x -> V b y -> V (VExprBinOp VBinBOr a b) (Z.lor x y).
Proof.
  assert (P:Z.max w w = w) by apply Z.max_id.
  intros [X A] [Y B]. split.
  - exact (HumaStoreChecker.bitwise_bounded Z.lor orb x y w Z.lor_spec eq_refl ltac:(lia) X Y).
  - unfold ev in *. cbn [evalExpr]. rewrite A,B.
    change (Sret (HMapBits (szBOr (Build_SZ x w false) (Build_SZ y w false))) = value w (Z.lor x y)). unfold szBOr, szNorm, szNormZ. cbn [zof szof snof]. rewrite P.
    change (value w (Z.lor ((x mod 2^w) mod 2^w) ((y mod 2^w) mod 2^w)) = value w (Z.lor x y)).
    rewrite !Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
Lemma clear_bits a b x y :
  V a x -> V b y -> V (VExprBinOp VBinBAnd a b) (Z.land x y).
Proof.
  assert (P:Z.max w w = w) by apply Z.max_id.
  intros [X A] [Y B]. split.
  - exact (HumaStoreChecker.bitwise_bounded Z.land andb x y w Z.land_spec eq_refl ltac:(lia) X Y).
  - unfold ev in *. cbn [evalExpr]. rewrite A,B.
    change (Sret (HMapBits (szBAnd (Build_SZ x w false) (Build_SZ y w false))) = value w (Z.land x y)). unfold szBAnd, szNorm, szNormZ. cbn [zof szof snof]. rewrite P.
    change (value w (Z.land ((x mod 2^w) mod 2^w) ((y mod 2^w) mod 2^w)) = value w (Z.land x y)).
    rewrite !Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
Lemma invert a x : V a x -> V (VExprUniOp VUniNeg a) (2^w-1-x).
Proof.
  intros [X A]. split;[lia|].
  unfold ev in *. cbn [evalExpr]. rewrite A.
  change (value w (2^w-1-x) = value w (2^w-1-x)). reflexivity.
Qed.
End Bits.
Local Notation V := (good d st 28608).
Theorem bus : word st 329271 = data st.
Proof.
  pose proof (contents _ registers) as C. rewrite total in C.
  pose proof (good_tap _ _ H 28608 (Tap 177188 28608 None 109 933) ltac:(lia) ltac:(vm_compute;auto)) as M.
  change (V (node 177188) (mask st)) in M.
  pose proof (outputs 6 ltac:(vm_compute;reflexivity)) as D.
  assert (W:0<28608) by lia.
  pose proof (wiring _ _ _ _ _ _ circuit ltac:(lia)
    (set_bits 28608 W _ _ _ _ (clear_bits 28608 W _ _ _ _ M D) (clear_bits 28608 W _ _ _ _ (invert 28608 _ _ M) C))) as B.
  exact (same _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ latch ltac:(lia)
    (tap_bit d st H 108082 360 183 ltac:(vm_compute;auto)) B C)).
Qed.
End Check.
End MatchFtqBus.
