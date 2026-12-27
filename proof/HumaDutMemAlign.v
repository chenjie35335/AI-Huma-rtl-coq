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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutLdRefine HumaDutLdClass HumaDutLdFault HumaDutReadTree.
Module MemAlign.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma gates : PhysicalGuard.active st -> LoadDecode.accepted st = true ->
  let w := LoadDecode.raw_size st in
  B 212713 (64 =? w) /\ B 212692 (32 =? w) /\ B 212664 (16 =? w).
Proof.
  intros A E w. destruct (LoadDecode.decode_paths _ _ H A) as (_ & _ & _ & _ & _ & [Z0 V]).
  rewrite E in Z0,V. fold w in Z0,V.
  assert (Test:forall k n c,
    row_at cells 270 n = Some (eqn k (test (RV.lit 7 c) (node 209380))) ->
    0 <= c < 2^7 -> B k (c =? w)).
  { intros k n c T C. apply (compute _ _ H _ _ _ _ _ _ T).
    unfold test,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in V. rewrite V.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((c mod 2^7) =? (w mod 2^7))))) =
       value 1 (Z.b2z (c =? w))).
    rewrite (Z.mod_small _ _ C),(Z.mod_small _ _ Z0). destruct (_ =? _);reflexivity. }
  repeat split;[exact (Test 212713 472%nat 64 ltac:(vm_compute;reflexivity) ltac:(lia))|
    exact (Test 212692 471%nat 32 ltac:(vm_compute;reflexivity) ltac:(lia))|
    exact (Test 212664 469%nat 16 ltac:(vm_compute;reflexivity) ltac:(lia))].
Qed.
Definition low := Tap 212615 32 (Some 0) 827 875.
Lemma slices : B 212640 (LoadAddress.va st mod 4 =? 0) /\ B 212654 (LoadAddress.va st mod 2 =? 0).
Proof.
  destruct (good_tap _ _ H 2 low ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [X P].
  destruct (good_tap _ _ H 1 low ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [Y Q].
  change (ev d st (tap_expr 2 low) = value 2 (bitSlice (LoadAddress.va st) 0 2)) in P.
  change (ev d st (tap_expr 1 low) = value 1 (bitSlice (LoadAddress.va st) 0 1)) in Q.
  rewrite bitSlice_alt in P,Q by lia. unfold bitSlice' in P,Q. rewrite Z.pow_0_r,Z.div_1_r in P,Q.
  split.
  - apply (compute _ _ H 212640 1 827 981 (VExprUniOp VUniNot (tap_expr 2 low)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite P.
    set (a:=LoadAddress.va st). change (ev d st (RV.resize 1 (VExprUniOp VUniNot (RV.lit 2 (a mod 4)))) =
      value 1 (Z.b2z (a mod 4 =? 0))).
    pose proof (Z.mod_pos_bound a 4 ltac:(lia)). assert (a mod 4=0 \/ a mod 4=1 \/ a mod 4=2 \/ a mod 4=3)
      as [->|[->|[->| ->]]] by lia;reflexivity.
  - apply (compute _ _ H 212654 1 827 982 (VExprUniOp VUniNeg (RV.resize 1 (tap_expr 1 low))) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite Q.
    set (a:=LoadAddress.va st). change (ev d st (RV.resize 1 (VExprUniOp VUniNeg (RV.resize 1 (RV.lit 1 (a mod 2))))) =
      value 1 (Z.b2z (a mod 2 =? 0))).
    pose proof (Z.mod_pos_bound a 2 ltac:(lia)). assert (a mod 2=0 \/ a mod 2=1) as [->| ->] by lia;reflexivity.
Qed.
Lemma aligned_va :
  PhysicalGuard.active st -> LoadDecode.accepted st = true ->
  LdClass.memory st -> flag st 99521 = false ->
  let w := LoadDecode.raw_size st in let a := LoadAddress.va st in
  (w = 32 -> a mod 4 = 0) /\ (w = 16 -> a mod 2 = 0).
Proof.
  intros A E M N w a.
  destruct (gates A E) as [G [J K]]. destruct slices as [W T].
  pose proof (ReadRoute.logic_mux _ _ H 212680 828 42 212664 212654 212674 _ _ _
    ltac:(vm_compute;reflexivity) K T (tap_bit _ _ H 212674 270 470 ltac:(vm_compute;auto))) as X.
  pose proof (ReadRoute.logic_mux _ _ H 212700 828 146 212692 212640 212680 _ _ _
    ltac:(vm_compute;reflexivity) J W X) as Y.
  pose proof (ReadRoute.bit_value _ _ _ _ (ReadRoute.logic_mux _ _ H 212721 828 249 212713 212625 212700 _ _ _
    ltac:(vm_compute;reflexivity) G (tap_bit _ _ H 212625 827 980 ltac:(vm_compute;auto)) Y)) as V.
  destruct (LdFault.data d st H M A E) as (_ & _ & _ & _ & D).
  rewrite (LdRefine.vector _ _ H A E M) in N. apply orb_false_iff in N as [F _].
  rewrite D,V in F. apply negb_false_iff in F. fold w a in F.
  split;intro P;rewrite P in F;apply Z.eqb_eq;exact F.
Qed.
Lemma lower a b w n k : 0 <= k -> k <= n -> parts a b w n mod 2^k = b mod 2^k.
Proof.
  intros K N. unfold parts.
  change (Z.lor (Z.shiftl (a mod 2^w) n) (b mod 2^n) mod 2^k = b mod 2^k).
  rewrite <- Z.land_ones, Z.land_lor_distr_l, !Z.land_ones, Z.shiftl_mul_pow2 by lia.
  assert (D : (2^k | 2^n)).
  { exists (2^(n-k)). rewrite <- Z.pow_add_r by lia. f_equal;lia. }
  rewrite Z.mod_mod_divide by exact D.
  rewrite (proj2 (Z.mod_divide ((a mod 2^w) * 2^n) (2^k) ltac:(apply Z.pow_nonzero;lia))) by (apply Z.divide_mul_r; exact D).
  rewrite Z.lor_0_l.
  reflexivity.
Qed.
Lemma lower_slice x n k : 0 <= k -> k <= n -> bitSlice x 0 n mod 2^k = x mod 2^k.
Proof.
  intros K N. rewrite bitSlice_alt by lia. unfold bitSlice'.
  rewrite Z.sub_0_r, Z.pow_0_r, Z.div_1_r.
  apply Z.mod_mod_divide. exists (2^(n-k)). change (2^n = 2^(n-k)*2^k).
  rewrite <- Z.pow_add_r by lia. f_equal;lia.
Qed.
Lemma translated_low : flag st 213711 = false ->
  LoadAddress.address st mod 2^12 = LoadAddress.va st mod 2^12.
Proof.
  intro F.
  pose proof (ReadRoute.bit_value _ _ _ _ (gate_neg _ _ H 213711 828 675 213597 _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 213597 828 566 ltac:(vm_compute;auto)))) as Q.
  rewrite Q in F. apply negb_false_iff in F.
  assert (O:good d st 1 (RV.lit 1 1) (Z.b2z true)) by (split;[cbn;lia|reflexivity]).
  pose proof (ReadRoute.bit_value _ _ _ _ (ReadTree.select_bit d st H 213597 828 566 99402
    (node 213569) (RV.lit 1 1) _ _ true ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 99402 828 456 ltac:(vm_compute;auto))
    (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 213569 277 135 ltac:(vm_compute;auto))) O)) as R.
  pose proof (ReadRoute.bit_value _ _ _ _ (ReadRoute.logic_mux _ _ H 213569 277 135 212934 213559 83546 _ _ _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 212934 131 54 ltac:(vm_compute;auto))
    (tap_bit _ _ H 213559 270 466 ltac:(vm_compute;auto))
    (tap_bit _ _ H 83546 269 637 ltac:(vm_compute;auto)))) as S.
  pose proof (ReadRoute.bit_value _ _ _ _ (gate_or _ _ H 213559 270 466 83578 83546 _ _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 83578 269 636 ltac:(vm_compute;auto))
    (tap_bit _ _ H 83546 269 637 ltac:(vm_compute;auto)))) as T.
  rewrite R,S,T in F.
  unfold LoadAddress.address,LoadAddress.translated,LoadAddress.upper_leaf,LoadAddress.mega,LoadAddress.page4k.
  destruct (flag st 99402);[|reflexivity].
  destruct (flag st 212934),(flag st 83578),(flag st 83546);try discriminate F;
    rewrite lower,lower_slice by lia;reflexivity.
Qed.
End Circuit.
End MemAlign.
