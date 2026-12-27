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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
From Huma Require Import HumaDutRdDecode HumaDutRdPlan HumaDutRdLookup HumaDutRdStep.
From Huma Require Import HumaDutUpper HumaDutUChain.
Import Upper.
Module UData.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma zero w : 0<w -> G w (RV.lit w 0) 0.
Proof. intro W. split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity]. Qed.
Lemma pair a b c w p n q m r l t x :
  row_at cells p n = Some (assignment a w (VExprCond (node 209125) (node t) (RV.lit w 0))) ->
  row_at cells q m = Some (assignment b w (VExprCond (node 104581) (node a) (RV.lit w 0))) ->
  row_at cells r l = Some (assignment c w (VExprCond (node 208728) (RV.lit w 0) (node b))) ->
  0<w -> PhysicalGuard.active st -> LoadDecode.accepted st = true ->
  G w (node t) x -> G w (node c) x.
Proof.
  intros L M N W [A _] E T. apply andb_true_iff in E as [I F]. apply negb_true_iff in I.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as R.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as V. rewrite I in R. rewrite F in V.
  assert (D:B 104581 true) by exact (read_at _ _ H 104581 1 105 113 _ ltac:(vm_compute;auto) A).
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ L W V T (zero w W)) as U.
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ M W D U (zero w W)) as Y.
  exact (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ N W R (zero w W) Y).
Qed.
Definition hi := tap_expr 20 (Tap 209152 32 (Some 12) 197 62).
Let x := word st 209152.
Lemma decoder :
  B 211821 (23 =? x mod 128) /\ B 211834 (55 =? x mod 128).
Proof.
  assert (A : forall t, valid t -> kind t = Short -> B (pin t) (lit t =? x mod 128)).
  { intros t V K. pose proof (RdDecode.compare d st H t V) as E.
    unfold RdDecode.matches_word in E. rewrite K,short in E. unfold x. rewrite <- E.
    apply (tap_bit _ _ H _ 198 (ix t)). unfold located. rewrite (proj1 V). split;reflexivity. }
  exact (conj (A (Entry 211821 160 23 Short) ltac:(vm_compute;repeat split;discriminate) eq_refl)
    (A (Entry 211834 161 55 Short) ltac:(vm_compute;repeat split;discriminate) eq_refl)).
Qed.
Lemma choose w a b y g k t f :
  row_at cells a b = Some (assignment k w (VExprCond (node 211834) t (RV.lit w 0))) ->
  row_at cells f g = Some (assignment y w (VExprCond (node 211821) t (node k))) ->
  0 < w -> upper x -> forall v, G w t v -> G w (node y) v.
Proof.
  intros L M W U v T. destruct decoder as [D E].
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ L W E T (zero w W)) as R.
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ M W D T R) as P.
  destruct U as [U|U];rewrite U in P;exact P.
Qed.
Lemma immediate : PhysicalGuard.active st -> LoadDecode.accepted st = true -> upper x ->
  G 32 (node 21386) (uimm x).
Proof.
  intros A E U.
  pose proof (good_tap d st H 20 (Tap 209152 32 (Some 12) 197 62) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as T.
  change (G 20 hi (bitSlice x 12 32)) in T.
  pose proof (choose 20 217 163 211859 683 211849 hi 221 ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(lia) U _ T) as R.
  pose proof (pair 211872 211887 211898 20 246 117 247 382 250 408 211859 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(lia) A E R) as [B0 D].
  assert (J:G 32 (join 32 12 (node 211898) (RV.lit 12 0)) (uimm x)).
  { split.
    - unfold uimm. change (0<=bitSlice x 12 32<1048576) in B0. change (0<=bitSlice x 12 32*4096<4294967296). lia.
    - pose proof (join_value d st 20 12 _ (RV.lit 12 0) _ 0 ltac:(lia) ltac:(lia) D eq_refl) as Z0.
      unfold parts in Z0. rewrite (Z.mod_small _ _ B0),Z.shiftl_mul_pow2,Z.mod_0_l,Z.lor_0_r in Z0 by lia. exact Z0. }
  pose proof (choose 32 251 354 211931 189 211915 _ 266 ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(lia) U _ J) as Y.
  exact (pair 212440 212451 21386 32 458 369 463 221 465 217 212425 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(lia) A E (UChain.chain _ _ H _ U Y)).
Qed.
End Circuit.
End UData.
