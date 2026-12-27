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
From Huma Require Import HumaDutUData HumaDutSeqDecode HumaDutStatusBits.
Module NpcNextField.
Definition br x :=
  let k := LoadHistory.key x in
  (28771 =? k) || ((24675 =? k) || ((20579 =? k) || ((16483 =? k) || ((4195 =? k) || (99 =? k))))).
Definition jal x := 111 =? LoadHistory.opcode x.
Definition jalr x := 103 =? LoadHistory.key x.
Definition field := StatusBits.field.
Definition part off w := tap_expr w (Tap 209152 32 (Some off) 197 62).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Let x := word st 209152.
Lemma slice off w : 0 <= off -> 0<w -> off+w<=32 ->
 G w (part off w) (field x off w).
Proof.
  intros O W N. apply (good_tap _ _ H w (Tap 209152 32 (Some off) 197 62) W).
  unfold proper. split; [vm_compute;auto|]. cbn [offset size]. lia.
Qed.
Lemma one k p n a x0 y e :
  row_at cells p n = Some (eqn k (VExprBinOp VBinBAnd (node a) e)) ->
  B a x0 -> G 1 e y -> G 1 (node k) (if x0 then y else 0).
Proof.
  intros T X [Y E]. change (0 <= y < 2) in Y.
  split; [destruct x0;cbn;lia|]. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast,node. cbn [evalExpr sfbits]. unfold ev in E. unfold PhysicalGuard.read in X.
  rewrite X,E. assert (y=0 \/ y=1) as [->| ->] by lia;destruct x0;reflexivity.
Qed.
Lemma bit_pair a b c p n q m r l t y :
  row_at cells p n = Some (eqn a (VExprBinOp VBinBAnd (node 209125) (node t))) ->
  row_at cells q m = Some (eqn b (VExprBinOp VBinBAnd (node 104581) (node a))) ->
  row_at cells r l = Some (assignment c 1 (VExprCond (node 208728) (RV.lit 1 0) (node b))) ->
  PhysicalGuard.active st -> LoadDecode.accepted st = true ->
  G 1 (node t) y -> G 1 (node c) y.
Proof.
  intros L M N [A _] E T. apply andb_true_iff in E as [I F]. apply negb_true_iff in I.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as R.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as V. rewrite I in R. rewrite F in V.
  assert (D:B 104581 true) by exact (read_at _ _ H 104581 1 105 113 _ ltac:(vm_compute;auto) A).
  pose proof (one _ _ _ _ _ _ _ L V T) as U.
  pose proof (one _ _ _ _ _ _ _ M D U) as J.
  exact (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ N ltac:(lia) R (UData.zero d st 1 ltac:(lia)) J).
Qed.
Lemma check k n v : row_at cells 198 n = Some (eqn k (test (RV.lit 32 v) code_expr)) ->
  0<=v<2^32 -> B k (v =? LoadHistory.key x).
Proof. intros T D. unfold x. rewrite <- LoadHistory.canonical. exact (decode_eq d st H _ _ _ _ T D). Qed.
Lemma extend w k p n a e f (v:bool) y z :
  row_at cells p n = Some (assignment k w (VExprCond (node a) e f)) ->
  0<w -> forall b, B a b -> G w e y -> G w f (if v then y else z) ->
  G w (node k) (if b || v then y else z).
Proof.
  intros T W b A E F. pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ T W A E F) as U.
  destruct b;exact U.
Qed.
Lemma join_ok w n a b u v : 0<w -> 0<n<2^32 -> G w a u -> G n b v ->
  G (w+n) (join (w+n) n a b) (parts u v w n).
Proof.
  intros W N [_ A] [_ B0]. split;[apply StatusBits.bound;lia|exact (join_value _ _ _ _ _ _ _ _ W N A B0)].
Qed.
End Run.
End NpcNextField.
