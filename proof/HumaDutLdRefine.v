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
From Huma Require Import HumaDutLdStep HumaDutLdOther HumaDutLdFault HumaDutNpcFault.
From Huma Require Import HumaDutLdClass.
Module LdRefine.
(* The reference exception vector can only report a data fault once
   the frontend has accepted a valid load or store instruction. *)
Lemma vector d st (H : observed d st) (Act : PhysicalGuard.active st)
  (A : LoadDecode.accepted st = true) (L : LdClass.memory st) :
  flag st 99521 = LoadDecode.fault st.
Proof.
  destruct (LdOther.excluded d st H L) as [I [J [U [S [M D]]]]].
  destruct (LdFault.fetch d st H A) as [P F].
  destruct (LdFault.data d st H L Act A) as [X [Y [W [Z0 E]]]].
  unfold LoadDecode.fault. rewrite E. apply (ReadRoute.bit_value d st).
  apply (compute _ _ H 99521 1 831 429
    (VExprUniOp VUniOr (join 16 8 NpcFault.hi NpcFault.lo)) _ ltac:(vm_compute;reflexivity)).
  unfold ev,NpcFault.hi,NpcFault.lo,Select.tree,join,node,RV.resize,RV.cast.
  cbn [evalExpr]. unfold PhysicalGuard.read in I,J,U,S,M,D,P,F,X,Y,W,Z0.
  rewrite I,J,U,S,M,D,P,F,X,Y,W,Z0.
  destruct (flag st 212721),(flag st 213711),(LoadDecode.store st);reflexivity.
Qed.
Lemma reference start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in let i := Slots.slot (env k) in
  PhysicalGuard.active st -> LdStep.reference st i.
Proof.
  intros L st i Act A K. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  apply (vector d st H Act A). left. pose proof (LoadFetch.fetch _ _ _ _ L Act) as F.
  fold st i in F. rewrite A in F.
  unfold LoadDecode.load, hit. rewrite LoadHistory.canonical, F. exact K.
Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i ->
  CsrIrq.arbitration prev st ->
  (trap prev = false -> LdStep.normal prev st i) ->
  Commit.loads prev st i.
Proof.
  intros L st prev i E Arb N. apply (LdStep.on_trace _ _ _ _ L E Arb).
  split; [exact (reference _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E))|exact N].
Qed.
End LdRefine.
Print Assumptions LdRefine.on_trace.
