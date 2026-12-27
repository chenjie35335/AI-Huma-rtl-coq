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
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutGrant HumaDutSqNormal HumaDutSeqTotal HumaDutUpstream
  HumaDutChecker HumaDutPriority HumaDutLdStep HumaDutRobWrite HumaDutWalkTrace
  HumaDutFence HumaDutSafety.
From Huma Require Import HumaDutIrqFront HumaDutFetchValid HumaDutTransactions
  HumaDutWalkBank0 HumaDutWalkBank1 HumaDutWalkBank2 HumaDutReadTrace HumaDutTrapEffects.
From Huma Require Import HumaDutRetirement HumaDutModeStep HumaDutModePolicy HumaDutNoWrite HumaDutRedirectStep HumaDutDirectTrap HumaDutIrqPolicy.
From Huma Require Import HumaDutPc HumaDutModeRef HumaDutModeEvent HumaDutModeDut
  HumaDutIrqTarget HumaDutIrqVector HumaDutIrqExact HumaDutIrqSources HumaDutWbBase.
From Huma Require Import HumaDutCsrCause.
From Huma Require Import HumaDutCauseRef.
From Huma Require Import HumaDutCauseStep HumaDutIrqTval.
From Huma Require Import HumaDutIrqHold HumaDutIrqBits HumaDutIrqPack HumaDutIrqCapture HumaDutInput.
From Huma Require Import HumaDutIrqAllow HumaDutModeTrace HumaDutIrqWinner HumaDutIrqWindow HumaDutReclaim.
From Huma Require Import HumaDutStatusBits HumaCsrChecker.
Import StatusBits.
Local Open Scope Z_scope.
Module StatusRef.
Import CauseRef.
Definition s := slice 232778.
Definition low_mode := tap_expr 1 (Tap 232776 2 (Some 0) 846 810).
Definition expr :=
  join 32 8 (join 24 3 (join 21 2 (s 13 19) (node 224454)) (join 3 1 (s 9 2) (node 224406)))
    (join 8 4 (join 4 2 (join 2 1 (node 224455) (s 6 1)) (join 2 1 (node 224418) (s 4 1)))
              (join 4 2 (join 2 1 (node 224456) (s 2 1)) (join 2 1 (node 224433) (s 0 1)))).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Let x := word st 232778.
Let m := word st 232776.
Let toS := ModeRef.delegate st.
Lemma choose w k n b c y z : 0<w ->
  row_at cells 160 n = Some (assignment k w (VExprCond delegated b c)) ->
  good d st w b y -> good d st w c z ->
  ev d st (node k) = value w (if toS then y else z).
Proof.
  intros W T [Y U] [Z0 V].
  assert (M : 0 <= (if toS then y else z) < 2^w) by (destruct toS;assumption).
  apply (compute _ _ H _ _ _ _ _ _ T).
  apply resize_same;[exact W|exact M|].
  unfold ev. cbn [evalExpr]. fold (ev d st). rewrite U,V.
  pose proof (RobFlags.bit_at d st H (Tap 224307 12 (Some 0) 156 944)
    ltac:(vm_compute;repeat constructor;discriminate)) as J.
  unfold delegated. rewrite J. unfold toS,ModeRef.delegate,TrapLogic.bit_set. destruct (_ =? _);reflexivity.
Qed.
Lemma mie : ev d st (node 224456) = value 1 (if toS then field x 3 1 else 0).
Proof.
  pose proof (RobFlags.bit_at d st H (Tap 224307 12 (Some 0) 156 944)
    ltac:(vm_compute;repeat constructor;discriminate)) as J.
  destruct (slice_good d st H 232778 3 1 846 812 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(lia)) as [R X].
  fold x in R,X. change (0<=field x 3 1<2) in R.
  apply (compute _ _ H 224456 1 160 25 (VExprBinOp VBinBAnd delegated (s 3 1)) _ ltac:(vm_compute;reflexivity)).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). unfold s,delegated. rewrite X,J.
  unfold toS,ModeRef.delegate,TrapLogic.bit_set.
  assert (K:field x 3 1=0 \/ field x 3 1=1) by lia.
  destruct K as [K|K];rewrite K;destruct (_ =? _);reflexivity.
Qed.
Lemma data : good d st 32 expr (StatusBits.reference toS x m).
Proof.
  assert (G : forall i n, 0<=i -> 0<n -> i+n<=32 -> good d st n (s i n) (field x i n)).
  { intros i n. apply (slice_good _ _ H _ _ _ 846 812 ltac:(vm_compute;auto)). }
  assert (L:good d st 1 low_mode (field m 0 1)) by
    exact (good_tap d st H 1 (Tap 232776 2 (Some 0) 846 810) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)).
  pose proof (choose 2 224454 23 (s 11 2) (node 232776) _ _ ltac:(lia) ltac:(vm_compute;reflexivity)
    (G 11 2 ltac:(lia) ltac:(lia) ltac:(lia)) (PhysicalPc.get _ _ H 232776 2 846 810 ltac:(vm_compute;auto))) as A.
  pose proof (choose 1 224406 16 low_mode (s 8 1) _ _ ltac:(lia) ltac:(vm_compute;reflexivity)
    L (G 8 1 ltac:(lia) ltac:(lia) ltac:(lia))) as B.
  pose proof (choose 1 224455 24 (s 7 1) (s 3 1) _ _ ltac:(lia) ltac:(vm_compute;reflexivity)
    (G 7 1 ltac:(lia) ltac:(lia) ltac:(lia)) (G 3 1 ltac:(lia) ltac:(lia) ltac:(lia))) as C.
  pose proof (choose 1 224418 17 (s 1 1) (s 5 1) _ _ ltac:(lia) ltac:(vm_compute;reflexivity)
    (G 1 1 ltac:(lia) ltac:(lia) ltac:(lia)) (G 5 1 ltac:(lia) ltac:(lia) ltac:(lia))) as D.
  pose proof (choose 1 224433 18 (RV.lit 1 0) (s 1 1) 0 _ ltac:(lia) ltac:(vm_compute;reflexivity)
    ltac:(split;[lia|reflexivity]) (G 1 1 ltac:(lia) ltac:(lia) ltac:(lia))) as F.
  pose proof mie as E. fold m in A.
  unfold StatusBits.reference,layout,expr. split;[apply (bound _ _ 24 8);lia|].
  repeat match goal with
  | |- ev _ _ _ = value _ (parts _ _ ?w ?n) =>
      refine (join_value d st w n _ _ _ _ ltac:(lia) ltac:(lia) _ _)
  | |- ev _ _ _ = value _ (field _ ?i ?n) =>
      exact (proj2 (G i n ltac:(lia) ltac:(lia) ltac:(lia)))
  | |- ev _ _ _ = value _ _ => assumption
  end.
Qed.
Lemma result : flag st 208728 = true ->
  DutTrace.signal st 100484 32 (StatusBits.reference toS x m).
Proof.
  intro T. pose proof (tap_bit d st H 208728 160 14 ltac:(vm_compute;auto)) as I. rewrite T in I.
  destruct (LoadLogic.mux d st H 100484 837 283 32 208728 expr (node 79893)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) I data
    (PhysicalPc.get _ _ H 79893 32 836 694 ltac:(vm_compute;auto))) as [N V].
  split;[exact N|]. rewrite <- (proj1 (typed _ _ H 837 283 100484 32 ltac:(vm_compute;auto))). exact V.
Qed.
End Circuit.
End StatusRef.
