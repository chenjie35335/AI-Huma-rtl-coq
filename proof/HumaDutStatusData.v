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
Module StatusData.
Definition s := slice 235490.
Definition mexpr pp pie ie :=
  join 32 8 (join 24 5 (s 13 19) (join 5 3 pp (s 8 3)))
    (join 8 4 (join 4 3 pie (s 4 3)) (join 4 3 ie (s 0 3))).
Definition sexpr sp pie ie :=
  join 32 6 (join 26 3 (s 9 23) (join 3 2 sp (s 6 2)))
    (join 6 2 (join 4 3 pie (s 2 3)) (join 2 1 ie (s 0 1))).
Definition msave := mexpr (node 235493) (s 3 1) (RV.lit 1 0).
Definition ssave := sexpr (node 57120) (s 1 1) (RV.lit 1 0).
Definition mrestore := mexpr (RV.lit 2 0) (RV.lit 1 1) (s 7 1).
Definition srestore := sexpr (RV.lit 1 0) (RV.lit 1 1) (s 5 1).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st 32).
Let x := word st 235490.
Let m := word st 235493.
Lemma mode : PhysicalGuard.read d st 57120 (m =? 1).
Proof.
  destruct (PhysicalPc.get _ _ H 235493 2 848 852 ltac:(vm_compute;auto)) as [N X].
  apply (compute _ _ H 57120 1 8 897 (test (node 235493) (RV.lit 2 1)) _ ltac:(vm_compute;reflexivity)).
  unfold test,ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in X. rewrite X.
  unfold m. assert (R:word st 235493=0 \/ word st 235493=1 \/ word st 235493=2 \/ word st 235493=3) by lia.
  destruct R as [-> | [-> | [-> | ->]]];reflexivity.
Qed.
Ltac fill :=
  repeat match goal with
  | |- ev _ _ _ = value _ (parts _ _ ?w ?n) =>
      refine (join_value d st w n _ _ _ _ ltac:(lia) ltac:(lia) _ _)
  | |- ev _ _ _ = value _ (field _ ?i ?n) =>
      exact (proj2 (slice_good d st H 235490 i n 848 849 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(lia)))
  | |- ev _ _ _ = value _ _ => first [reflexivity|exact mode|exact (proj2 (PhysicalPc.get _ _ H 235493 2 848 852 ltac:(vm_compute;auto)))]
  end.
Lemma ms : G msave (dut false x m).
Proof.
  unfold msave,mexpr,dut,machine. cbn beta iota. split;[apply (bound _ _ 24 8);lia|]. fill.
Qed.
Lemma ss : G ssave (dut true x m).
Proof.
  unfold ssave,sexpr,dut,supervisor. cbn beta iota. split;[apply (bound _ _ 26 6);lia|]. fill.
Qed.
Lemma mr : G mrestore (machine x 0 1 (field x 7 1)).
Proof.
  unfold mrestore,mexpr,machine. split;[apply (bound _ _ 24 8);lia|]. fill.
Qed.
Lemma sr : G srestore (supervisor x 0 1 (field x 5 1)).
Proof.
  unfold srestore,sexpr,supervisor. split;[apply (bound _ _ 26 6);lia|]. fill.
Qed.
End Circuit.
End StatusData.
