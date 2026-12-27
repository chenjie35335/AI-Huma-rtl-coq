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
From Huma Require Import HumaDutStatusData.
Import StatusData.
Module StatusGate.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st 32).
Local Notation B := (PhysicalGuard.read d st).
Lemma gated k p n g e b x :
  row_at cells p n = Some (assignment k 32 (VExprBinOp VBinBAnd (mask32 g) e)) ->
  B g b -> G e x -> G (node k) (if b then x else 0).
Proof.
  intros T A [R E]. destruct b.
  - apply (CsrWrite.drive _ _ H _ _ _ _ _ T R).
    pose proof (CsrWrite.all_bits _ _ _ A) as M.
    unfold ev in *. cbn [evalExpr]. rewrite M,E.
    change (value 32 (Z.land 4294967295 ((x mod 2^32) mod 2^32)) = value 32 x).
    rewrite Z.land_comm,Z.mod_mod,(Z.mod_small _ _ R) by lia. f_equal.
    change (Z.land x (Z.ones 32) = x). rewrite Z.land_ones by lia. apply Z.mod_small;exact R.
  - apply (CsrWrite.drive _ _ H _ _ _ _ 0 T ltac:(lia)).
    assert (M : ev d st (mask32 g) = value 32 0).
    { unfold ev,mask32,EdgeRetire.twice,join,RV.cast,node. cbn [evalExpr].
      unfold PhysicalGuard.read in A. rewrite A. reflexivity. }
    unfold ev in *. cbn [evalExpr]. rewrite M,E. reflexivity.
Qed.
Lemma union k p n a b x y z :
  row_at cells p n = Some (assignment k 32 (VExprBinOp VBinBOr (node a) (node b))) ->
  G (node a) x -> G (node b) y -> (x=z /\ y=0) \/ (x=0 /\ y=z) -> G (node k) z.
Proof.
  intros T [X A] [Y B0] C.
  assert (R:0<=z<2^32) by (destruct C as [[A1 _]|[_ A1]];subst z;assumption).
  apply (CsrWrite.drive _ _ H _ _ _ _ z T R).
  unfold ev in *. cbn [evalExpr]. rewrite A,B0.
  change (value 32 (Z.lor ((x mod 2^32) mod 2^32) ((y mod 2^32) mod 2^32)) = value 32 z).
  rewrite !Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia.
  destruct C as [[-> ->]|[-> ->]];rewrite ?Z.lor_0_r,?Z.lor_0_l;reflexivity.
Qed.
End Circuit.
End StatusGate.
