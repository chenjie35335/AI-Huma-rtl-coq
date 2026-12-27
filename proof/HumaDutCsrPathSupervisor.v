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
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut.
Import ModeDut.
From Huma Require Import HumaDutModeTrace.
From Huma Require Import HumaDutStatusBits HumaDutStatusData HumaDutStatusGate.
From Huma Require Import HumaDutArbMerge HumaDutWbBase.
From Huma Require Import HumaDutTrapNext HumaDutCsrNormalInject.
From Huma Require Import HumaCsrChecker HumaDutIrqEnabled.
From Huma Require Import HumaDutTrapNextWrite.
From Huma Require Import HumaDutIrqPack HumaDutIrqDeleg HumaDutIrqCapture HumaDutIrqCandidates.
From Huma Require Import HumaDutTrapNextReplay.
From Huma Require Import HumaDutTrapNextIrq HumaDutCsrNormalPort HumaDutSeip.
From Huma Require Import HumaDutCsrPathWrite HumaDutIrqBits HumaDutReadZero.
From Huma Require Import HumaDutCsrPathInject.
From Huma Require Import HumaDutCsrPathStep HumaDutGrant HumaDutCsrNormalBuffer HumaDutCsrNormalHistory
 HumaDutCsrNormalReadDut HumaDutCsrNormalData LatestVisibleWrite.

From Huma Require Import HumaDutCsrNormalAlias HumaDutCsrNormalMasks HumaDutCsrNormalAligned HumaDutCsrNormalBitMatch HumaDutCsrNormalTrim HumaDutCsrNormalImmediate HumaDutCsrNormalOrigin HumaDutCsrPathCommand.
Import StatusBits IrqPack CsrNormalData CsrNormalAlias.
Local Open Scope Z_scope.
Module CsrPathSupervisor.
Definition bits := join 32 2 (RV.lit 30 0) (IrqPack.pair (single 232772 32 846 806 1)).
Definition mask st := if Z.testbit (word st 232772) 1 then 2 else 0.
Definition merge x m y := Z.lor (Z.land x (inv32 m)) (Z.land y m).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st 32).
Lemma selected : G bits (mask st).
Proof.
 split;[unfold mask;destruct (Z.testbit _ _);lia|].
 pose proof (one d st H 232772 32 846 806 1 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as J.
 replace (mask st) with (parts 0 (parts (IrqBits.piece (word st 232772) 1) 0 1 1) 30 2)
  by (unfold IrqBits.piece,mask;destruct (Z.testbit _ _);reflexivity).
 unfold bits,IrqPack.pair. apply (join_value d st 30 2);[lia|lia|reflexivity|].
 apply (join_value d st 1 1);[lia|lia|exact J|reflexivity].
Qed.
Lemma retained : G (node 82280) (Z.land (word st 232774) (inv32 (mask st))).
Proof.
 pose proof (wiring32 d st H 82277 11 64 _ _ (invert d st _ _ selected) ltac:(vm_compute;reflexivity)) as N.
 pose proof (good_tap d st H 32 (Tap 232774 32 None 846 808) ltac:(lia) ltac:(vm_compute;auto)) as X.
 exact (wiring32 d st H 82280 42 275 _ _ (clear_bits d st _ _ _ _ X N) ltac:(vm_compute;reflexivity)).
Qed.
Lemma masked k p n j r t a x : G a x ->
 row_at cells p n = Some (assignment k 32 (VExprBinOp VBinBAnd a bits)) ->
 row_at cells r t = Some (assignment j 32 (VExprBinOp VBinBOr (node 82280) (node k))) ->
 word st j=merge (word st 232774) (mask st) x.
Proof.
 intros A T U. pose proof (wiring32 d st H k p n _ _ (clear_bits d st _ _ _ _ A selected) T) as R.
 exact (CsrWrite.same d st _ _ (wiring32 d st H j r t _ _ (set_bits d st _ _ _ _ retained R) U)).
Qed.
Lemma value : candidate st supervisor37 = merge (word st 232774) (mask st) (modify st).
Proof.
 pose proof (masked 82526 826 324 82541 826 470 _ _
   (good_tap d st H 32 (Tap 215200 32 None 826 228) ltac:(lia) ltac:(vm_compute;auto))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X82541.
 pose proof (masked 82493 826 449 82506 826 590 _ _
   (good_tap d st H 32 (Tap 72787 32 None 826 312) ltac:(lia) ltac:(vm_compute;auto))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X82506.
 pose proof (masked 82442 826 577 82455 826 708 _ _
   (good_tap d st H 32 (Tap 72736 32 None 826 441) ltac:(lia) ltac:(vm_compute;auto))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X82455.
 pose proof (masked 82390 431 452 82404 433 650 _ _
   (CsrCommands.immediate d st H)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X82404.
 pose proof (masked 82339 820 514 82352 820 752 _ _
   (good_tap d st H 32 (Tap 72652 32 None 820 347) ltac:(lia) ltac:(vm_compute;auto))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X82352.
 pose proof (masked 82285 820 503 82300 820 742 _ _
   (good_tap d st H 32 (Tap 72602 32 None 820 346) ltac:(lia) ltac:(vm_compute;auto))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X82300.
 destruct (CsrNormalData.form d st H) as (A&B&C&D).
 unfold modify. rewrite <-A,<-B,<-C,<-D.
 unfold candidate,supervisor37. cbn [atp nth data id]. unfold arg,CsrNormalData.imm.
 destruct (clears_i st);[exact X82300|].
 destruct (modifies st 24691);[exact X82352|].
 destruct (writes_i st);[exact X82404|].
 destruct (modifies st 12403);[exact X82455|].
 destruct (modifies st 8307);[exact X82506|exact X82541].
Qed.
End Circuit.
End CsrPathSupervisor.
