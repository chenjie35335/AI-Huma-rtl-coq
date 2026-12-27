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
Module PipelineZicsrSie.
Definition bits := IrqPack.soft 32 232772 846 806.
Definition mask st := Z.land (word st 232772) 0x222.
Definition merge x m y := Z.lor (Z.land x (inv32 m)) (Z.land y m).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st 32).
Lemma selected : G bits (mask st).
Proof.
 split;[apply IrqSample.bound;[lia|reflexivity]|exact (soft_value d st H 232772 846 806 32 ltac:(vm_compute;auto) (or_intror eq_refl))].
Qed.
Lemma retained : G (node 79958) (Z.land (word st 232773) (inv32 (mask st))).
Proof.
 pose proof (wiring32 d st H 79945 11 63 _ _ (invert d st _ _ selected) ltac:(vm_compute;reflexivity)) as N.
 pose proof (good_tap d st H 32 (Tap 232773 32 None 846 807) ltac:(lia) ltac:(vm_compute;auto)) as X.
 exact (wiring32 d st H 79958 42 274 _ _ (clear_bits d st _ _ _ _ X N) ltac:(vm_compute;reflexivity)).
Qed.
Lemma masked k p n j r t a x : G a x ->
 row_at cells p n = Some (assignment k 32 (VExprBinOp VBinBAnd a bits)) ->
 row_at cells r t = Some (assignment j 32 (VExprBinOp VBinBOr (node 79958) (node k))) ->
 word st j=merge (word st 232773) (mask st) x.
Proof.
 intros A T U. pose proof (wiring32 d st H k p n _ _ (clear_bits d st _ _ _ _ A selected) T) as R.
 exact (CsrWrite.same d st _ _ (wiring32 d st H j r t _ _ (set_bits d st _ _ _ _ retained R) U)).
Qed.
Lemma value : candidate st supervisor38 = merge (word st 232773) (mask st) (modify st).
Proof.
 pose proof (masked 80212 826 319 80225 826 465 _ _
   (good_tap d st H 32 (Tap 215200 32 None 826 228) ltac:(lia) ltac:(vm_compute;auto))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X82541.
 pose proof (masked 80161 826 446 80174 826 589 _ _
   (good_tap d st H 32 (Tap 72787 32 None 826 312) ltac:(lia) ltac:(vm_compute;auto))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X82506.
 pose proof (masked 80109 826 574 80122 826 707 _ _
   (good_tap d st H 32 (Tap 72736 32 None 826 441) ltac:(lia) ltac:(vm_compute;auto))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X82455.
 pose proof (masked 80073 431 449 80086 433 649 _ _
   (CsrCommands.immediate d st H)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X82404.
 pose proof (masked 80022 820 511 80035 820 751 _ _
   (good_tap d st H 32 (Tap 72652 32 None 820 347) ltac:(lia) ltac:(vm_compute;auto))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X82352.
 pose proof (masked 79971 820 500 79984 820 741 _ _
   (good_tap d st H 32 (Tap 72602 32 None 820 346) ltac:(lia) ltac:(vm_compute;auto))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X82300.
 destruct (CsrNormalData.form d st H) as (A&B&C&D).
 unfold modify. rewrite <-A,<-B,<-C,<-D.
 unfold candidate,supervisor38. cbn [atp nth data id]. unfold arg,CsrNormalData.imm.
 destruct (clears_i st);[exact X82300|].
 destruct (modifies st 24691);[exact X82352|].
 destruct (writes_i st);[exact X82404|].
 destruct (modifies st 12403);[exact X82455|].
 destruct (modifies st 8307);[exact X82506|exact X82541].
Qed.
End Circuit.
End PipelineZicsrSie.
