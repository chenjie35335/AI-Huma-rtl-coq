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
Module PipelineZicsrMeDeleg.
Definition keep :=
 join 32 15 (join 17 1 (slice 232769 16 16) (RV.lit 1 0))
 (join 15 11 (join 4 3 (slice 232769 14 1) (RV.lit 3 0)) (join 11 10 (slice 232769 10 1) (RV.lit 10 0))).
Definition kept x :=
 parts (parts (field x 16 16) 0 16 1) (parts (parts (field x 14 1) 0 1 3) (parts (field x 10 1) 0 1 10) 4 11) 17 15.
Definition wrote k :=
 join 32 15 (join 17 1 (RV.lit 16 0) (slice k 15 1))
 (join 15 11 (join 4 3 (RV.lit 1 0) (slice k 11 3)) (join 11 10 (RV.lit 1 0) (slice k 0 10))).
Definition bits x :=
 parts (parts 0 (field x 15 1) 16 1) (parts (parts 0 (field x 11 3) 1 3) (parts 0 (field x 0 10) 1 10) 4 11) 17 15.
Ltac clear_bit :=
 repeat match goal with
 | |- context [Z.testbit (parts ?a ?b ?w ?n) ?i] =>
    rewrite (part_bit a b w n i ltac:(vm_compute;split;discriminate || reflexivity) ltac:(vm_compute;discriminate));
    let z := eval vm_compute in (i <? n) in change (i <? n) with z;
    cbn beta iota
 | |- context [Z.testbit (field ?x ?o ?n) ?i] =>
    rewrite (field_bit x o n i ltac:(vm_compute;discriminate) ltac:(vm_compute;split;discriminate || reflexivity))
 end;try rewrite Z.land_spec; try rewrite andb_false_r;try reflexivity;now rewrite andb_true_r.
Lemma vacant x : kept x=Z.land x 0xffff4400.
Proof.
 unfold kept. apply StatusBits.bounded; [apply (StatusBits.bound _ _ 17 15);lia|apply IrqSample.bound;[lia|reflexivity]|].
 intro i. do 32 (destruct i;[intro;clear_bit|]). lia.
Qed.
Lemma masked_value x: bits x=Z.land x 0xbbff.
Proof.
 unfold bits. apply StatusBits.bounded; [apply (StatusBits.bound _ _ 17 15);lia|apply IrqSample.bound;[lia|reflexivity]|].
 intro i. do 32 (destruct i;[intro;clear_bit|]). lia.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st 32).
Let prior_bits := Z.land (word st 232769) 0xffff4400.
Lemma keep_value : G keep prior_bits.
Proof.
 assert (V:ev d st keep=value 32 (kept (word st 232769))).
 { unfold keep,kept.
   repeat match goal with
   | |- ev _ _ _ = value _ (parts _ _ ?w ?n) =>
      refine (join_value d st w n _ _ _ _ ltac:(lia) ltac:(lia) _ _)
   | |- ev _ _ _ = value _ (field _ ?i ?n) =>
      exact (proj2 (slice_good d st H 232769 i n 846 803 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(lia)))
   | |- ev _ _ _ = value _ 0 => reflexivity
   end. }
 rewrite vacant in V. split; [apply IrqSample.bound;[lia|reflexivity]|exact V].
Qed.
Lemma immediate_value : G (join 32 5 (RV.lit 27 0) (node 210259)) (Z.land (word st 210259) 0xbbff).
Proof.
 pose proof (good_tap _ _ H 5 (Tap 210259 5 None 427 708) ltac:(lia) ltac:(vm_compute;auto)) as B.
 assert (R:0<=word st 210259<32) by exact (proj1 B).
 replace (Z.land (word st 210259) 0xbbff) with (word st 210259)
  by (clear -R;generalize R;generalize (word st 210259);intros n Q;assert (A:n=Z.of_nat (Z.to_nat n)) by lia;rewrite A;generalize (Z.to_nat n) A; intros i T;do 32 (destruct i;[reflexivity|]);lia).
 exact (CsrCommands.immediate d st H).
Qed.
Lemma data k p n : located p n k 32 -> G (wrote k) (Z.land (word st k) 0xbbff).
Proof.
 intro E. split;[apply IrqSample.bound;[lia|reflexivity]|].
 rewrite <-masked_value. unfold wrote,bits.
 repeat match goal with
   | |- ev _ _ _ = value _ (parts _ _ ?w ?u) =>
      refine (join_value d st w u _ _ _ _ ltac:(lia) ltac:(lia) _ _)
   | |- ev _ _ _ = value _ (field _ ?i ?u) =>
      exact (proj2 (slice_good d st H k i u p n E ltac:(lia) ltac:(lia) ltac:(lia)))
   | |- ev _ _ _ = value _ 0 => reflexivity
   end.
Qed.
Lemma masked k p n a x : G keep prior_bits -> G a x ->
 row_at cells p n = Some (assignment k 32 (VExprBinOp VBinBOr keep a)) ->
 word st k=Z.lor prior_bits x.
Proof.
 intros K A T.
 pose proof (CsrWrite.same d st _ _ (wiring32 d st H k p n _ _ (set_bits d st _ _ _ _ K A) T)) as V.
 exact V.
Qed.
Lemma value :
 candidate st (BankPins.operands BankPins.csr42) = Z.lor prior_bits (Z.land (modify st) 0xbbff).
Proof.
 pose proof keep_value as K.
 pose proof (masked 90028 826 341 _ _ K (data 215200 826 228 ltac:(vm_compute;auto)) ltac:(vm_compute;reflexivity)) as X82252.
 pose proof (masked 90100 826 451 _ _ K (data 72787 826 312 ltac:(vm_compute;auto)) ltac:(vm_compute;reflexivity)) as X82521.
 pose proof (masked 90083 826 579 _ _ K (data 72736 826 441 ltac:(vm_compute;auto)) ltac:(vm_compute;reflexivity)) as X82480.
 pose proof (masked 90065 431 454 _ _ K immediate_value ltac:(vm_compute;reflexivity)) as X82429.
 pose proof (masked 90040 820 516 _ _ K (data 72652 820 347 ltac:(vm_compute;auto)) ltac:(vm_compute;reflexivity)) as X82377.
 pose proof (masked 90029 820 505 _ _ K (data 72602 820 346 ltac:(vm_compute;auto)) ltac:(vm_compute;reflexivity)) as X82325.
 destruct (CsrNormalData.form d st H) as (A&B&C&D).
 unfold modify. rewrite <-A,<-B,<-C,<-D.
 unfold candidate. cbn [BankPins.operands BankPins.csr42]. cbn [atp nth data id]. unfold arg,imm.
 destruct (clears_i st);[exact X82325|].
 destruct (modifies st 24691);[exact X82377|].
 destruct (writes_i st);[exact X82429|].
 destruct (modifies st 12403);[exact X82480|].
 destruct (modifies st 8307);[exact X82521|exact X82252].
Qed.
End Circuit.
End PipelineZicsrMeDeleg.
