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
Module PipelineZicsrMie.
Definition keep := (join 32 8 (join 24 4 (slice 232773 12 20) (join 4 2 (join 2 1 (RV.lit 1 0) (slice 232773 10 1)) (join 2 1 (RV.lit 1 0) (slice 232773 8 1)))) (join 8 4 (join 4 2 (join 2 1 (RV.lit 1 0) (slice 232773 6 1)) (join 2 1 (RV.lit 1 0) (slice 232773 4 1))) (join 4 2 (join 2 1 (RV.lit 1 0) (slice 232773 2 1)) (join 2 1 (RV.lit 1 0) (slice 232773 0 1))))).
Definition kept x := (parts (parts (field x 12 20) (parts (parts 0 (field x 10 1) 1 1) (parts 0 (field x 8 1) 1 1) 2 2) 20 4) (parts (parts (parts 0 (field x 6 1) 1 1) (parts 0 (field x 4 1) 1 1) 2 2) (parts (parts 0 (field x 2 1) 1 1) (parts 0 (field x 0 1) 1 1) 2 2) 4 4) 24 8).
Definition wrote k := (join 32 8 (join 24 4 (RV.lit 20 0) (join 4 2 (join 2 1 (slice k 11 1) (RV.lit 1 0)) (join 2 1 (slice k 9 1) (RV.lit 1 0)))) (join 8 4 (join 4 2 (join 2 1 (slice k 7 1) (RV.lit 1 0)) (join 2 1 (slice k 5 1) (RV.lit 1 0))) (join 4 2 (join 2 1 (slice k 3 1) (RV.lit 1 0)) (join 2 1 (slice k 1 1) (RV.lit 1 0))))).
Definition bits x := (parts (parts 0 (parts (parts (field x 11 1) 0 1 1) (parts (field x 9 1) 0 1 1) 2 2) 20 4) (parts (parts (parts (field x 7 1) 0 1 1) (parts (field x 5 1) 0 1 1) 2 2) (parts (parts (field x 3 1) 0 1 1) (parts (field x 1 1) 0 1 1) 2 2) 4 4) 24 8).
Ltac clear_bit :=
 repeat match goal with
 | |- context [Z.testbit (parts ?a ?b ?w ?n) ?i] =>
    rewrite (part_bit a b w n i ltac:(vm_compute;split;discriminate || reflexivity) ltac:(vm_compute;discriminate));
    let z := eval vm_compute in (i <? n) in change (i <? n) with z;
    cbn beta iota
 | |- context [Z.testbit (field ?x ?o ?n) ?i] =>
    rewrite (field_bit x o n i ltac:(vm_compute;discriminate) ltac:(vm_compute;split;discriminate || reflexivity))
 end;try rewrite Z.land_spec; try rewrite andb_false_r;try reflexivity;now rewrite andb_true_r.
Lemma vacant x : kept (Z.land x 0xaaa)=0.
Proof.
 unfold kept. apply StatusBits.bounded; [apply (StatusBits.bound _ _ 24 8);lia|lia|].
 intro i. do 32 (destruct i;[intro;clear_bit|]). lia.
Qed.
Lemma masked_value x: bits x=Z.land x 0xaaa.
Proof.
 unfold bits. apply StatusBits.bounded; [apply (StatusBits.bound _ _ 24 8);lia|apply IrqSample.bound;[lia|reflexivity]|].
 intro i. do 32 (destruct i;[intro;clear_bit|]). lia.
Qed.
Definition immediate := join 32 4 (RV.lit 28 0) (join 4 2 (IrqPack.pair (single 210259 5 427 708 3)) (IrqPack.pair (single 210259 5 427 708 1))).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st 32).
Lemma keep_value x : word st 232773=Z.land x 0xaaa -> G keep 0.
Proof.
 intro E.
 assert (V:ev d st keep=value 32 (kept (word st 232773))).
 { unfold keep,kept.
   repeat match goal with
   | |- ev _ _ _ = value _ (parts _ _ ?w ?n) =>
      refine (join_value d st w n _ _ _ _ ltac:(lia) ltac:(lia) _ _)
   | |- ev _ _ _ = value _ (field _ ?i ?n) =>
      exact (proj2 (slice_good d st H 232773 i n 846 807 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(lia)))
   | |- ev _ _ _ = value _ 0 => reflexivity
   end. }
 rewrite E,vacant in V. split; [lia|exact V].
Qed.
Lemma immediate_value : G immediate (Z.land (word st 210259) 0xaaa).
Proof.
 pose proof (good_tap _ _ H 5 (Tap 210259 5 None 427 708) ltac:(lia) ltac:(vm_compute;auto)) as B.
 assert (R:0<=word st 210259<32) by exact (proj1 B).
 split;[apply IrqSample.bound;[lia|reflexivity]|].
 replace (Z.land (word st 210259) 0xaaa) with
  (parts 0 (parts (parts (IrqBits.piece (word st 210259) 3) 0 1 1) (parts (IrqBits.piece (word st 210259) 1) 0 1 1) 2 2) 28 4)
  by (clear -R;generalize R;generalize (word st 210259);intros n Q;assert (A:n=Z.of_nat (Z.to_nat n)) by lia;rewrite A;generalize (Z.to_nat n) A; intros i T;do 32 (destruct i;[reflexivity|]);lia).
 refine (join_value d st 28 4 _ _ _ _ ltac:(lia) ltac:(lia) _ _);[reflexivity|].
 refine (join_value d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) _ _).
 { refine (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) _ _);[|reflexivity].
   exact (one d st H 210259 5 427 708 3 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)). }
 refine (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) _ _);[|reflexivity].
 exact (one d st H 210259 5 427 708 1 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)).
Qed.

Lemma data k p n : located p n k 32 -> G (wrote k) (Z.land (word st k) 0xaaa).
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
Lemma masked k p n a x : G keep 0 -> G a x ->
 row_at cells p n = Some (assignment k 32 (VExprBinOp VBinBOr keep a)) ->
 word st k=x.
Proof.
 intros K A T.
 pose proof (CsrWrite.same d st _ _ (wiring32 d st H k p n _ _ (set_bits d st _ _ _ _ K A) T)) as V.
 now rewrite Z.lor_0_l in V.
Qed.
Lemma value x : word st 232773=Z.land x 0xaaa ->
 candidate st machine38 = Z.land (modify st) 0xaaa.
Proof.
 intro E. pose proof (keep_value x E) as K.
 pose proof (masked 79932 826 318 _ _ K (data 215200 826 228 ltac:(vm_compute;auto)) ltac:(vm_compute;reflexivity)) as X82252.
 pose proof (masked 80199 826 447 _ _ K (data 72787 826 312 ltac:(vm_compute;auto)) ltac:(vm_compute;reflexivity)) as X82521.
 pose proof (masked 80147 826 575 _ _ K (data 72736 826 441 ltac:(vm_compute;auto)) ltac:(vm_compute;reflexivity)) as X82480.
 pose proof (masked 80100 431 450 _ _ K immediate_value ltac:(vm_compute;reflexivity)) as X82429.
 pose proof (masked 80060 820 512 _ _ K (data 72652 820 347 ltac:(vm_compute;auto)) ltac:(vm_compute;reflexivity)) as X82377.
 pose proof (masked 80009 820 501 _ _ K (data 72602 820 346 ltac:(vm_compute;auto)) ltac:(vm_compute;reflexivity)) as X82325.
 destruct (CsrNormalData.form d st H) as (A&B&C&D).
 unfold modify. rewrite <-A,<-B,<-C,<-D.
 unfold candidate,machine38. cbn [atp nth data id]. unfold arg,imm.
 destruct (clears_i st);[exact X82325|].
 destruct (modifies st 24691);[exact X82377|].
 destruct (writes_i st);[exact X82429|].
 destruct (modifies st 12403);[exact X82480|].
 destruct (modifies st 8307);[exact X82521|exact X82252].
Qed.
End Circuit.
End PipelineZicsrMie.
