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
From Huma Require Import HumaDutStatusOther HumaDutCsrNormalStatus.
From Huma Require Import HumaDutPipelineStatusPack HumaDutPipelineStatusWarl.
Import PipelineStatusPack PipelineStatusWarl.
From Huma Require Import HumaDutPipelineZicsrEnable HumaDutPipelineStatusData HumaDutTrapNextWrite.
Module PipelineStatusDelta.
(* Divergent writable bits plus SD and the bit changed by MPP 10 -> 11. *)
Definition mask (m:bool) := if m then 0x8001e851 else 0x80018811.
Definition other (m:bool) := if m then 0x7ffe17ae else 0x7ffe77ee.
Definition dut := TrapNextWrite.merge.
Definition reference := PipelineStatusData.put.
Definition agrees m x y :=
 Z.land (dut m x y) (mask m)=Z.land (reference m x y) (mask m).
Lemma high x : Z.testbit (mpp (field x 11 2)) 1=Z.testbit x 12.
Proof.
 pose proof (bitSlice_bounds 11 13 x) as R.
 change (0<=field x 11 2<4) in R.
 change (Z.testbit (mpp (field x 11 2)) 1=Z.testbit x (1+11)). rewrite <- (field_bit x 11 2 1 ltac:(lia) ltac:(lia)).
 assert (D:field x 11 2=0 \/ field x 11 2=1 \/ field x 11 2=2 \/ field x 11 2=3) by lia.
 destruct D as [->|[->|[->| ->]]];reflexivity.
Qed.
Lemma preserved x : Z.land (fixup x) 0x7ffff7ff=Z.land x 0x7ffff7ff.
Proof.
 apply StatusBits.bounded;[apply IrqSample.bound;[lia|reflexivity]|apply IrqSample.bound;[lia|reflexivity]|].
 unfold fixup. intro i. do 32 (destruct i;[intro;rewrite !Z.land_spec;
   match goal with |-context[Z.testbit 0x7ffff7ff ?j] => let b:=eval vm_compute in (Z.testbit 0x7ffff7ff j) in change (Z.testbit 0x7ffff7ff j) with b end;
   rewrite ?andb_true_r,?andb_false_r;
  repeat match goal with
  | |- context [Z.testbit (parts ?a ?b ?w ?n) ?i] =>
    rewrite (part_bit a b w n i ltac:(vm_compute;split;discriminate || reflexivity) ltac:(vm_compute;discriminate));
    let z := eval vm_compute in (i <? n) in change (i <? n) with z;
    cbn beta iota
  | |- context [Z.testbit (field ?x ?o ?n) ?i] =>
    rewrite (field_bit x o n i ltac:(vm_compute;discriminate) ltac:(vm_compute;split;discriminate || reflexivity))
  end;first [reflexivity|apply high]|]). lia.
Qed.
Lemma common m x y: Z.land (dut m x y) (other m)= Z.land (reference m x y) (other m).
Proof.
 unfold reference,PipelineStatusData.put,dut,TrapNextWrite.merge.
 rewrite !PipelineZicsrEnable.masked by (destruct m;vm_compute;split;discriminate || reflexivity).
 assert (C:Z.land 0x7ffff7ff (other m)=other m) by (destruct m;reflexivity).
 rewrite <-C at 2. rewrite Z.land_assoc,preserved,<-Z.land_assoc,C.
 destruct m;unfold PipelineStatusData.merge;rewrite !Z.land_lor_distr_l,<- !Z.land_assoc;reflexivity.
Qed.
Lemma exact m x y : dut m x y=reference m x y <-> agrees m x y.
Proof.
 unfold agrees. split;[intros ->;reflexivity|]. intro H.
 pose proof (common m x y) as R.
 assert (A:Z.lor (mask m) (other m)=Z.ones 32) by (destruct m;reflexivity).
 assert (D:0<=dut m x y<2^32).
 { unfold dut,TrapNextWrite.merge.
   rewrite !PipelineZicsrEnable.masked by (destruct m;vm_compute;split;discriminate || reflexivity).
   apply (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ 32 Z.lor_spec eq_refl ltac:(lia));
    apply IrqSample.bound;[lia|destruct m;reflexivity|lia|destruct m;reflexivity]. }
 assert (V:0<=reference m x y<2^32) by (apply (StatusBits.bound _ _ 19 13);lia).
 rewrite <-(Z.mod_small _ _ D),<-(Z.mod_small _ _ V),<- !Z.land_ones,<- A,!Z.land_lor_distr_r,H,R by lia. reflexivity.
Qed.
End PipelineStatusDelta.
