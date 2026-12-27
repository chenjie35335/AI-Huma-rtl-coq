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
Module PipelineStatusPack.
Definition keepm k := (join 32 13 (join 19 10 (slice k 23 9) (join 10 4 (RV.lit 6 0) (slice k 13 4))) (join 13 4 (join 9 5 (join 4 2 (RV.lit 2 0) (slice k 9 2)) (join 5 1 (RV.lit 4 0) (slice k 4 1))) (join 4 2 (join 2 1 (RV.lit 1 0) (slice k 2 1)) (join 2 1 (RV.lit 1 0) (slice k 0 1))))).
Definition keepm_value x := (parts (parts (field x 23 9) (parts 0 (field x 13 4) 6 4) 9 10) (parts (parts (parts 0 (field x 9 2) 2 2) (parts 0 (field x 4 1) 4 1) 4 5) (parts (parts 0 (field x 2 1) 1 1) (parts 0 (field x 0 1) 1 1) 2 2) 9 4) 19 13).
Lemma keepm_mask x : keepm_value x=Z.land x 0xff81e615.
Proof.
 unfold keepm_value. apply StatusBits.bounded;[apply (StatusBits.bound _ _ 19 13);lia|apply IrqSample.bound;[lia|reflexivity]|].
 intro i. do 32 (destruct i;[intro;rewrite Z.land_spec;
   match goal with |-context[Z.testbit 0xff81e615 ?j] => let b:=eval vm_compute in (Z.testbit 0xff81e615 j) in change (Z.testbit 0xff81e615 j) with b end;
   rewrite ?andb_true_r,?andb_false_r;status_bit|]). lia.
Qed.
Lemma keepm_good d st (H:observed d st) k p n (E:located p n k 32) :
 good d st 32 (keepm k) (Z.land (word st k) 0xff81e615).
Proof.
 split;[apply IrqSample.bound;[lia|reflexivity]|].
 rewrite <-keepm_mask. unfold keepm,keepm_value.
 repeat match goal with
 | |- ev _ _ _ = value _ (parts _ _ ?w ?u) =>
    refine (join_value d st w u _ _ _ _ ltac:(lia) ltac:(lia) _ _)
 | |- ev _ _ _ = value _ (field _ ?i ?u) =>
    exact (proj2 (slice_good d st H k i u p n E ltac:(lia) ltac:(lia) ltac:(lia)))
 | |- ev _ _ _ = value _ 0 => reflexivity
 end.
Qed.
Definition writem k := (join 32 13 (join 19 10 (RV.lit 9 0) (join 10 4 (slice k 17 6) (RV.lit 4 0))) (join 13 4 (join 9 5 (join 4 2 (slice k 11 2) (RV.lit 2 0)) (join 5 1 (slice k 5 4) (RV.lit 1 0))) (join 4 2 (join 2 1 (slice k 3 1) (RV.lit 1 0)) (join 2 1 (slice k 1 1) (RV.lit 1 0))))).
Definition writem_value x := (parts (parts 0 (parts (field x 17 6) 0 6 4) 9 10) (parts (parts (parts (field x 11 2) 0 2 2) (parts (field x 5 4) 0 4 1) 4 5) (parts (parts (field x 3 1) 0 1 1) (parts (field x 1 1) 0 1 1) 2 2) 9 4) 19 13).
Lemma writem_mask x : writem_value x=Z.land x 0x7e19ea.
Proof.
 unfold writem_value. apply StatusBits.bounded;[apply (StatusBits.bound _ _ 19 13);lia|apply IrqSample.bound;[lia|reflexivity]|].
 intro i. do 32 (destruct i;[intro;rewrite Z.land_spec;
   match goal with |-context[Z.testbit 0x7e19ea ?j] => let b:=eval vm_compute in (Z.testbit 0x7e19ea j) in change (Z.testbit 0x7e19ea j) with b end;
   rewrite ?andb_true_r,?andb_false_r;status_bit|]). lia.
Qed.
Lemma writem_good d st (H:observed d st) k p n (E:located p n k 32) :
 good d st 32 (writem k) (Z.land (word st k) 0x7e19ea).
Proof.
 split;[apply IrqSample.bound;[lia|reflexivity]|].
 rewrite <-writem_mask. unfold writem,writem_value.
 repeat match goal with
 | |- ev _ _ _ = value _ (parts _ _ ?w ?u) =>
    refine (join_value d st w u _ _ _ _ ltac:(lia) ltac:(lia) _ _)
 | |- ev _ _ _ = value _ (field _ ?i ?u) =>
    exact (proj2 (slice_good d st H k i u p n E ltac:(lia) ltac:(lia) ltac:(lia)))
 | |- ev _ _ _ = value _ 0 => reflexivity
 end.
Qed.
Definition keeps k := (join 32 15 (join 17 5 (slice k 20 12) (join 5 3 (RV.lit 2 0) (slice k 15 3))) (join 15 6 (join 9 3 (join 6 4 (RV.lit 2 0) (slice k 9 4)) (join 3 2 (RV.lit 1 0) (slice k 6 2))) (join 6 2 (join 4 3 (RV.lit 1 0) (slice k 2 3)) (join 2 1 (RV.lit 1 0) (slice k 0 1))))).
Definition keeps_value x := (parts (parts (field x 20 12) (parts 0 (field x 15 3) 2 3) 12 5) (parts (parts (parts 0 (field x 9 4) 2 4) (parts 0 (field x 6 2) 1 2) 6 3) (parts (parts 0 (field x 2 3) 1 3) (parts 0 (field x 0 1) 1 1) 4 2) 9 6) 17 15).
Lemma keeps_mask x : keeps_value x=Z.land x 0xfff39edd.
Proof.
 unfold keeps_value. apply StatusBits.bounded;[apply (StatusBits.bound _ _ 17 15);lia|apply IrqSample.bound;[lia|reflexivity]|].
 intro i. do 32 (destruct i;[intro;rewrite Z.land_spec;
   match goal with |-context[Z.testbit 0xfff39edd ?j] => let b:=eval vm_compute in (Z.testbit 0xfff39edd j) in change (Z.testbit 0xfff39edd j) with b end;
   rewrite ?andb_true_r,?andb_false_r;status_bit|]). lia.
Qed.
Lemma keeps_good d st (H:observed d st) k p n (E:located p n k 32) :
 good d st 32 (keeps k) (Z.land (word st k) 0xfff39edd).
Proof.
 split;[apply IrqSample.bound;[lia|reflexivity]|].
 rewrite <-keeps_mask. unfold keeps,keeps_value.
 repeat match goal with
 | |- ev _ _ _ = value _ (parts _ _ ?w ?u) =>
    refine (join_value d st w u _ _ _ _ ltac:(lia) ltac:(lia) _ _)
 | |- ev _ _ _ = value _ (field _ ?i ?u) =>
    exact (proj2 (slice_good d st H k i u p n E ltac:(lia) ltac:(lia) ltac:(lia)))
 | |- ev _ _ _ = value _ 0 => reflexivity
 end.
Qed.
Definition writes k := (join 32 15 (join 17 5 (RV.lit 12 0) (join 5 3 (slice k 18 2) (RV.lit 3 0))) (join 15 6 (join 9 3 (join 6 4 (slice k 13 2) (RV.lit 4 0)) (join 3 2 (slice k 8 1) (RV.lit 2 0))) (join 6 2 (join 4 3 (slice k 5 1) (RV.lit 3 0)) (join 2 1 (slice k 1 1) (RV.lit 1 0))))).
Definition writes_value x := (parts (parts 0 (parts (field x 18 2) 0 2 3) 12 5) (parts (parts (parts (field x 13 2) 0 2 4) (parts (field x 8 1) 0 1 2) 6 3) (parts (parts (field x 5 1) 0 1 3) (parts (field x 1 1) 0 1 1) 4 2) 9 6) 17 15).
Lemma writes_mask x : writes_value x=Z.land x 0xc6122.
Proof.
 unfold writes_value. apply StatusBits.bounded;[apply (StatusBits.bound _ _ 17 15);lia|apply IrqSample.bound;[lia|reflexivity]|].
 intro i. do 32 (destruct i;[intro;rewrite Z.land_spec;
   match goal with |-context[Z.testbit 0xc6122 ?j] => let b:=eval vm_compute in (Z.testbit 0xc6122 j) in change (Z.testbit 0xc6122 j) with b end;
   rewrite ?andb_true_r,?andb_false_r;status_bit|]). lia.
Qed.
Lemma writes_good d st (H:observed d st) k p n (E:located p n k 32) :
 good d st 32 (writes k) (Z.land (word st k) 0xc6122).
Proof.
 split;[apply IrqSample.bound;[lia|reflexivity]|].
 rewrite <-writes_mask. unfold writes,writes_value.
 repeat match goal with
 | |- ev _ _ _ = value _ (parts _ _ ?w ?u) =>
    refine (join_value d st w u _ _ _ _ ltac:(lia) ltac:(lia) _ _)
 | |- ev _ _ _ = value _ (field _ ?i ?u) =>
    exact (proj2 (slice_good d st H k i u p n E ltac:(lia) ltac:(lia) ltac:(lia)))
 | |- ev _ _ _ = value _ 0 => reflexivity
 end.
Qed.
Definition writemi k := (join 32 4 (RV.lit 28 0) (join 4 2 (join 2 1 (single k 5 427 708 3) (RV.lit 1 0)) (join 2 1 (single k 5 427 708 1) (RV.lit 1 0)))).
Definition writemi_value x := (parts 0 (parts (parts (field x 3 1) 0 1 1) (parts (field x 1 1) 0 1 1) 2 2) 28 4).
Lemma writemi_mask x : writemi_value x=Z.land x 0xa.
Proof.
 unfold writemi_value. apply StatusBits.bounded;[apply (StatusBits.bound _ _ 28 4);lia|apply IrqSample.bound;[lia|reflexivity]|].
 intro i. do 32 (destruct i;[intro;rewrite Z.land_spec;
   match goal with |-context[Z.testbit 0xa ?j] => let b:=eval vm_compute in (Z.testbit 0xa j) in change (Z.testbit 0xa j) with b end;
   rewrite ?andb_true_r,?andb_false_r;status_bit|]). lia.
Qed.
Lemma writemi_good d st (H:observed d st)  :
 good d st 32 (writemi 210259) (Z.land (word st 210259) 0xa).
Proof.
 split;[apply IrqSample.bound;[lia|reflexivity]|].
 rewrite <-writemi_mask. unfold writemi,writemi_value.
 repeat match goal with
 | |- ev _ _ _ = value _ (parts _ _ ?w ?u) =>
    refine (join_value d st w u _ _ _ _ ltac:(lia) ltac:(lia) _ _)
 | |- ev _ _ _ = value _ (field _ ?i ?u) =>
    exact (proj2 (good_tap d st H u (Tap 210259 5 (Some i) 427 708) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)))
 | |- ev _ _ _ = value _ 0 => reflexivity
 end.
Qed.
Definition writesi k := (join 32 2 (RV.lit 30 0) (join 2 1 (single k 5 427 708 1) (RV.lit 1 0))).
Definition writesi_value x := (parts 0 (parts (field x 1 1) 0 1 1) 30 2).
Lemma writesi_mask x : writesi_value x=Z.land x 0x2.
Proof.
 unfold writesi_value. apply StatusBits.bounded;[apply (StatusBits.bound _ _ 30 2);lia|apply IrqSample.bound;[lia|reflexivity]|].
 intro i. do 32 (destruct i;[intro;rewrite Z.land_spec;
   match goal with |-context[Z.testbit 0x2 ?j] => let b:=eval vm_compute in (Z.testbit 0x2 j) in change (Z.testbit 0x2 j) with b end;
   rewrite ?andb_true_r,?andb_false_r;status_bit|]). lia.
Qed.
Lemma writesi_good d st (H:observed d st)  :
 good d st 32 (writesi 210259) (Z.land (word st 210259) 0x2).
Proof.
 split;[apply IrqSample.bound;[lia|reflexivity]|].
 rewrite <-writesi_mask. unfold writesi,writesi_value.
 repeat match goal with
 | |- ev _ _ _ = value _ (parts _ _ ?w ?u) =>
    refine (join_value d st w u _ _ _ _ ltac:(lia) ltac:(lia) _ _)
 | |- ev _ _ _ = value _ (field _ ?i ?u) =>
    exact (proj2 (good_tap d st H u (Tap 210259 5 (Some i) 427 708) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)))
 | |- ev _ _ _ = value _ 0 => reflexivity
 end.
Qed.
End PipelineStatusPack.
