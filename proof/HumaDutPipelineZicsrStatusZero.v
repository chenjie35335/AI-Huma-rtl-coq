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
From Huma Require Import HumaDutTrapNextReplay.
From Huma Require Import HumaDutStatusShadow HumaDutPipelineStatusDelta HumaDutPipelineStatusData HumaDutPipelineStatusWarl HumaDutPipelineZicsrEnable HumaDutIrqCapture.
From Huma Require Import HumaDutPipelineZicsrStatusBits.
Module PipelineZicsrStatusZero.
Import StatusBits PipelineZicsrStatusBits PipelineStatusDelta PipelineStatusWarl.
Definition fixed (m:bool):=if m then 0x1e011 else 0x18011.
Definition shared (m:bool):=if m then 0x7e11aa else 0xc6122.
Definition extra (m:bool):=if m then 0x40 else 0.
Definition hold (m:bool):=if m then 0x7f800604 else 0x7ff216cc.
Lemma partition m x y:
 (Z.land x 0x7ffff7ff=Z.land y 0x7ffff7ff <->
  Z.land x (fixed m)=Z.land y (fixed m) /\ Z.land x (shared m)=Z.land y (shared m) /\
  Z.land x (extra m)=Z.land y (extra m) /\ Z.land x (hold m)=Z.land y (hold m)).
Proof.
 split.
 - intro X. repeat split;match goal with |- Z.land _ ?k=_ =>
   apply (f_equal (fun z=>Z.land z k)) in X;cbn beta in X;rewrite <- !Z.land_assoc in X;
   destruct m;exact X end.
 - intros (A&B&C&D).
   replace 0x7ffff7ff with (Z.lor (fixed m) (Z.lor (shared m) (Z.lor (extra m) (hold m)))) by (destruct m;reflexivity).
   now rewrite !Z.land_lor_distr_r,A,B,C,D.
Qed.
Lemma main m x y z: Z.testbit x 6=false ->
 (Z.land (dut m x y) 0x7ffff7ff=Z.land (reference m x z) 0x7ffff7ff <->
  Z.land y (fixed m)=Z.land x (fixed m) /\ Z.land y (shared m)=Z.land z (shared m) /\
  (m=true -> Z.testbit z 6=false)).
Proof.
 intro B. unfold dut,reference,PipelineStatusData.put,TrapNextWrite.merge.
 rewrite !PipelineZicsrEnable.masked by (destruct m;vm_compute;split;discriminate || reflexivity).
 rewrite preserved,(partition m). unfold PipelineStatusData.merge.
 assert (E:Z.land x 0x40=Z.land z 0x40 <-> Z.testbit z 6=false).
 { split.
   - intro D. apply (f_equal (fun t=>Z.testbit t 6)) in D. cbn beta in D. rewrite !Z.land_spec,B in D.
     change (Z.testbit 0x40 6) with true in D. now rewrite !andb_true_r in D.
   - intro D. apply Z.bits_inj'. intros n N. change 0x40 with (2^6).
     rewrite !Z.land_spec,Z.pow2_bits_eqb by lia.
     destruct (Z.eqb_spec 6 n) as [<-|];[rewrite B,D;reflexivity|now rewrite !andb_false_r]. }
 destruct m;rewrite !Z.land_lor_distr_l,<- !Z.land_assoc.
 - change ((Z.lor (Z.land x 0) (Z.land y 0x1e011)=Z.lor (Z.land x 0x1e011) (Z.land z 0) /\
       Z.lor (Z.land x 0) (Z.land y 0x7e11aa)=Z.lor (Z.land x 0) (Z.land z 0x7e11aa) /\
       Z.lor (Z.land x 0x40) (Z.land y 0)=Z.lor (Z.land x 0) (Z.land z 0x40) /\
       Z.lor (Z.land x 0x7f800604) (Z.land y 0)=Z.lor (Z.land x 0x7f800604) (Z.land z 0)) <->
       Z.land y 0x1e011=Z.land x 0x1e011 /\ Z.land y 0x7e11aa=Z.land z 0x7e11aa /\
       (true=true -> Z.testbit z 6=false)).
   rewrite !Z.land_0_r,!Z.lor_0_l,!Z.lor_0_r,E. intuition.
 - change ((Z.lor (Z.land x 0) (Z.land y 0x18011)=Z.lor (Z.land x 0x18011) (Z.land z 0) /\
       Z.lor (Z.land x 0) (Z.land y 0xc6122)=Z.lor (Z.land x 0) (Z.land z 0xc6122) /\
       Z.lor (Z.land x 0) (Z.land y 0)=Z.lor (Z.land x 0) (Z.land z 0) /\
       Z.lor (Z.land x 0x7ff216cc) (Z.land y 0)=Z.lor (Z.land x 0x7ff216cc) (Z.land z 0)) <->
       Z.land y 0x18011=Z.land x 0x18011 /\ Z.land y 0xc6122=Z.land z 0xc6122 /\
       (false=true -> Z.testbit z 6=false)).
   rewrite !Z.land_0_r,!Z.lor_0_l,!Z.lor_0_r. intuition discriminate.
Qed.
Definition mpp_match (m:bool) x y z :=
 if m then Z.testbit y 11=Z.testbit (mpp (field z 11 2)) 0
 else field x 11 2<>2.
Lemma both_mpp m x y z :
 Z.testbit (dut m x y) 11=Z.testbit (reference m x z) 11 <-> mpp_match m x y z.
Proof.
 destruct m.
 - unfold dut,reference,PipelineStatusData.put,fixup,TrapNextWrite.merge.
   rewrite !PipelineZicsrEnable.masked by (vm_compute;split;discriminate || reflexivity).
   rewrite Z.lor_spec,!Z.land_spec,mpp_field,!part_bit by lia.
   change (Z.testbit x 11 && false || Z.testbit y 11 && true=Z.testbit (mpp (field z 11 2)) 0 <-> mpp_match true x y z).
   now rewrite andb_false_r,andb_true_r,orb_false_l.
 - assert (Q:Z.testbit (dut false x y) 11=Z.testbit (dut false x z) 11).
   { unfold dut,TrapNextWrite.merge. rewrite !PipelineZicsrEnable.masked by (vm_compute;split;discriminate || reflexivity).
     rewrite !Z.lor_spec,!Z.land_spec.
     change (Z.testbit x 11 && true || Z.testbit y 11 && false=Z.testbit x 11 && true || Z.testbit z 11 && false).
     now rewrite !andb_false_r. }
   rewrite Q,mpp_ok. reflexivity.
Qed.
Lemma both_sd m x y z:
 (Z.testbit (PipelineStatusDelta.dut m x y) 31=Z.testbit (PipelineStatusDelta.reference m x z) 31 <->
 Z.testbit y 31=(field (if m then x else z) 13 2=?3)).
Proof.
 unfold PipelineStatusDelta.dut,PipelineStatusDelta.reference,PipelineStatusData.put,fixup,sd,TrapNextWrite.merge.
 rewrite !PipelineZicsrEnable.masked by (destruct m;vm_compute;split;discriminate || reflexivity).
 rewrite Z.lor_spec,!Z.land_spec,fs_field.
 rewrite part_bit by lia. change (31<?13) with false. cbn beta iota.
 rewrite part_bit by lia. change (31-13<?18) with false. cbn beta iota.
 destruct (field (if m then x else z) 13 2=?3),m,(Z.testbit x 31),(Z.testbit y 31);reflexivity.
Qed.

Lemma split32 a b:0<=a<2^32 -> 0<=b<2^32 ->
 (a=b <-> Z.land a 0x7ffff7ff=Z.land b 0x7ffff7ff /\ Z.testbit a 11=Z.testbit b 11 /\ Z.testbit a 31=Z.testbit b 31).
Proof.
 intros X Y. split;[intros ->;auto|]. intros [E [P Q]].
 apply bounded;[exact X|exact Y|]. intros n N. apply (f_equal (fun z=>Z.testbit z (Z.of_nat n))) in E.
 destruct (Nat.eq_dec n 31) as [->|K];[exact Q|]. cbn beta in E. change 0x7ffff7ff with (Z.land (Z.ones 31) (Z.lnot (2^11))) in E.
 rewrite !Z.land_spec,Z.ones_spec_low,Z.lnot_spec,Z.pow2_bits_eqb in E by lia.
 destruct (Z.eqb_spec 11 (Z.of_nat n)) as [T|T];[rewrite <-T;exact P|].
 now rewrite !andb_true_r in E.
Qed.
Definition valid m x y z:=
 Z.land y (fixed m)=Z.land x (fixed m) /\ Z.land y (shared m)=Z.land z (shared m) /\
 (m=true -> Z.testbit z 6=false) /\ mpp_match m x y z /\
 Z.testbit y 31=(field (if m then x else z) 13 2=?3).
Lemma exact m x y z:Z.testbit x 6=false -> (dut m x y=reference m x z <-> valid m x y z).
Proof.
 intro B.
 assert (D:0<=dut m x y<2^32).
 { unfold dut,TrapNextWrite.merge.
   rewrite !PipelineZicsrEnable.masked by (destruct m;vm_compute;split;discriminate || reflexivity).
   apply (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ 32 Z.lor_spec eq_refl ltac:(lia));
    apply IrqSample.bound;[lia|destruct m;reflexivity|lia|destruct m;reflexivity]. }
 assert (V:0<=reference m x z<2^32) by (apply (StatusBits.bound _ _ 19 13);lia).

 rewrite (split32 _ _ D V),(main _ _ _ _ B),both_mpp,both_sd. unfold valid. tauto.
Qed.
End PipelineZicsrStatusZero.
