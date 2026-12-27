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
From Huma Require Import HumaDutGrant HumaDutTransactions HumaDutPc HumaDutModeDut HumaDutCsrCause.
Import Transactions.
From Huma Require Import HumaDutCsrNormalStep HumaDutCsrNormalDut HumaDutCsrNormalAlias
  HumaDutCsrNormalInject HumaDutCsrNormalMasks HumaDutModeEvent HumaDutSeqDecode
  HumaDutStatusRef HumaDutStatusBits.
From Huma Require Import HumaDutCsrNormalReadHead HumaDutCsrNormalReadSelect
  HumaDutCsrNormalRead HumaDutCsrNormalSkip HumaDutCsrNormalData HumaStoreChecker
  HumaDutCsrNormalReadResult.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathHeld HumaDutCsrPathReadPort HumaDutCsrNormalReadView
 HumaDutCsrReadonly HumaDutCsrNormalBuffer HumaDutCsrNormalPort HumaDutCsrNormalRequest
 HumaDutRdLookup HumaDutRdPlan HumaDutRdDecode HumaDutUpper HumaDutNoWrite HumaDutUValue
 HumaDutGprAddr HumaDutResult HumaDutResultPath HumaDutCsrPathRequest HumaDutCsrNormalImmediate.
From Huma Require Import HumaDutCsrPathLookup HumaDutCsrPathPermit.
From Huma Require Import HumaDutCsrPathTrapHeld HumaDutCsrNormalPins.
From Huma Require Import HumaDutCsrPathMachineTail HumaDutCsrPathMachineHeld HumaDutCsrPathView.
From Huma Require Import HumaDutCsrPathAliasPending HumaDutCsrPathAliasWindow HumaDutCsrPathMachine HumaDutCsrPathTail HumaDutIrqPack HumaDutIrqCapture HumaDutIrqEnabled HumaDutArbBus.
From Huma Require Import HumaDutCsrPathAliasRead HumaDutCsrPathMachineValue HumaDutStatusShadow.
Module CsrPathSStatus.
Import CsrNormalReadHead CsrNormalReadSelect CsrNormalReadResult StatusBits.
Definition pack_status x :=
 parts (parts (field x 31 1) (parts 0 (field x 18 2) 11 2) 1 13)
 (parts (parts (parts 0 (field x 13 4) 1 4) (parts 0 (field x 8 1) 4 1) 5 5)
 (parts (parts 0 (field x 4 2) 2 2) (parts 0 (field x 0 2) 2 2) 4 4) 10 8) 14 18.
Lemma packed x : pack_status x=Z.land x 0x800de133.
Proof.
 unfold pack_status.
 apply bounded;[apply (StatusBits.bound _ _ 14 18);lia|apply IrqSample.bound;[lia|reflexivity]|].
 intro i. do 32 (destruct i;[intro;rewrite Z.land_spec;
   match goal with |-context[Z.testbit 0x800de133 ?j] => let b:=eval vm_compute in (Z.testbit 0x800de133 j) in change (Z.testbit 0x800de133 j) with b end;
   rewrite ?andb_true_r,?andb_false_r;status_bit|]). lia.
Qed.
Lemma physical d st : observed d st -> word st 53425=256 ->
 word st 57202=Z.land (word st 235490) 0x800de133.
Proof.
 intros H E. pose proof (CsrPathReadPort.bus _ _ H) as X. rewrite E in X.
 cbn [Z.eqb Pos.eqb] in X;rewrite ?Z.lor_0_l,?Z.lor_0_r in X;rewrite X.
 exact (packed _).
Qed.

Definition compatible (s:nat->IFF) k :=
 forall j,StatusShadow.latest s k=Some j -> Z.land (word (fst(s j)) 323818) 0x80000011=0.
Lemma clean init env s k :
 DutTrace.legal init env s k -> k<>O -> compatible s k ->
 Z.land (word (fst(s k)) 235490) 0x80000011=0.
Proof.
 destruct k as [|k];[contradiction|].
 intros L _ A. pose proof (StatusShadow.replay _ _ _ _ L) as R.
 apply (f_equal (fun z=>Z.land z 0x80000011)) in R.
 unfold StatusShadow.hidden,StatusShadow.written in R. cbn beta in R.
 rewrite <- !Z.land_assoc,StatusShadow.origin in R. change (Z.land 0xff81e615 0x80000011) with 0x80000011 in R. rewrite R.
 destruct (StatusShadow.latest s (S k)) as [j|] eqn:Y;[exact (A j Y)|reflexivity].
Qed.
Lemma both q : 0<=q<2^32 -> Z.land q 0x80000011=0 ->
 Z.land q 0x80000003000de122=Z.land q 0x800de133.
Proof.
 intros Q M. change (Z.land q 0x80000003000de122=Z.land q (Z.lor 0xde122 0x80000011)).
 rewrite Z.land_lor_distr_r,M,Z.lor_0_r.
 rewrite <-(Z.mod_small _ _ Q) at 1. rewrite <-Z.land_ones by lia. now rewrite <-Z.land_assoc.
Qed.
Lemma sample init env s k :
 DutTrace.legal init env s (S k) -> k<>O -> let old:=fst(s k) in let st:=fst(s(S k)) in
 rv32 st -> word st 216475=256 -> compatible s k ->
 bitSlice (word st 74574) 0 32=Z.land (word old 235490) 0x800de133.
Proof.
 intros L NZ old st W X A.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (DutEdge.at_edge _ _ _ _ L) as (e&J&T).
 pose proof (CsrPathMachineValue.captured _ _ _ CsrPathMachineHeld.MStatus J T) as Sample.
 change (word st 232778=word old 235490) in Sample.
 pose proof (proj1 (CsrPathPermit.gates _ _ H)) as Gate. rewrite X in Gate.
 apply (CsrPathAliasRead.choose _ _ H);[apply IrqSample.bound;[lia|reflexivity]|].
 rewrite X. change (CsrNormalData.prior st=Z.land (word old 235490) 0x800de133).
 transitivity (Z.land (word old 235490) 0x80000003000de122).
 - refine (CsrPathAliasRead.actual _ _ H _ _ _ W Gate X eq_refl _ _).
   + unfold raw. rewrite X. exact Sample.
   + unfold mask. rewrite X. reflexivity.
 - apply both;[exact (proj1 (PhysicalPc.get _ _ J 235490 32 848 849 ltac:(vm_compute;auto)))|].
   exact (clean _ _ _ _ (DutEdge.previous _ _ _ _ L) NZ A).
Qed.
End CsrPathSStatus.
