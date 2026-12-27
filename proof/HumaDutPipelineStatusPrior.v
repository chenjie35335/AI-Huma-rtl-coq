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
From Huma Require Import HumaDutCsrPathReadFamily HumaDutCsrPathAliasRead HumaDutCsrPathReadBanks HumaDutCsrPathMachine HumaDutCsrNormalReadDut HumaDutCsrNormalPort.
From Huma Require Import HumaDutCsrPathMachineValue HumaDutCsrPathSStatus HumaDutCsrNormalAligned.
From Huma Require Import HumaCsrChecker.
Module PipelineStatusPrior.
Import CsrNormalReadHead CsrNormalReadSelect CsrNormalReadResult CsrPathMachineHeld.
Definition mask (m:bool) := if m then 0x7e19ea else 0xc6122.
Definition addr (m:bool) := if m then 0x300 else 0x100.
Lemma reads init env s j (m:bool) : DutTrace.legal init env s (S j) ->
 let old:=fst(s j) in let st:=fst(s(S j)) in rv32 st ->
 word st 216475=addr m -> word old 235494=addr m ->
 Z.land (CsrNormalPort.read_csr old) (mask m)=Z.land (CsrNormalData.prior st) (mask m).
Proof.
 intros L old st W X Y.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (DutEdge.at_edge _ _ _ _ L) as (e&J&T).
 pose proof (CsrPathMachineValue.captured _ _ _ CsrPathMachineHeld.MStatus J T) as Sample.
 change (word st 232778=word old 235490) in Sample.
 pose proof (proj1 (CsrPathPermit.gates _ _ H)) as Gate. rewrite X in Gate.
 pose proof (CsrNormalReadDut.bus e old J) as B.
 destruct m;unfold addr in *;rewrite Y in B;cbn [Z.eqb Pos.eqb] in B;rewrite ?Z.lor_0_l,?Z.lor_0_r in B;rewrite B.
 - pose proof (CsrPathMachineValue.actual d st H MStatus W Gate X) as R.
   change (CsrNormalData.prior st=Z.land (word st 232778) 0x7e19ea) in R.
   rewrite R,Sample,<-Z.land_assoc. reflexivity.
 - assert (R:CsrNormalData.prior st=Z.land (word old 235490) 0x80000003000de122).
   { refine (CsrPathAliasRead.actual _ _ H _ _ _ W Gate X eq_refl _ _).
     + unfold raw. rewrite X. exact Sample.
     + unfold CsrNormalReadHead.mask. rewrite X. reflexivity. }
   change (Z.land (CsrPathSStatus.pack_status (word old 235490)) (mask false)=Z.land (CsrNormalData.prior st) (mask false)).
   rewrite CsrPathSStatus.packed,R,<- !Z.land_assoc. reflexivity.
Qed.
Import CsrNormalData CsrNormalPort CsrNormalAligned.
Lemma modify_mask old st a :
 ctrl old=mode st -> operand old=selected st ->
 (mode st<>1 -> Z.land (read_csr old) a=Z.land (prior st) a) ->
 Z.land (result old) a=Z.land (modify st) a.
Proof.
 intros M V R. unfold result. rewrite M,V.
 unfold mode,selected,modify in *. destruct (clears_i st);
    [cbn [Z.eqb Pos.eqb orb];rewrite <-Z.land_assoc,R,(Z.land_comm (prior st) (inv32 _)),Z.land_assoc by discriminate;reflexivity|].
 destruct (modifies st 24691);[cbn [Z.eqb Pos.eqb orb];rewrite !Z.land_lor_distr_l,R,Z.lor_comm by discriminate;reflexivity|].
 destruct (writes_i st);[reflexivity|].
 destruct (modifies st 12403);[cbn [Z.eqb Pos.eqb orb];rewrite <-Z.land_assoc,R,(Z.land_comm (prior st) (inv32 _)),Z.land_assoc by discriminate;reflexivity|].
 destruct (modifies st 8307);[cbn [Z.eqb Pos.eqb orb];rewrite !Z.land_lor_distr_l,R,Z.lor_comm by discriminate;reflexivity|reflexivity].
Qed.
End PipelineStatusPrior.
