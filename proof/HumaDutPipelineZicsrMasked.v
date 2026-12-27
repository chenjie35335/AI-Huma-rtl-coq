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

From Huma Require Import HumaDutCsrPathReadValue HumaDutCsrPathReadFamily HumaDutCsrPathReadBanks HumaDutPipelineZicsrBypass.
Module PipelineZicsrMasked.
Import CsrNormalReadHead CsrNormalReadSelect CsrNormalReadResult.
Import CsrPathReadBanks CsrPathHeld CsrPathReadFamily.
Section Sample.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis Width:CsrNormalReadResult.rv32 st.
Lemma shared f :
 word st 216475=address (Stable (Shared f)) ->
 bitSlice (word st 74574) 0 32=view st (BankPins.addr (bank f)) (word old (CsrPathHeld.physical f)).
Proof.
 intro X. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (DutEdge.at_edge _ _ _ _ L) as (e&J&T).
 rewrite (PipelineZicsrBypass.ordinary d st (Stable (Shared f)) H eq_refl X).
 change (word st 216475=BankPins.addr (bank f)) in X.
 pose proof (proj1 (CsrPathPermit.gates d st H)) as Gate. rewrite X in Gate.
 assert (Y:CsrPathLookup.supported (BankPins.addr (bank f))=true) by (destruct f as [| | | | | |[]];vm_compute;reflexivity).
 pose proof (CsrPathReadValue.captured _ _ _ f J T) as Sample. fold old st in Sample.
 rewrite <-Sample. exact (CsrPathReadValue.actual d st H _ (CsrPathReadValue.shared f) Width (eq_trans Gate Y) X).
Qed.
Lemma machine f :
 word st 216475=address (Stable (Machine f)) ->
 bitSlice (word st 74574) 0 32=Z.land (word old (CsrPathMachineHeld.physical f)) (CsrPathMachineTail.bits (CsrPathMachineHeld.address f)).
Proof.
 intro X. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (DutEdge.at_edge _ _ _ _ L) as (e&J&T).
 pose proof (CsrPathMachineValue.captured _ _ _ f J T) as Sample. fold old st in Sample.
 rewrite <-Sample. exact (CsrPathMachineValue.common d st f H Width X).
Qed.
Lemma status : word st 216475=256 ->
 bitSlice (word st 74574) 0 32=Z.land (word old 235490) 0xde122.
Proof.
 intro X. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (DutEdge.at_edge _ _ _ _ L) as (e&J&T).
 pose proof (CsrPathMachineValue.captured _ _ _ CsrPathMachineHeld.MStatus J T) as Sample.
 change (word st 232778=word old 235490) in Sample.
 pose proof (proj1 (CsrPathPermit.gates _ _ H)) as Gate. rewrite X in Gate.
 rewrite (PipelineZicsrBypass.ordinary d st SStatus H eq_refl X).
 transitivity (Z.land (word old 235490) 0x80000003000de122).
 - refine (CsrPathAliasRead.actual _ _ H _ _ _ Width Gate X eq_refl _ _).
   + unfold raw. rewrite X. exact Sample.
   + unfold mask. rewrite X. reflexivity.
 - pose proof (proj1 (PhysicalPc.get _ _ J 235490 32 848 849 ltac:(vm_compute;auto))) as B.
   fold old in B. rewrite <-(Z.mod_small _ _ B) at 1. rewrite <-Z.land_ones by lia. now rewrite <-Z.land_assoc.
Qed.
End Sample.
Lemma dropped q b c : Z.land b c=0 -> Z.land q b=q -> Z.land q c=0.
Proof. intros B Q. rewrite <-Q,<- Z.land_assoc,B,Z.land_0_r. reflexivity. Qed.
Lemma low st a q : view st a q=q -> CsrPathReadValue.visible st a q.
Proof.
 unfold view,CsrPathReadValue.visible,CsrPathReadValue.low. destruct (epc a && flag st 72518).
 - unfold clear. intro Q. change (q mod 4=0). pose proof (Z.div_mod q 4 ltac:(lia)). lia.
 - unfold bits. intro Q. rewrite <-Z.land_ones by (destruct (a=?833),(a=?321);lia).
   destruct (a=?833),(a=?321);(eapply dropped;[|exact Q];reflexivity).
Qed.
End PipelineZicsrMasked.
