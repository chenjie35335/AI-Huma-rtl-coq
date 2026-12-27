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
Module PipelineZicsrPrior.
Import CsrNormalReadHead CsrNormalReadSelect CsrNormalReadResult CsrPathMachineHeld.
Lemma common d st : observed d st -> (word st 216475=0x304 \/ word st 216475=0x104) ->
 bitSlice (word st 74574) 0 32=CsrNormalData.prior st.
Proof.
 intros H X.
 assert (Y:PhysicalGuard.read d st 74569 false).
 { pose proof (gate_or d st H 74569 500 212 74555 74560 _ _ ltac:(vm_compute;reflexivity)
    (BankRef.choose _ _ H 74555 491 97 836 ltac:(vm_compute;reflexivity) ltac:(lia))
    (BankRef.choose _ _ H 74560 491 98 324 ltac:(vm_compute;reflexivity) ltac:(lia))) as U.
   destruct X as [X|X];rewrite X in U;exact U. }
 pose proof (widen _ _ _ _ (CsrNormalData.source d st H)) as W.
 destruct (mux d st H 74574 820 348 64 74569 (node 74542) (wide CsrNormalData.src) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) Y
    (PhysicalPc.get _ _ H 74542 64 819 566 ltac:(vm_compute;auto)) W) as [_ S0].
 assert (Z:word st 74574=CsrNormalData.prior st).
 { change (rd d st 74574=value 64 (CsrNormalData.prior st)) in S0.
   rewrite (proj1 (typed _ _ H 820 348 74574 64 ltac:(vm_compute;auto))) in S0.
   unfold word. now rewrite S0. }
 rewrite Z. pose proof (proj1 (CsrNormalData.source d st H)) as B.
 rewrite bitSlice_alt by lia. unfold bitSlice'. replace (32-0) with 32 by lia. rewrite Z.pow_0_r,Z.div_1_r,(Z.mod_small _ _ B).

 reflexivity.

Qed.
Lemma reads init env s j : DutTrace.legal init env s (S j) -> j<>O ->
 let old:=fst(s j) in let st:=fst(s(S j)) in rv32 st ->
 word st 216475=word old 235494 -> (word old 235494=0x304 \/ word old 235494=0x104) ->
 CsrNormalPort.read_csr old=CsrNormalData.prior st.
Proof.
 intros L NZ old st W M D. destruct (Frame.at_edge _ _ _ _ L) as [p P].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 rewrite <- (common p st P ltac:(rewrite M;exact D)).
 pose proof (CsrNormalReadDut.bus d old H) as X.
 destruct D as [Y|Y]; rewrite Y in X; cbn [Z.eqb Pos.eqb] in X;rewrite ?Z.lor_0_l,?Z.lor_0_r in X;rewrite X.
 - symmetry. exact (CsrPathReadFamily.sample _ _ _ _ (CsrPathReadFamily.Stable (CsrPathReadBanks.Machine MIE)) L NZ W (eq_trans M Y) I).
 - unfold st. rewrite (CsrPathReadFamily.sample _ _ _ _ (CsrPathReadFamily.Changing CsrPathAliasRead.SIE) L NZ W (eq_trans M Y) I).
   pose proof (CsrPathMachine.data d old H 235486 848 845 ltac:(vm_compute;auto)) as U.
   assert (V:good d old 32 (node 235491) (word old 235491)) by exact (PhysicalPc.get _ _ H 235491 32 848 850 ltac:(vm_compute;auto)).
   exact (CsrWrite.same _ _ _ _ (CsrNormalData.wiring32 d old H 57209 8 916 _ _ (CsrNormalData.clear_bits _ _ _ _ _ _ U V)
     ltac:(vm_compute;reflexivity))).
Qed.
End PipelineZicsrPrior.
