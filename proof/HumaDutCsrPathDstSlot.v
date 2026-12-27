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
From Huma Require Import HumaDutCsrNormalBuffer HumaDutCsrNormalPort HumaDutCsrNormalHistory
  HumaDutCsrNormalRequest HumaDutInput HumaDutCsrNormalSlotMux HumaDutCsrNormalSlotFields
  HumaDutCsrNormalSlotGate.
From Huma Require Import HumaDutArbBus HumaDutStqWrite HumaDutStqDataReg HumaDutCsrNormalSlotHistory.
Module CsrPathDstSlot.
Import ArbBus CsrNormalSlotMux CsrNormalSlotFields CsrNormalSlotGate CsrNormalSlotHistory StqWrite.
Lemma data d st a ex :
 observed d st -> observed a st -> DutEdge.updates a st ex -> PhysicalGuard.read d st 2 true ->
 word ex 236676=(if load st then incoming st 126 1 else word st 236676) /\
 word ex 236677=(if load st then incoming st 158 7 else word st 236677).
Proof.
 intros H J U R. split.
 - apply (CsrNormalSlotFields.selected _ _ _ _ H J U R 236676 1 109 704);
    [vm_compute;reflexivity|lia|lia|lia|lia|vm_compute;reflexivity|].
   cbv [fresh val width pin sub]. repeat (rewrite cut_split by lia;match goal with |-context[?i <? ?j] => let b:=eval vm_compute in (i<?j) in change (i<?j) with b; cbn beta iota end).
   change (cut (cut (word st 16304) 125 3) 1 1=incoming st 126 1). apply StqDataReg.nested;lia.
 - apply (CsrNormalSlotFields.selected _ _ _ _ H J U R 236677 7 184 705);
    [vm_compute;reflexivity|lia|lia|lia|lia|vm_compute;reflexivity|].
   cbv [fresh val width pin sub]. repeat (rewrite cut_split by lia;match goal with |-context[?i <? ?j] => let b:=eval vm_compute in (i<?j) in change (i<?j) with b; cbn beta iota end).
   change (cut (cut (word st 16304) 158 7) 0 7=incoming st 158 7). apply StqDataReg.nested;lia.
Qed.
Lemma past start env s k :
 DutTrace.legal start env s k -> k<>O ->
 let ex:=fst(s k) in let src:=fst(s(last_load s k)) in
 occupied ex=true -> word ex 236676=incoming src 126 1 /\ word ex 236677=incoming src 158 7.
Proof.
 induction k as [|j IH];[intros L X;contradiction|].
 intros L _ ex src V.
 destruct (step _ _ _ _ L) as (d & a & b & H & J & U & R & N).
 destruct (CsrNormalSlotGate.next d _ H a ex b J U R V) as (E & O & X & Y). subst b.
 destruct (data _ _ _ _ H J U R) as [P Q].
 unfold src. cbn [last_load]. unfold ex. rewrite P,Q.
 destruct (load (fst(s j))) eqn:W;[split;reflexivity|].
 destruct O as [O|O];[discriminate O|].
 exact (IH (DutEdge.previous _ _ _ _ L) (N eq_refl) O).
Qed.
End CsrPathDstSlot.
