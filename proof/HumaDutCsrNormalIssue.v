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
  HumaDutCsrNormalRequest HumaDutCsrNormalSlotMux HumaDutCsrNormalSlotFields
  HumaDutCsrNormalSlotGate HumaDutCsrNormalSlotHistory.
Module CsrNormalIssue.
Import CsrNormalSlotMux CsrNormalSlotFields CsrNormalSlotHistory.
Definition handshake st := flag st 52775 && (incoming st 0 5 =? 6).
Definition rob st := incoming st 19 7.
Definition phase st := incoming st 5 1.
Definition cmd st := incoming st 114 3.
Definition immediate st := incoming st 118 1 =? 1.
Definition imm st := incoming st 75 32.
Definition operand st := word st 333944.
Definition address st := incoming st 26 12.
Lemma accepted d st : observed d st -> load st = handshake st.
Proof.
  intro H.
  assert (X:PhysicalGuard.read d st 52776 (incoming st 0 5 =? 6)).
  { pose proof (good_tap _ _ H 5 (Tap 16304 165 (Some 0) 395 28)
      ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [B V].
    change (pick st 5 (Tap 16304 165 (Some 0) 395 28)) with (incoming st 0 5) in V,B.
    apply (compute _ _ H 52776 1 402 353
      (VExprBinOp VBinShr (RV.lit 32 64)
        (VExprBinOp VBinMul (tap_expr 5 (Tap 16304 165 (Some 0) 395 28)) (RV.lit 32 1))) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite V.
    set (n:= Z.to_nat (incoming st 0 5)). assert (A:incoming st 0 5=Z.of_nat n) by (unfold n;lia).
    assert (N:(n<32)%nat) by lia. rewrite A. clear A. unfold n in N. fold n in N.
    do 32 (destruct n;[reflexivity|]). lia. }
  exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H 52777 509 441 52775 52776 _ _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 52775 507 242 ltac:(vm_compute;auto)) X)).
Qed.
Theorem trace start env snapshots k a :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let ex := CsrNormalHistory.packet snapshots k in let src := source snapshots k in
  PhysicalGuard.active st -> CsrReadonly.write old a = true ->
  (cycle snapshots k < CsrNormalHistory.last snapshots k < k)%nat /\
  handshake src = true /\ address src = a /\
  word ex 236694 = rob src /\ word ex 236693 = phase src /\
  CsrNormalPort.ctrl old = bitSlice (cmd src) 0 2 /\
  CsrNormalPort.operand old = (if immediate src then imm src else operand src).
Proof.
  intros L old st ex src A W.
  destruct (CsrNormalSlotHistory.trace _ _ _ _ _ L A W) as (T & V & Y & F & I & M & R & B & P & _).
  destruct (CsrNormalHistory.trace _ _ _ _ _ L A W) as (_ & _ & _ & C & D).
  assert (K:DutTrace.legal start env snapshots (cycle snapshots k)).
  { destruct L as (m & ins & outs & rows & G & U & O & Z0 & E & Z1 & Q).
    exists m,ins,outs,rows. refine (conj G (conj U (conj O (conj Z0 (conj E (conj Z1 _)))))).
    intros j J;apply Q;lia. }
  destruct (Frame.at_edge _ _ _ _ K) as [d H].
  refine (conj T (conj _ (conj Y (conj B (conj P _))))).
  - rewrite <- (accepted d src H). exact V.
  - unfold CsrNormalBuffer.op,CsrNormalBuffer.func,CsrNormalBuffer.src,flag in C,D.
    rewrite F in C. rewrite I,M,R in D. exact (conj C D).
Qed.
End CsrNormalIssue.
