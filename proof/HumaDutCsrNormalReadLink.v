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
From Huma Require Import HumaDutCsrNormalOrigin HumaDutCsrNormalIssue HumaDutCsrNormalExecute
  HumaDutCsrNormalImmediate HumaDutCsrNormalPort HumaDutCsrNormalData HumaDutCsrNormalEpc
  HumaDutCsrNormalHistory HumaDutCsrNormalPins HumaDutCsrNormalRef HumaDutCsrNormalFinal
  HumaDutCsrNormalBank HumaDutChecker.
From Huma Require Import HumaDutCsrNormalLink HumaDutCsrNormalAligned HumaDutCsrNormalBitMatch
  HumaDutCsrNormalWrite HumaDutCsrNormalBuffer.
From Huma Require Import HumaDutCsrNormalMasked HumaDutCsrNormalReadBits
  HumaDutCsrNormalReadResult HumaDutCsrNormalRead.
Module CsrNormalReadLink.
Definition agree s k old st i c :=
  let prior := CsrNormalMasked.agree s k old st i c in
  if terminal st i && CsrReadonly.write old (addr c) && enabled st (addr c)
  then (CsrNormalOrigin.correspondence s k old st i /\
        (CsrNormalAligned.mode st <> 1 -> CsrNormalReadResult.rv32 st) /\
        CsrNormalReadBits.fits st c) \/ prior else prior.
Definition requirement s k pins old st i n f :=
  match CsrNormalPins.lookup n, LdEnable.trap old with
  | Some c, false => (possible st i \/ drives_csr old st i = true) -> agree s k old st i c
  | _, _ => CsrNormalFinal.requirement pins old st i n f
  end.
Definition bank s k old st i n c :=
  if CsrNormalBank.shared n then agree s k old st i c else BankStep.agree old st i c.
Section Trace.
Variables start:State.
Variables env:nat -> State.
Variables s:nat -> IFF.
Variable k:nat.
Hypothesis L:DutTrace.legal start env s (S k).
Let old := fst (s k).
Let st := fst (s (S k)).
Let i := Slots.slot (env (S k)).
Hypothesis A:PhysicalGuard.active st.
Hypothesis C:CsrIrq.arbitration old st.
Hypothesis M:CsrIrq.taken old = false -> PhysicalChecker.matching old st i.
Lemma transfer c :
  CsrNormalRead.shared c -> agree s k old st i c -> CsrNormalMasked.agree s k old st i c.
Proof.
  intro S. unfold agree.
  destruct (terminal st i && CsrReadonly.write old (addr c) && enabled st (addr c)) eqn:P;
    [|exact (fun X=>X)].
  intros [[G [R T]]|D];[|exact D].
  unfold CsrNormalMasked.agree. rewrite P. left. split;[exact G|].
  rewrite !andb_true_iff in P. destruct P as [[_ W] E].
  destruct (Z.eq_dec (CsrNormalAligned.mode st) 1) as [Y|Y].
  - destruct (DutEdge.at_edge _ _ _ _ L) as [a [H U]].
    pose proof (CsrNormalRead.dut a old st H U c S W) as Q. destruct T as (F & I & _).
    unfold CsrNormalBitMatch.consistent,CsrNormalBitMatch.low_bits,CsrNormalBitMatch.read_bits.
    rewrite <-Q. split;[exact (conj F I)|]. rewrite Y. intros j J D. discriminate D.
  - exact (CsrNormalReadBits.sufficient _ _ _ _ c L S W E (R Y) T).
Qed.
Theorem reduce n f : registered n = Some f ->
  requirement s k (env k) old st i n f -> transition st i f.
Proof.
  intros R U. apply (CsrNormalMasked.reduce _ _ _ _ L A C M n f R).
  unfold CsrNormalMasked.requirement,requirement in *. fold old st i.
  destruct (CsrNormalPins.lookup n) as [c|] eqn:B,(LdEnable.trap old);try exact U.
  intro X. exact (transfer c (CsrNormalRead.normal n c B) (U X)).
Qed.
Theorem bank_reduce n c : BankPins.lookup n = Some c ->
  bank s k old st i n c -> BankStep.agree old st i c.
Proof.
  intros B U. apply (CsrNormalMasked.bank_reduce _ _ _ _ L A C M n c B).
  unfold bank,CsrNormalMasked.bank in *. destruct (CsrNormalBank.shared n) eqn:D;[|exact U].
  exact (transfer c (CsrNormalRead.bank n c D B) U).
Qed.
End Trace.
End CsrNormalReadLink.
