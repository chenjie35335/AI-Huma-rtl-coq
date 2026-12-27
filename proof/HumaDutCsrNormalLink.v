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
Module CsrNormalLink.
Definition linked s k old st i c :=
  let x := LoadFetch.raw st i in
  CsrNormalOrigin.correspondence s k old st i /\
  (CsrNormalImmediate.command x <> 1 -> CsrNormalPort.read_csr old = CsrNormalData.prior st) /\
  (addr c = 0x341 -> CsrNormalData.modify st =
    CsrNormalEpc.retain 2 (word st (pre (cs c))) (CsrNormalData.modify st)) /\
  (addr c = 0x141 -> CsrNormalData.modify st = CsrNormalRef.trim true
    (CsrNormalEpc.retain 1 (word st (pre (cs c))) (CsrNormalData.modify st))).
Definition agree s k old st i c :=
  let prior := CsrNormalExecute.agree (CsrNormalHistory.packet s k) old st i c in
  if terminal st i && CsrReadonly.write old (addr c) && enabled st (addr c)
  then linked s k old st i c \/ prior else prior.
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
  agree s k old st i c ->
  CsrNormalExecute.agree (CsrNormalHistory.packet s k) old st i c.
Proof.
  unfold agree.
  destruct (terminal st i && CsrReadonly.write old (addr c) && enabled st (addr c)) eqn:P;
    [|exact (fun X=>X)].
  intros [[G T]|D];[|exact D].
  unfold CsrNormalExecute.agree. rewrite P. left. split;[|exact T].
  rewrite !andb_true_iff in P. destruct P as [[_ X] Y].
  exact (CsrNormalOrigin.issued _ _ _ _ L A C M _ X Y G).
Qed.
Theorem reduce n f : registered n = Some f ->
  requirement s k (env k) old st i n f -> transition st i f.
Proof.
  intros R U. apply (CsrNormalExecute.reduce _ _ _ _ n f L A C R).
  unfold CsrNormalExecute.requirement,requirement in *. fold old st i.
  destruct (CsrNormalPins.lookup n) as [c|],(LdEnable.trap old);try exact U.
  intro X. exact (transfer c (U X)).
Qed.
Theorem bank_reduce n c : BankPins.lookup n = Some c ->
  bank s k old st i n c -> BankStep.agree old st i c.
Proof.
  intros B U. apply (CsrNormalExecute.bank_reduce _ _ _ _ n c L A B).
  unfold bank,CsrNormalExecute.bank in *. destruct (CsrNormalBank.shared n);[|exact U].
  exact (transfer c U).
Qed.
End Trace.
End CsrNormalLink.
