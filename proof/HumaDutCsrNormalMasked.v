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
Module CsrNormalMasked.
Definition agree s k old st i c :=
  let prior := CsrNormalLink.agree s k old st i c in
  if terminal st i && CsrReadonly.write old (addr c) && enabled st (addr c)
  then (CsrNormalOrigin.correspondence s k old st i /\ CsrNormalBitMatch.consistent old st c)
     \/ prior else prior.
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
Lemma exact c :
  CsrReadonly.write old (addr c) = true -> enabled st (addr c) = true ->
  CsrNormalOrigin.correspondence s k old st i ->
  (CsrNormalPort.result old =
    CsrNormalRef.trim (addr c =? 0x141) (CsrNormalWrite.computed st c)
   <-> CsrNormalBitMatch.consistent old st c).
Proof.
  intros W E G.
  destruct (CsrNormalOrigin.issued _ _ _ _ L A C M _ W E G) as (F & I & D).
  destruct (CsrNormalHistory.trace _ _ _ _ _ L A W) as (_ & _ & _ & P & Q).
  destruct (CsrNormalImmediate.trace _ _ _ _ _ L A E) as [Y Z0].
  destruct (DutEdge.at_edge _ _ _ _ L) as [a [H _]].
  destruct (Frame.at_edge _ _ _ _ L) as [d T].
  apply (CsrNormalBitMatch.exact_write _ _ _ d T).
  - unfold old. rewrite <- (CsrNormalPort.edge _ _ _ _ (DutEdge.previous _ _ _ _ L)).
    exact (proj1 (PhysicalPc.get a old H 323818 32 198 9 ltac:(vm_compute;auto))).
  - unfold CsrNormalBuffer.op in P. rewrite F in P.
    exact (eq_trans P (eq_sym Y)).
  - unfold CsrNormalBuffer.src in Q. rewrite I in Q.
    unfold old,st,i. rewrite Q,Z0. fold st i in D |- *. unfold CsrNormalImmediate.source.
    destruct (4 <=? LoadHistory.funct3 (LoadFetch.raw st i));exact D.
Qed.
Lemma transfer c :
  agree s k old st i c -> CsrNormalLink.agree s k old st i c.
Proof.
  unfold agree.
  destruct (terminal st i && CsrReadonly.write old (addr c) && enabled st (addr c)) eqn:P;
    [|exact (fun X=>X)].
  intros [[G T]|D];[|exact D].
  unfold CsrNormalLink.agree. rewrite P. right.
  unfold CsrNormalExecute.agree. rewrite P. right.
  rewrite !andb_true_iff in P. destruct P as [[R W] E].
  unfold CsrNormalAligned.agree. rewrite R,W,E. right. exact (proj2 (exact c W E G) T).
Qed.
Theorem reduce n f : registered n = Some f ->
  requirement s k (env k) old st i n f -> transition st i f.
Proof.
  intros R U. apply (CsrNormalLink.reduce _ _ _ _ L A C M n f R).
  unfold CsrNormalLink.requirement,requirement in *. fold old st i.
  destruct (CsrNormalPins.lookup n) as [c|],(LdEnable.trap old);try exact U.
  intro X. exact (transfer c (U X)).
Qed.
Theorem bank_reduce n c : BankPins.lookup n = Some c ->
  bank s k old st i n c -> BankStep.agree old st i c.
Proof.
  intros B U. apply (CsrNormalLink.bank_reduce _ _ _ _ L A C M n c B).
  unfold bank,CsrNormalLink.bank in *. destruct (CsrNormalBank.shared n);[|exact U].
  exact (transfer c U).
Qed.
End Trace.
End CsrNormalMasked.
