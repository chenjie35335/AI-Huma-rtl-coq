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
From Huma Require Import HumaDutCsrNormalBuffer HumaDutCsrNormalHistory HumaDutCsrNormalImmediate
  HumaDutCsrNormalPort HumaDutCsrNormalData HumaDutCsrNormalEpc HumaDutCsrNormalWrite
  HumaDutCsrNormalAligned HumaDutCsrNormalBank HumaDutCsrNormalPins HumaDutCsrNormalRef HumaDutCsrNormalFinal.
Module CsrNormalExecute.
Import CsrNormalHistory CsrNormalImmediate CsrNormalPort CsrNormalBuffer.
(* Execution packet and retired instruction describe the same CSR operation.
   No address, command or data assumption is needed on the write buffer. *)
Definition issued ex st x :=
  func ex = LoadHistory.funct3 x /\
  flag ex 236698 = (4 <=? LoadHistory.funct3 x) /\
  (if 4 <=? LoadHistory.funct3 x then word ex 236687 = zimm x
   else word ex 236697 = CsrNormalData.arg st).
Definition linked ex old st i c :=
  let x := LoadFetch.raw st i in
  issued ex st x /\
  (command x <> 1 -> read_csr old = CsrNormalData.prior st) /\
  (addr c = 0x341 -> CsrNormalData.modify st =
    CsrNormalEpc.retain 2 (word st (pre (cs c))) (CsrNormalData.modify st)) /\
  (addr c = 0x141 -> CsrNormalData.modify st = CsrNormalRef.trim true
    (CsrNormalEpc.retain 1 (word st (pre (cs c))) (CsrNormalData.modify st))).
Definition agree ex old st i c :=
  if terminal st i && CsrReadonly.write old (addr c) && enabled st (addr c)
  then linked ex old st i c \/ CsrNormalAligned.agree old st i c
  else CsrNormalAligned.agree old st i c.
Section Trace.
Variables start:State.
Variables env:nat -> State.
Variables snapshots:nat -> IFF.
Variable k:nat.
Hypothesis L:DutTrace.legal start env snapshots (S k).
Let old := fst (snapshots k).
Let st := fst (snapshots (S k)).
Let i := Slots.slot (env (S k)).
Let ex := packet snapshots k.
Hypothesis A:PhysicalGuard.active st.
Lemma align c :
  CsrReadonly.write old (addr c) = true -> enabled st (addr c) = true ->
  linked ex old st i c -> CsrNormalAligned.aligned old st c.
Proof.
  intros W E ((F & I & D) & P & J).
  destruct (CsrNormalHistory.trace _ _ _ _ _ L A W) as (_ & _ & _ & M & R).
  destruct (CsrNormalImmediate.trace _ _ _ _ _ L A E) as [U V].
  fold old ex in M,R. fold st i in U,V.
  split;[|exact J]. unfold CsrNormalAligned.operands_match.
  rewrite M,R,U,V. unfold op,command,src,source. rewrite F,I.
  split;[reflexivity|]. split;[|exact P].
  destruct (4 <=? LoadHistory.funct3 (LoadFetch.raw st i));exact D.
Qed.
Lemma transfer c : agree ex old st i c -> CsrNormalAligned.agree old st i c.
Proof.
  unfold agree. destruct (terminal st i && CsrReadonly.write old (addr c) && enabled st (addr c)) eqn:J;
    [|exact (fun X=>X)].
  intros [X|X];[|exact X]. apply andb_true_iff in J as [Y E].
  unfold CsrNormalAligned.agree. rewrite Y,E. left.
  exact (align _ (proj2 (proj1 (andb_true_iff _ _) Y)) E X).
Qed.
End Trace.
Definition requirement ex pins old st i n f :=
  match CsrNormalPins.lookup n, LdEnable.trap old with
  | Some c, false => (possible st i \/ drives_csr old st i = true) -> agree ex old st i c
  | _, _ => CsrNormalFinal.requirement pins old st i n f
  end.
Definition bank ex old st i n c :=
  if CsrNormalBank.shared n then agree ex old st i c else BankStep.agree old st i c.
Theorem reduce start env snapshots k n f :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let i := Slots.slot (env (S k)) in
  PhysicalGuard.active st -> CsrIrq.arbitration old st ->
  registered n = Some f -> requirement (packet snapshots k) (env k) old st i n f -> transition st i f.
Proof.
  intros L old st i A C R U. apply (CsrNormalAligned.reduce _ _ _ _ n f L A C R).
  unfold CsrNormalAligned.requirement,requirement in *. fold old st i.
  destruct (CsrNormalPins.lookup n) as [c|],(LdEnable.trap old);try exact U.
  intro X. exact (transfer _ _ _ _ L A c (U X)).
Qed.
Theorem bank_reduce start env snapshots k n c :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let i := Slots.slot (env (S k)) in
  PhysicalGuard.active st -> BankPins.lookup n = Some c ->
  bank (packet snapshots k) old st i n c -> BankStep.agree old st i c.
Proof.
  intros L old st i A B U. apply (CsrNormalBank.reduce _ _ _ _ i n c L B).
  unfold bank,CsrNormalBank.requirement in *. destruct (CsrNormalBank.shared n);[|exact U].
  exact (transfer _ _ _ _ L A c U).
Qed.
End CsrNormalExecute.
