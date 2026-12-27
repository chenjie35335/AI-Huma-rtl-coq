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
From Huma Require Import HumaDutCsrNormalData HumaDutCsrNormalEpc HumaDutCsrNormalPort
  HumaDutCsrNormalWrite HumaDutCsrNormalFinal HumaDutCsrNormalPins HumaDutCsrNormalRef.
Module CsrNormalAligned.
Import CsrNormalPins CsrNormalData CsrNormalPort.
Definition mode st :=
  if clears_i st then 3 else if modifies st 24691 then 2 else
  if writes_i st then 1 else if modifies st 12403 then 3 else
  if modifies st 8307 then 2 else 1.
Definition selected st :=
  if clears_i st || modifies st 24691 || writes_i st then imm st else arg st.
Definition operands_match old st :=
  ctrl old = mode st /\ operand old = selected st /\
  (mode st <> 1 -> read_csr old = prior st).
Lemma common old st :
  operands_match old st -> CsrNormalPort.result old = modify st.
Proof.
  intros (M & V & R). unfold CsrNormalPort.result. rewrite M,V.
  unfold mode,selected,modify in *. destruct (clears_i st);
    [rewrite R by discriminate;apply Z.land_comm|].
  destruct (modifies st 24691);[rewrite R by discriminate;apply Z.lor_comm|].
  destruct (writes_i st);[reflexivity|].
  destruct (modifies st 12403);[rewrite R by discriminate;apply Z.land_comm|].
  destruct (modifies st 8307);[rewrite R by discriminate;apply Z.lor_comm|reflexivity].
Qed.
Definition aligned old st c :=
  operands_match old st /\
  (addr c = 0x341 -> modify st = CsrNormalEpc.retain 2 (word st (pre (cs c))) (modify st)) /\
  (addr c = 0x141 -> modify st = CsrNormalRef.trim true
    (CsrNormalEpc.retain 1 (word st (pre (cs c))) (modify st))).
Lemma aligned_write old st c : aligned old st c -> CsrNormalPort.result old =
  CsrNormalRef.trim (addr c =? 0x141) (CsrNormalWrite.computed st c).
Proof.
  intros (A & M & S). rewrite (common _ _ A). unfold CsrNormalWrite.computed.
  destruct (Z.eqb_spec (addr c) 0x341) as [E|E].
  - rewrite E. exact (M E).
  - destruct (Z.eqb_spec (addr c) 0x141) as [Q|Q];[exact (S Q)|reflexivity].
Qed.
Definition agree old st i c :=
  let q := word st (pre (cs c)) in
  let a := addr c in
  let data := CsrNormalRef.trim (a =? 0x141) (CsrNormalWrite.computed st c) in
  if terminal st i && CsrReadonly.write old a then
    if enabled st a then aligned old st c \/ CsrNormalPort.result old = data
    else CsrNormalPort.result old = q
  else if enabled st a then q = data else True.
Definition requirement pins old st i n f :=
  match CsrNormalPins.lookup n, LdEnable.trap old with
  | Some c, false => (possible st i \/ drives_csr old st i = true) -> agree old st i c
  | _, _ => CsrNormalFinal.requirement pins old st i n f
  end.
Lemma transfer pins old st i n f : word old 323818 = CsrNormalPort.result old ->
  requirement pins old st i n f -> CsrNormalWrite.requirement pins old st i n f.
Proof.
  intros Y U. unfold requirement,CsrNormalWrite.requirement in *.
  destruct (CsrNormalPins.lookup n) as [c|], (LdEnable.trap old);try exact U.
  intro X. specialize (U X). unfold agree,CsrNormalWrite.agree in *. rewrite Y.
  destruct (terminal st i && CsrReadonly.write old (addr c)), (enabled st (addr c));try exact U.
  destruct U as [U|U];[exact (aligned_write old st c U)|exact U].
Qed.
Theorem reduce start env snapshots k n f :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let i := Slots.slot (env (S k)) in
  PhysicalGuard.active st -> CsrIrq.arbitration old st ->
  registered n = Some f -> requirement (env k) old st i n f -> transition st i f.
Proof.
  intros L old st i A C R U.
  pose proof (CsrNormalPort.edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as Y.
  exact (CsrNormalWrite.reduce _ _ _ _ n f L A C R (transfer _ _ _ _ _ _ Y U)).
Qed.
End CsrNormalAligned.
