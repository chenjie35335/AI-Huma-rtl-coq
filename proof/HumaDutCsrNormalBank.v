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
From Huma Require Import HumaDutCsrNormalData HumaDutCsrNormalPort HumaDutCsrNormalWrite
  HumaDutCsrNormalAligned HumaDutCsrNormalRef.
Module CsrNormalBank.
Definition shared n := Nat.eqb n 34 || Nat.eqb n 46 || Nat.eqb n 52 || Nat.eqb n 53.
Definition requirement old st i n c :=
  if shared n then CsrNormalAligned.agree old st i c else BankStep.agree old st i c.
Lemma shape n c : shared n = true -> BankPins.lookup n = Some c ->
  addr c <> 0x341 /\ addr c <> 0x141 /\ BankPins.result c = 323818 /\ operands c = operands csr34.
Proof.
  unfold shared. rewrite !orb_true_iff,!Nat.eqb_eq. intros [[[->| ->]| ->]| ->] E;
    inversion E;subst c;repeat split;discriminate.
Qed.
Theorem reduce start env snapshots k i n c :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  BankPins.lookup n = Some c -> requirement old st i n c -> BankStep.agree old st i c.
Proof.
  intros L old st B U. unfold requirement in U. destruct (shared n) eqn:X;[|exact U].
  destruct (shape _ _ X B) as (M & S & D & V).
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (CsrNormalPort.edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as Y. fold old in Y.
  unfold BankStep.agree,dut_value. rewrite D,V,Y,(CsrNormalData.plain d st H).
  unfold CsrNormalAligned.agree,CsrNormalWrite.computed in U.
  rewrite (proj2 (Z.eqb_neq _ _) M),(proj2 (Z.eqb_neq _ _) S) in U.
  destruct (terminal st i && CsrReadonly.write old (addr c)), (enabled st (addr c));try exact U.
  destruct U as [[A _]|U];[exact (CsrNormalAligned.common _ _ A)|exact U].
Qed.
End CsrNormalBank.
