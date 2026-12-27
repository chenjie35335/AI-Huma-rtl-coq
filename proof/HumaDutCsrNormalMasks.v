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
From Huma Require Import HumaDutSeip HumaDutIrqCapture HumaDutIrqPack HumaDutIrqBits HumaDutWbBase.
From Huma Require Import HumaDutCsrNormalInject HumaDutCsrNormalAlias HumaDutCsrNormalStep.
Module CsrNormalMasks.
Import CsrNormalInject CsrNormalAlias.
Definition changed pins old :=
  flag pins 6 && xorb (flag pins 5) (Z.testbit (word old 235487) 9).
Definition active37 pins old st i :=
  (terminal st i && (CsrNormalInject.writes old 0x344 0x144 || changed pins old))
    || enabled st 0x344 || enabled st 0x144.
Definition active38 old st i :=
  (terminal st i && CsrNormalInject.writes old 0x304 0x104)
    || enabled st 0x304 || enabled st 0x104.
Definition expect37 pins old st i :=
  if terminal st i then mip pins old else Z.land (word old 235487) 0x222.
Definition expect38 old st i :=
  if terminal st i then mie old else word old 235486.
Definition check37 pins old st i :=
  active37 pins old st i = true -> expect37 pins old st i = value37 st.
Definition check38 old st i :=
  active38 old st i = true -> expect38 old st i = value38 st.
Lemma unchanged pins old :
  CsrNormalInject.writes old 0x344 0x144 = false ->
  changed pins old = false -> mip pins old = Z.land (word old 235487) 0x222.
Proof.
  intros D E. unfold mip,raw. rewrite D. rewrite <- (IrqBits.smask 32 _ (or_intror eq_refl)).
  assert (N : (if flag pins 6 then flag pins 5 else Z.testbit (word old 235487) 9)
                = Z.testbit (word old 235487) 9).
  { unfold changed in E. destruct (flag pins 6),(flag pins 5),(Z.testbit (word old 235487) 9);
      first [reflexivity|discriminate E]. }
  rewrite N. reflexivity.
Qed.
Lemma resolve37 pins old st i :
  word st 232774 = Z.land (word old 235487) 0x222 ->
  check37 pins old st i -> expect37 pins old st i = value37 st.
Proof.
  intros R X. destruct (active37 pins old st i) eqn:U;[exact (X U)|].
  unfold active37 in U. rewrite !orb_false_iff in U. destruct U as [[T M] S].
  unfold expect37,value37. rewrite M,S,R.
  destruct (terminal st i) eqn:Z0;[|reflexivity].
  change (CsrNormalInject.writes old 0x344 0x144 || changed pins old = false) in T.
  apply orb_false_iff in T. exact (unchanged _ _ (proj1 T) (proj2 T)).
Qed.
Lemma resolve38 old st i :
  word st 232773 = word old 235486 ->
  check38 old st i -> expect38 old st i = value38 st.
Proof.
  intros R X. destruct (active38 old st i) eqn:U;[exact (X U)|].
  unfold active38 in U. rewrite !orb_false_iff in U. destruct U as [[T M] S].
  unfold expect38,value38. rewrite M,S,R.
  destruct (terminal st i);[|reflexivity].
  change (CsrNormalInject.writes old 0x304 0x104 = false) in T.
  unfold mie. now rewrite T.
Qed.
Theorem transitions start env snapshots k :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let i := Slots.slot (env (S k)) in
  PhysicalGuard.active st ->
  (check37 (env k) old st i -> transition st i bank37) /\
  (check38 old st i -> transition st i bank38).
Proof.
  intros L old st i A.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
  destruct (IrqSample.captured _ _ _ _ L) as (R & _ & Y & _). fold old st in R,Y.
  split.
  - intro C. apply (BankStep.transfer d st i _ 37 H pin37 eq_refl).
    change (DutTrace.signal st 100545 32 (if terminal st i then word st 232787 else word st 232774)).
    pose proof (captured37 _ _ _ _ L) as B. fold old st in B. rewrite B,R.
    change (DutTrace.signal st 100545 32 (expect37 (env k) old st i)).
    rewrite (resolve37 _ _ _ _ R C). exact (reference37 d st H A).
  - intro C. apply (BankStep.transfer d st i _ 38 H pin38 eq_refl).
    change (DutTrace.signal st 100508 32 (if terminal st i then word st 232786 else word st 232773)).
    rewrite (captured38 p old P st V),Y.
    change (DutTrace.signal st 100508 32 (expect38 old st i)).
    rewrite (resolve38 _ _ _ Y C). exact (reference38 d st H A).
Qed.
Definition requirement pins old st i n f :=
  if Nat.eqb n 37 then check37 pins old st i else
  if Nat.eqb n 38 then check38 old st i else
  if LdEnable.trap old then transition st i f else CsrNormal.requirement old st i n f.
Theorem reduce start env snapshots k n f :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let i := Slots.slot (env (S k)) in
  PhysicalGuard.active st -> CsrIrq.arbitration old st ->
  registered n = Some f -> requirement (env k) old st i n f -> transition st i f.
Proof.
  intros L old st i A C R U. unfold requirement in U.
  destruct (Nat.eqb_spec n 37) as [->|D].
  - change (Some bank37 = Some f) in R. inversion R;subst f.
    exact (proj1 (transitions _ _ _ _ L A) U).
  - destruct (Nat.eqb_spec n 38) as [->|E].
    + change (Some bank38 = Some f) in R. inversion R;subst f.
      exact (proj2 (transitions _ _ _ _ L A) U).
    + destruct (LdEnable.trap old) eqn:T;[exact U|].
      exact (CsrNormal.reduce _ _ _ _ n f L A C T R U).
Qed.
End CsrNormalMasks.
