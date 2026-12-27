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
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut HumaDutModeTrace HumaDutModeRef HumaDutModeEvent
  HumaDutFetchLine HumaDutNpcFetch HumaDutPriority HumaDutLdStep.
Import ModeDut ModeEvent.
From Huma Require Import HumaDutModeStep.
From Huma Require Import HumaDutModeNext HumaDutModeNextTrap HumaDutModeNextCause
  HumaDutModeNextFlush HumaDutIrqPolicy HumaDutIrqExact HumaDutNpcRob
  HumaDutChecker HumaDutNoWrite.
Module ModeNextPolicy.
Definition role old (i : nat) := if Nat.eqb i 0 then RobFlags.kind old 0 else 0.
Definition decoded old i x :=
  (role old i = 14 <-> x = 0x30200073) /\
  (role old i = 15 <-> x = 0x10200073).
Definition route old st i :=
  if CsrIrq.taken old then IrqExact.aligned old
  else if CsrIrq.synchronous old then ModeNextCause.checks old st
  else decoded old i (NoWrite.insn old i).
Lemma head d old i :
  observed d old -> EdgeRetire.rob_valid old i = 1 -> (i<8)%nat ->
  RobFlags.kind old 0 = 14 \/ RobFlags.kind old 0 = 15 -> i=0%nat.
Proof.
  intros H V N T. pose proof (ModeNextFlush.flush d old H i V T) as F.
  apply Z.eqb_eq in F. unfold EdgeRetire.rob_valid in V.
  rewrite (NpcRob.flush_mask _ _ H ltac:(lia)) in V.
  destruct i; [reflexivity|]. do 7 (destruct i; [discriminate V|]). lia.
Qed.
Lemma role_exact d old i :
  observed d old -> EdgeRetire.rob_valid old i = 1 -> (i<8)%nat ->
  (ModeNext.returns old i <-> decoded old i (FetchLine.instruction old i)).
Proof.
  intros H V N. unfold decoded,role,ModeNext.returns.
  destruct (Nat.eqb_spec i 0);[reflexivity|].
  assert (X : RobFlags.kind old 0 <> 14) by
    (intro U;apply n;exact (head d old i H V N (or_introl U))).
  assert (Y : RobFlags.kind old 0 <> 15) by
    (intro U;apply n;exact (head d old i H V N (or_intror U))).
  intuition congruence.
Qed.
Lemma ordinary old i x : x mod 128 <> 115 ->
  (i <> 0%nat \/ (RobFlags.kind old 0 <> 14 /\ RobFlags.kind old 0 <> 15)) ->
  decoded old i x.
Proof.
  intros X Y. assert (M : x <> 0x30200073) by (intros ->;apply X;reflexivity).
  assert (S : x <> 0x10200073) by (intros ->;apply X;reflexivity).
  unfold decoded,role. destruct (Nat.eqb_spec i 0);intuition congruence.
Qed.
Theorem exact start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  IrqPolicy.arbitration old st -> TrapAgreement.mismatch old = false ->
  (CsrIrq.taken old = false -> PhysicalChecker.matching old st i) ->
  (IrqPolicy.route old st i <-> route old st i).
Proof.
  intros L old st i E [U R] M Match.
  pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A. fold st in A.
  assert (C : CsrIrq.arbitration old st) by
    exact (conj (proj2 (IrqExact.presence_iff _ _ _ _ i L E) U) R).
  pose proof (ModeNext.exact _ _ _ _ L A C M) as T. fold old st i in T.
  rewrite T. unfold ModeNext.route,route,IrqPolicy.route.
  destruct (CsrIrq.taken old) eqn:I;[reflexivity|].
  destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
  destruct (CsrIrq.synchronous old) eqn:S.
  - symmetry. exact (ModeNextCause.exact d old st H).
  - pose proof (LdStep.irq d st H A) as Y. rewrite <- (proj1 C), I in Y.
    assert (Z0 : flag st 99521 = false) by (rewrite <- (proj2 C I);exact S).
    pose proof (NpcFetch.normal_fetch d st H A
      (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto) Y)
      (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto) Z0)) as V.
    assert (P : LoadDecode.accepted st = true).
    { unfold LoadDecode.accepted. rewrite Y. unfold flag. now rewrite V. }
    pose proof (Match eq_refl (or_intror P)) as X.
    change (NoWrite.insn old i = FetchLine.instruction old i) in X. rewrite X.
    destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [u F].
    exact (role_exact u old i F (proj2 (proj2 E)) (proj1 (Slots.on_trace _ _ _ _ L))).
Qed.
End ModeNextPolicy.
