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
From Huma Require Import HumaDutCsrNormalData HumaDutCsrNormalEpc HumaDutCsrNormalFinal
  HumaDutCsrNormalPins HumaDutCsrNormalRef.
Module CsrNormalWrite.
Import CsrNormalPins CsrNormalData CsrNormalEpc.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma epc39 : candidate st (operands csr39) = retain 2 (word st 232770) (modify st).
Proof.
  pose proof (plain d st H) as P. rewrite <- P.
  change ((if clears_i st then word st 73545 else
    if modifies st 24691 then word st 73571 else
    if writes_i st then word st 73596 else
    if modifies st 12403 then word st 73621 else
    if modifies st 8307 then word st 73646 else word st 73671) =
    retain 2 (word st 232770) (if clears_i st then word st 72602 else
      if modifies st 24691 then word st 72652 else if writes_i st then imm st else
      if modifies st 12403 then word st 72736 else if modifies st 8307 then word st 72787 else word st 215200)).
  assert (Q : located 846 804 232770 32) by (vm_compute;auto).
  destruct (clears_i st);[|].
  { exact (normal d st H 2 _ 72602 _ _ 820 346 73545 820 497 ltac:(lia) Q
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)). }
  destruct (modifies st 24691);[|].
  { exact (normal d st H 2 _ 72652 _ _ 820 347 73571 820 508 ltac:(lia) Q
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)). }
  destruct (writes_i st);[|].
  { exact (CsrNormalEpc.immediate d st H 2 _ _ _ 73596 431 446 ltac:(lia) Q ltac:(vm_compute;reflexivity)). }
  destruct (modifies st 12403);[|].
  { exact (normal d st H 2 _ 72736 _ _ 826 441 73621 826 571 ltac:(lia) Q
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)). }
  destruct (modifies st 8307);[|].
  { exact (normal d st H 2 _ 72787 _ _ 826 312 73646 826 443 ltac:(lia) Q
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)). }
  { exact (normal d st H 2 _ 215200 _ _ 826 228 73671 826 314 ltac:(lia) Q
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)). }
Qed.
Lemma epc47 : candidate st (operands csr47) = retain 1 (word st 232802) (modify st).
Proof.
  pose proof (plain d st H) as P. rewrite <- P.
  change ((if clears_i st then word st 72627 else
    if modifies st 24691 then word st 72677 else
    if writes_i st then word st 72712 else
    if modifies st 12403 then word st 72761 else
    if modifies st 8307 then word st 72812 else word st 72849) =
    retain 1 (word st 232802) (if clears_i st then word st 72602 else
      if modifies st 24691 then word st 72652 else if writes_i st then imm st else
      if modifies st 12403 then word st 72736 else if modifies st 8307 then word st 72787 else word st 215200)).
  assert (Q : located 846 836 232802 32) by (vm_compute;auto).
  destruct (clears_i st);[|].
  { exact (normal d st H 1 _ 72602 _ _ 820 346 72627 820 496 ltac:(lia) Q
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)). }
  destruct (modifies st 24691);[|].
  { exact (normal d st H 1 _ 72652 _ _ 820 347 72677 820 507 ltac:(lia) Q
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)). }
  destruct (writes_i st);[|].
  { exact (CsrNormalEpc.immediate d st H 1 _ _ _ 72712 431 445 ltac:(lia) Q ltac:(vm_compute;reflexivity)). }
  destruct (modifies st 12403);[|].
  { exact (normal d st H 1 _ 72736 _ _ 826 441 72761 826 570 ltac:(lia) Q
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)). }
  destruct (modifies st 8307);[|].
  { exact (normal d st H 1 _ 72787 _ _ 826 312 72812 826 442 ltac:(lia) Q
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)). }
  { exact (normal d st H 1 _ 215200 _ _ 826 228 72849 826 313 ltac:(lia) Q
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)). }
Qed.
Definition computed c :=
  if addr c =? 0x341 then retain 2 (word st (pre (cs c))) (modify st)
  else if addr c =? 0x141 then retain 1 (word st (pre (cs c))) (modify st)
  else modify st.
Lemma derive j c : CsrNormalPins.lookup j = Some c ->
  candidate st (operands c) = computed c.
Proof.
  repeat first [discriminate|destruct j].
  all: intro A;inversion A;subst c; first [exact epc39|exact epc47|exact (plain d st H)].
Qed.
End Circuit.
Definition agree old st i c :=
  let q := word st (pre (cs c)) in
  let a := addr c in
  let data := CsrNormalRef.trim (a =? 0x141) (computed st c) in
  if terminal st i && CsrReadonly.write old a then
    if enabled st a then word old 323818 = data else word old 323818 = q
  else if enabled st a then q = data else True.
Definition requirement pins old st i n f :=
  match CsrNormalPins.lookup n, LdEnable.trap old with
  | Some c, false => (possible st i \/ drives_csr old st i = true) -> agree old st i c
  | _, _ => CsrNormalFinal.requirement pins old st i n f
  end.
Lemma transfer d pins old st i n f :
  observed d st -> requirement pins old st i n f ->
  CsrNormalFinal.requirement pins old st i n f.
Proof.
  intros H U. unfold requirement in U. destruct (CsrNormalPins.lookup n) as [c|] eqn:R;[|exact U].
  destruct (LdEnable.trap old) eqn:T;[exact U|].
  assert (B: Nat.eqb n 33 = false /\ Nat.eqb n 37 = false /\ Nat.eqb n 38 = false).
  { repeat split;apply Nat.eqb_neq;intro N;subst n;discriminate. }
  destruct B as [X [Y Z0]].
  unfold CsrNormalFinal.requirement,CsrNormalMasks.requirement,CsrNormal.requirement.
  rewrite X,Y,Z0,T,R. change ((possible st i \/ drives_csr old st i = true) -> CsrNormal.agree old st i c).
  unfold CsrNormal.agree. rewrite (derive d st H n c R). exact U.
Qed.
Theorem reduce start env snapshots k n f :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let i := Slots.slot (env (S k)) in
  PhysicalGuard.active st -> CsrIrq.arbitration old st ->
  registered n = Some f -> requirement (env k) old st i n f -> transition st i f.
Proof.
  intros L old st i A C R U. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  exact (CsrNormalFinal.reduce _ _ _ _ n f L A C R (transfer d _ _ _ _ _ _ H U)).
Qed.
End CsrNormalWrite.
