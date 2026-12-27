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
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutLoadHistory HumaDutLoadFetch.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutLdEnable HumaDutInterrupt.
From Huma Require Import HumaDutGrant.
Module Transactions.
Definition drives_csr old st i :=
  terminal st i && (Grant.access old && flag old 235497).
Definition possible st i := LoadDecode.accepted st = true /\ ~ CsrRead.nonwrite (LoadFetch.raw st i).
Definition bank old st i :=
  CsrIrq.arbitration old st /\
  (possible st i -> CsrExact.compatible st) /\
  (drives_csr old st i = true -> CsrWrite.hold old) /\
  forall j f, registered j = Some f -> spec f <> pre f ->
    match BankPins.lookup j with
    | Some c => (possible st i \/ drives_csr old st i = true) -> BankStep.agree old st i c
    | None => transition st i f
    end.
Lemma classify st i : possible st i \/ BankRead.passive st i.
Proof.
  unfold possible,BankRead.passive,CsrRead.nonwrite,CsrRead.modifies_only.
  destruct (LoadDecode.accepted st); [|right;discriminate].
  destruct (in_dec Z.eq_dec (LoadHistory.key (LoadFetch.raw st i)) [4211;20595]) as [X|X].
  - left. split;[reflexivity|intros [N _];contradiction].
  - destruct (in_dec Z.eq_dec (LoadHistory.key (LoadFetch.raw st i)) [8307;12403;24691;28787]) as [M|M].
    + destruct (Z.eq_dec (bitSlice (LoadFetch.raw st i) 15 20) 0) as [Y|Y].
      * right. intro. split;auto.
      * left. split;[reflexivity|intros [_ F];apply Y;auto].
    + right. intro. split;[exact X|contradiction].
Qed.
Lemma bank_step start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> bank old st i -> CsrPrecise.contract old st i.
Proof.
  intros L old st i A (Arb & Missing & Hold & Changes).
  apply (BankStep.reduce _ _ _ _ i L A).
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H]. fold old in H.
  assert (W : drives_csr old st i = terminal st i && flag old 57254).
  { unfold drives_csr. now rewrite (BankRead.grant_value d old H),(Grant.grant d old H). }
  refine (conj Arb (conj _ (conj _ _))).
  - destruct (classify st i) as [P|P];[exact (Missing P)|].
    intros n a R S. pose proof (BankRead.quiet_fetch _ _ _ _ L A P) as Q. fold st in Q.
    destruct (LoadDecode.accepted st) eqn:Y.
    + exact (quiet_effect st (Q eq_refl)).
    + change (effect st = 0). unfold effect. now rewrite Y.
  - intro T. change (terminal st i = true) in T. rewrite W,T in Hold. destruct (flag old 57254) eqn:N.
    + exact (Hold eq_refl).
    + exact (proj1 (same_write d old H) (CsrReadonly.held old N)).
  - change (BankStep.updates old st i). intros n f R S. specialize (Changes n f R S).
    destruct (BankPins.lookup n) as [c|];[|exact Changes].
    destruct (classify st i) as [P|P];[exact (Changes (or_introl P))|].
    destruct (drives_csr old st i) eqn:D;[exact (Changes (or_intror eq_refl))|].
    unfold BankStep.agree,CsrReadonly.write. rewrite (BankRead.off st _ (BankRead.quiet_fetch _ _ _ _ L A P)).
    rewrite andb_assoc, <- W. exact I.
Qed.
Theorem interrupt start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  Interrupt.both old st -> forall n, BankRead.checked n -> passes st n.
Proof.
  intros L old st [D R] n N.
  apply (when_active _ _ _ _ n L ltac:(unfold BankRead.checked in N;lia)). intro A.
  refine (Grant.passive _ _ _ _ L (or_intror (or_introl _)) _ n N).
  - change (LdEnable.trap old = true). unfold LdEnable.trap. now rewrite D.
  - destruct (Frame.at_edge _ _ _ _ L) as [d H]. intro E.
    change (LoadDecode.accepted st = true) in E. unfold LoadDecode.accepted in E.
    rewrite (Interrupt.selected d st H A),R in E. discriminate E.
Qed.
End Transactions.
