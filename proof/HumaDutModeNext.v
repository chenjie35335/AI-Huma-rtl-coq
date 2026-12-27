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
From Huma Require Import HumaDutModePolicy HumaDutModeNextLegal HumaDutModeNextFlush
  HumaDutModeNextTrap HumaDutIrqPolicy.
Module ModeNext.
Definition returns old i :=
  let x := FetchLine.instruction old i in
  (RobFlags.kind old 0 = 14 <-> x = 0x30200073) /\
  (RobFlags.kind old 0 = 15 <-> x = 0x10200073).
Definition route old st i :=
  if CsrIrq.taken old then IrqPolicy.route old st i
  else if CsrIrq.synchronous old then ModeNextTrap.aligned old st
  else returns old i.
Lemma match_kind kind tag x op (enabled flush:bool) :
  (kind = tag -> flush = true) -> (x = op -> enabled = true) ->
  (flush && (kind =? tag) = ((op =? x) && enabled) <-> (kind = tag <-> x = op)).
Proof.
  intros F E. rewrite Bool.eq_iff_eq_true, !andb_true_iff, !Z.eqb_eq.
  assert (L : op=x <-> x=op) by (split;auto). rewrite L. tauto.
Qed.
Theorem normal start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> CsrIrq.arbitration old st ->
  CsrIrq.taken old = false -> CsrIrq.synchronous old = false ->
  (ModePolicy.route old st i <-> returns old i).
Proof.
  intros L old st i A [D S] I Q.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [u O].
  fold old in O. fold st in H.
  pose proof (LdStep.irq d st H A) as T. rewrite <- D,I in T.
  pose proof (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto) T) as Y.
  assert (Z0 : flag st 99521 = false) by (rewrite <- (S I);exact Q).
  pose proof (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto) Z0) as Z1.
  pose proof (NpcFetch.normal_fetch d st H A Y Z1) as OK.
  pose proof (LoadFetch.fetch _ _ _ _ L A) as W. fold st i in W.
  assert (Acc : LoadDecode.accepted st = true).
  { unfold LoadDecode.accepted. rewrite T. unfold flag. now rewrite OK. }
  rewrite Acc in W.
  pose proof (FetchLine.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))) as X.
  fold st old in X. rewrite X in W.
  destruct (ModePolicy.privilege _ _ H) as [M R].
  destruct (ModeTrace.captured _ _ _ _ L) as [P [_ B]]. fold st old in P,B. rewrite P in M. rewrite P,B in R.
  assert (V : EdgeRetire.rob_valid old i = 1) by
    exact (proj2 (proj2 (proj1 (EdgeRetire.active_iff _ _ _ _ L) A))).
  unfold ModePolicy.route. rewrite I,Q.
  unfold returns,mret,sret. cbv zeta.
  rewrite !match_kind; [tauto| | | | ].
  - intro U. exact (ModeNextFlush.flush u old O i V (or_intror U)).
  - intro U. pose proof (ModeNextLegal.legal d st H false A Y Z1 (eq_trans W U)) as G.
    change (flag st 73420 = false) in G. rewrite R in G. unfold ModePolicy.denied,ModePolicy.tsr. now rewrite G.
  - intro U. exact (ModeNextFlush.flush u old O i V (or_introl U)).
  - intro U. pose proof (ModeNextLegal.legal d st H true A Y Z1 (eq_trans W U)) as G.
    change (negb (flag st 74209) = false) in G. rewrite M in G. now apply negb_false_iff in G.
Qed.
Theorem exact start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> CsrIrq.arbitration old st ->
  TrapAgreement.mismatch old = false ->
  (IrqPolicy.route old st i <-> route old st i).
Proof.
  intros L old st i A C N. unfold route,IrqPolicy.route.
  destruct (CsrIrq.taken old) eqn:T; [reflexivity|].
  destruct (CsrIrq.synchronous old) eqn:S.
  - exact (ModeNextTrap.exact _ _ _ _ i L T S N).
  - exact (normal _ _ _ _ L A C T S).
Qed.
End ModeNext.
