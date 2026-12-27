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
From Huma Require Import HumaDutGrant HumaDutSqNormal HumaDutSeqTotal HumaDutUpstream
  HumaDutChecker HumaDutPriority HumaDutLdStep HumaDutRobWrite HumaDutWalkTrace
  HumaDutFence HumaDutSafety.
From Huma Require Import HumaDutIrqFront HumaDutFetchValid HumaDutTransactions
  HumaDutWalkBank0 HumaDutWalkBank1 HumaDutWalkBank2 HumaDutReadTrace HumaDutTrapEffects.
From Huma Require Import HumaDutRetirement HumaDutModeStep HumaDutModePolicy HumaDutNoWrite HumaDutRedirectStep HumaDutDirectTrap HumaDutIrqPolicy.
From Huma Require Import HumaDutPc HumaDutModeRef HumaDutModeEvent HumaDutModeDut
  HumaDutIrqTarget HumaDutIrqVector HumaDutIrqExact HumaDutIrqSources HumaDutWbBase.
From Huma Require Import HumaDutCsrCause.
From Huma Require Import HumaDutCauseRef HumaDutCauseStep HumaDutCauseRequest.
Module IrqEpc.
Import TrapLogic.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma dut39 next : DutEdge.updates d st next -> CsrIrq.taken st = true ->
  word next 232783 = (if flag st 57020 then word st 130106 else word next 232770).
Proof.
  intros U T. destruct (CsrCause.controls d st H T) as [D S].
  pose proof (PhysicalPc.get _ _ H 235484 32 848 843 ltac:(vm_compute;auto)) as Q.
  pose proof (LoadLogic.mux d st H 323793 346 68 32 57020 (node 130106) (node 235484) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto)) (PhysicalPc.get _ _ H 130106 32 267 631 ltac:(vm_compute;auto)) Q) as Y.
  pose proof (CsrReadonly.select d st H 57267 936 833 ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (gate_and d st H 57268 306 233 57254 57267 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 57254 302 524 ltac:(vm_compute;auto)) A) as G.
  rewrite D in G.
  pose proof (LoadLogic.mux d st H 323792 348 243 32 57268 (node 57322) (node 323793) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) G (PhysicalPc.get _ _ H 57322 32 322 711 ltac:(vm_compute;auto)) Y) as M.
  rewrite (CsrReadonly.sample d st H next 232770 32 235484 846 804 848 843 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q),
    (CsrReadonly.sample d st H next 232783 32 323792 846 817 348 243 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M).
  reflexivity.
Qed.
Lemma dut47 next : DutEdge.updates d st next -> CsrIrq.taken st = true ->
  word next 232796 = (if negb (flag st 57020) then word st 130106 else word next 232802).
Proof.
  intros U T. destruct (CsrCause.controls d st H T) as [D S].
  pose proof (PhysicalPc.get _ _ H 235476 32 848 835 ltac:(vm_compute;auto)) as Q.
  pose proof (LoadLogic.mux d st H 323577 352 197 32 57099 (node 130106) (node 235476) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S (PhysicalPc.get _ _ H 130106 32 267 631 ltac:(vm_compute;auto)) Q) as Y.
  pose proof (CsrReadonly.select d st H 57286 945 321 ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (gate_and d st H 57287 306 242 57254 57286 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 57254 302 524 ltac:(vm_compute;auto)) A) as G.
  rewrite D in G.
  pose proof (LoadLogic.mux d st H 323576 355 272 32 57287 (node 57403) (node 323577) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) G (PhysicalPc.get _ _ H 57403 32 322 717 ltac:(vm_compute;auto)) Y) as M.
  rewrite (CsrReadonly.sample d st H next 232802 32 235476 846 836 848 835 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q),
    (CsrReadonly.sample d st H next 232796 32 323576 846 830 355 272 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M).
  reflexivity.
Qed.
End Circuit.
End IrqEpc.
