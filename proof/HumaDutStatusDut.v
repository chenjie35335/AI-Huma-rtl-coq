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
From Huma Require Import HumaDutCauseRef.
From Huma Require Import HumaDutCauseStep HumaDutIrqTval.
From Huma Require Import HumaDutIrqHold HumaDutIrqBits HumaDutIrqPack HumaDutIrqCapture HumaDutInput.
From Huma Require Import HumaDutIrqAllow HumaDutModeTrace HumaDutIrqWinner HumaDutIrqWindow HumaDutReclaim.
From Huma Require Import HumaDutStatusBits HumaCsrChecker.
Import StatusBits.
Local Open Scope Z_scope.
From Huma Require Import HumaDutStatusData.
Import StatusData.
From Huma Require Import HumaDutStatusGate.
Module StatusDut.
Import StatusGate.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Definition saved := dut (negb (flag st 57020)) (word st 235490) (word st 235493).
Lemma controls : CsrIrq.taken st = true ->
  B 57101 false /\ B 57105 false /\ B 57123 true.
Proof.
  intro T.
  destruct (proj2 (ModeDut.controls d st H)) as [A C].
  assert (E:TrapLogic.selected st 2 = false /\ TrapLogic.selected st 3 = false).
  { unfold TrapLogic.selected,TrapLogic.bit_set,TrapLogic.event.
    cbn [pick key offset]. rewrite (IrqTarget.event_zero d st H T).
    destruct (flag st 89879);split;reflexivity. }
  rewrite (proj1 E) in A. rewrite (proj2 E) in C.
  split;[exact A|split;[exact C|]].
  pose proof (gate_or d st H 57121 352 191 57020 57099 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto)) (proj2 (CsrCause.controls d st H T))) as G.
  rewrite orb_negb_r in G.
  exact (gate_or d st H 57123 356 162 57122 57105 _ _ ltac:(vm_compute;reflexivity)
    (gate_or d st H 57122 355 274 57121 57101 _ _ ltac:(vm_compute;reflexivity) G A) C).
Qed.
Lemma path : CsrIrq.taken st = true -> good d st 32 (node 57131) saved.
Proof.
  intro T. destruct (controls T) as [X [Y _]].
  pose proof (gated _ _ H 57124 346 63 57020 msave _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto)) (ms _ _ H)) as M.
  pose proof (gated _ _ H 57126 352 192 57099 ssave _ _ ltac:(vm_compute;reflexivity)
    (proj2 (CsrCause.controls d st H T)) (ss _ _ H)) as S.
  pose proof (gated _ _ H 57128 355 275 57101 mrestore _ _ ltac:(vm_compute;reflexivity) X (mr _ _ H)) as U.
  pose proof (gated _ _ H 57130 356 163 57105 srestore _ _ ltac:(vm_compute;reflexivity) Y (sr _ _ H)) as V.
  assert (Z0:good d st 32 (node 57127) saved).
  { apply (StatusGate.union _ _ H 57127 355 270 57124 57126 _ _ _ ltac:(vm_compute;reflexivity) M S).
    unfold saved. destruct (flag st 57020);[left|right];split;reflexivity. }
  pose proof (StatusGate.union _ _ H 57129 356 161 57127 57128 _ _ saved ltac:(vm_compute;reflexivity)
    Z0 U (or_introl (conj eq_refl eq_refl))) as Z1.
  exact (StatusGate.union _ _ H 57131 357 306 57129 57130 _ _ saved ltac:(vm_compute;reflexivity)
    Z1 V (or_introl (conj eq_refl eq_refl))).
Qed.
Lemma captured next : DutEdge.updates d st next -> CsrIrq.taken st = true ->
  word next 232791 = saved.
Proof.
  intros U T. pose proof (proj1 (CsrCause.controls d st H T)) as F.
  pose proof (gate_or d st H 57375 309 62 57281 57304 _ _ ltac:(vm_compute;reflexivity)
    (IrqHold.disabled d st H 57281 239 57280 942 F ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto))
    (IrqHold.disabled d st H 57304 250 57303 953 F ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto))) as G.
  pose proof (LoadLogic.mux d st H 323634 358 135 32 57123 (node 57131) (node 235490) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (proj2 (proj2 (controls T))) (path T)
    (PhysicalPc.get _ _ H 235490 32 848 849 ltac:(vm_compute;auto))) as A.
  pose proof (LoadLogic.mux d st H 323633 359 94 32 57375 (node 57382) (node 323634) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) G (PhysicalPc.get _ _ H 57382 32 325 175 ltac:(vm_compute;auto)) A) as V.
  exact (CsrReadonly.sample d st H next 232791 32 323633 846 825 359 94 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) V).
Qed.
End Circuit.
End StatusDut.
