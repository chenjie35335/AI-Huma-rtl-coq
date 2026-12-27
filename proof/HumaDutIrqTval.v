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
From Huma Require HumaEmbed.
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutCsrCause.
From Huma Require Import HumaDutCauseRequest.
Module IrqTval.
Import TrapLogic.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma clear_or k p n a b :
  row_at cells p n = Some (eqn k (VExprBinOp VBinBOr a b)) ->
  ev d st a = value 1 0 -> ev d st b = value 1 0 -> PhysicalGuard.read d st k false.
Proof.
  intros L X Y. apply (compute _ _ H _ _ _ _ _ _ L).
  unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite X,Y. reflexivity.
Qed.
Lemma zero : CsrIrq.taken st = true -> good d st 32 (node 57119) 0.
Proof.
  intro T.
  pose proof (CauseRequest.clear_event d st H T 6 ltac:(vm_compute;repeat constructor;discriminate)
    ltac:(intros [];reflexivity)) as E6.
  pose proof (CauseRequest.clear_event d st H T 5 ltac:(vm_compute;repeat constructor;discriminate)
    ltac:(intros [];reflexivity)) as E5.
  pose proof (CauseRequest.clear_event d st H T 4 ltac:(vm_compute;repeat constructor;discriminate)
    ltac:(intros [];reflexivity)) as E4.
  pose proof (CauseRequest.clear_event d st H T 7 ltac:(vm_compute;repeat constructor;discriminate)
    ltac:(intros [];reflexivity)) as E7.
  pose proof (CauseRequest.clear_event d st H T 11 ltac:(vm_compute;repeat constructor;discriminate)
    ltac:(intros [];reflexivity)) as E11.
  pose proof (clear_or 57115 302 523 (tap_expr 1 (event 6)) (tap_expr 1 (event 5)) ltac:(vm_compute;reflexivity) E6 E5) as X.
  pose proof (clear_or 57116 306 230 (node 57115) (tap_expr 1 (event 4)) ltac:(vm_compute;reflexivity) X E4) as Y.
  pose proof (clear_or 57117 309 18 (node 57116) (tap_expr 1 (event 7)) ltac:(vm_compute;reflexivity) Y E7) as Z0.
  pose proof (clear_or 57118 315 311 (node 57117) (tap_expr 1 (event 11)) ltac:(vm_compute;reflexivity) Z0 E11) as V.
  exact (LoadLogic.mux d st H 57119 322 709 32 57118 (node 89900) (RV.lit 32 0) _ _ 0
    ltac:(vm_compute;reflexivity) ltac:(lia) V (PhysicalPc.get _ _ H 89900 32 306 253 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity])).
Qed.
Lemma dut41 next : DutEdge.updates d st next -> CsrIrq.taken st = true ->
  word next 232792 = (if flag st 57020 then 0 else word next 232779).
Proof.
  intros U T. destruct (CsrCause.controls d st H T) as [D S].
  pose proof (PhysicalPc.get _ _ H 235488 32 848 847 ltac:(vm_compute;auto)) as Q.
  pose proof (LoadLogic.mux d st H 323656 346 67 32 57020 (node 57119) (node 235488) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto)) (zero T) Q) as Y.
  pose proof (CsrReadonly.select d st H 57276 940 835 ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (gate_and d st H 57277 306 237 57254 57276 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 57254 302 524 ltac:(vm_compute;auto)) A) as G.
  rewrite D in G.
  pose proof (LoadLogic.mux d st H 323655 348 242 32 57277 (node 57364) (node 323656) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) G (PhysicalPc.get _ _ H 57364 32 322 713 ltac:(vm_compute;auto)) Y) as M.
  rewrite (CsrReadonly.sample d st H next 232779 32 235488 846 813 848 847 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q),
    (CsrReadonly.sample d st H next 232792 32 323655 846 826 348 242 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M).
  reflexivity.
Qed.
Lemma dut48 next : DutEdge.updates d st next -> CsrIrq.taken st = true ->
  word next 232798 = (if negb (flag st 57020) then 0 else word next 232804).
Proof.
  intros U T. destruct (CsrCause.controls d st H T) as [D S].
  pose proof (PhysicalPc.get _ _ H 235480 32 848 839 ltac:(vm_compute;auto)) as Q.
  pose proof (LoadLogic.mux d st H 323464 352 196 32 57099 (node 57119) (node 235480) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S (zero T) Q) as Y.
  pose proof (CsrReadonly.select d st H 57295 949 323 ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (gate_and d st H 57296 306 246 57254 57295 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 57254 302 524 ltac:(vm_compute;auto)) A) as G.
  rewrite D in G.
  pose proof (LoadLogic.mux d st H 323463 355 271 32 57296 (node 57432) (node 323464) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) G (PhysicalPc.get _ _ H 57432 32 322 721 ltac:(vm_compute;auto)) Y) as M.
  rewrite (CsrReadonly.sample d st H next 232804 32 235480 846 838 848 839 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q),
    (CsrReadonly.sample d st H next 232798 32 323463 846 832 355 271 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M).
  reflexivity.
Qed.
End Circuit.
End IrqTval.
