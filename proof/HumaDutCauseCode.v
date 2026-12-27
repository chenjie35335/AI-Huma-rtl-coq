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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic HumaDutIrqTarget HumaDutTrapPriority HumaDutWbBase.
From Huma Require Import HumaDutCauseGate HumaDutCauseRequest HumaDutCauseRows HumaDutIrqVector.
From Huma Require Import HumaCsr.
Local Open Scope Z_scope.
Module CauseCode.
Definition m st := sources (flag st 56975) (flag st 56984) (flag st 56992).
Definition s st := sources (flag st 56977) (flag st 56986) (flag st 56994).
Definition number e := match e with NonePending => 0 | Machine n | Supervisor n => Z.of_N n end.
Definition machine_code r := if sw r then 3 else if ti r then 7 else if ex r then 11 else 0.
Definition supervisor_code r := if ex r then 9 else if ti r then 5 else if sw r then 1 else 0.
Lemma machine_table a b c :
  CauseRows.machine (CauseMux.first 10 (CauseRequest.machine a b c)) =
    machine_code (sources a b c).
Proof. destruct a,b,c;vm_compute;reflexivity. Qed.
Lemma supervisor_table a b c :
  CauseRows.supervisor (CauseMux.first 9 (CauseRequest.supervisor a b c)) =
    supervisor_code (sources a b c).
Proof. destruct a,b,c;vm_compute;reflexivity. Qed.
Lemma codes a b : (if any a then machine_code a else supervisor_code b) = number (dut_irq a b).
Proof. destruct a as [[] [] []],b as [[] [] []];reflexivity. Qed.
Local Opaque CauseMux.first CauseRows.machine CauseRows.supervisor.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma requests k p n a b c pa na pb nb pc nc :
  row_at cells p n = Some (eqn k (TrapLogic.any3 a b c)) ->
  located pa na a 1 -> located pb nb b 1 -> located pc nc c 1 ->
  flag st k = any (sources (flag st c) (flag st b) (flag st a)).
Proof.
  intros R A B C.
  pose proof (tap_bit _ _ H _ _ _ A) as X.
  pose proof (tap_bit _ _ H _ _ _ B) as Y.
  pose proof (tap_bit _ _ H _ _ _ C) as Z.
  apply (ReadRoute.bit_value d st). apply (compute _ _ H _ _ _ _ _ _ R).
  unfold ev,TrapLogic.any3,node,join,RV.resize,RV.cast. cbn [evalExpr].
  unfold PhysicalGuard.read in X,Y,Z. rewrite X,Y,Z.
  destruct (flag st a),(flag st b),(flag st c);reflexivity.
Qed.
Lemma pending : flag st 56995 = any (m st) /\ flag st 56996 = any (s st).
Proof.
  split.
  - exact (requests 56995 104 632 56992 56984 56975 94 727 94 726 94 725
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)).
  - exact (requests 56996 108 87 56994 56986 56977 104 631 104 630 104 629
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)).
Qed.
Lemma machine : CsrIrq.taken st = true -> word st 57075 = machine_code (m st).
Proof.
  intro T. rewrite (CauseRows.machine_row d st H).
  rewrite (CauseMux.arb d st H 10 57053 57054 57055 315 310 322 708 325 165 CauseRequest.machine_expr _
    ltac:(right;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) (CauseRequest.machine_value d st H T)).
  apply machine_table.
Qed.
Lemma supervisor : CsrIrq.taken st = true -> word st 57096 = supervisor_code (s st).
Proof.
  intro T. rewrite (CauseRows.supervisor_row d st H).
  rewrite (CauseMux.arb d st H 9 57076 57077 57078 315 309 322 707 325 164 CauseRequest.supervisor_expr _
    ltac:(left;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) (CauseRequest.supervisor_value d st H T)).
  apply supervisor_table.
Qed.
Theorem result : CsrIrq.taken st = true -> IrqVector.code st = number (dut_irq (m st) (s st)).
Proof.
  intro T. unfold IrqVector.code. rewrite (IrqTarget.machine d st H T),(proj1 pending),
    (machine T),(supervisor T). apply codes.
Qed.
End Circuit.
End CauseCode.
