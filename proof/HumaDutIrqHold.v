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
From Huma Require Import HumaDutPc.
Module IrqHold.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma disabled k n a r : flag st 57254 = false ->
  row_at cells 306 n = Some (eqn k (VExprBinOp VBinBAnd (node 57254) (node a))) ->
  located 8 r a 1 -> PhysicalGuard.read d st k false.
Proof.
  intros F X A. pose proof (gate_and d st H k 306 n 57254 a _ _ X
    (tap_bit _ _ H 57254 302 524 ltac:(vm_compute;auto)) (tap_bit _ _ H _ _ _ A)) as G.
  rewrite F in G. exact G.
Qed.
Lemma hold38 : flag st 57254 = false -> good d st 32 (node 323703) (word st 235486).
Proof.
  intro F.
  pose proof (gate_or d st H 57333 309 65 57273 57306 _ _ ltac:(vm_compute;reflexivity)
    (disabled 57273 235 57272 938 F ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto))
    (disabled 57306 251 57305 954 F ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto))) as G.
  pose proof (PhysicalPc.get _ _ H 235486 32 848 845 ltac:(vm_compute;auto)) as Q.
  pose proof (CsrReadonly.passthrough d st H 323704 912 235486 _ ltac:(vm_compute;reflexivity) Q) as Y.
  exact (LoadLogic.mux d st H 323703 334 20 32 57333 (node 57341) (node 323704) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) G (PhysicalPc.get _ _ H 57341 32 329 458 ltac:(vm_compute;auto)) Y).
Qed.
Lemma hold37 : flag st 57254 = false -> good d st 32 (node 323663) (word st 235487).
Proof.
  intro F.
  pose proof (gate_or d st H 57346 309 68 57275 57308 _ _ ltac:(vm_compute;reflexivity)
    (disabled 57275 236 57274 939 F ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto))
    (disabled 57308 252 57307 955 F ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto))) as G.
  pose proof (PhysicalPc.get _ _ H 235487 32 848 846 ltac:(vm_compute;auto)) as Q.
  pose proof (CsrReadonly.passthrough d st H 323664 905 235487 _ ltac:(vm_compute;reflexivity) Q) as Y.
  exact (LoadLogic.mux d st H 323663 334 21 32 57346 (node 57354) (node 323664) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) G (PhysicalPc.get _ _ H 57354 32 329 460 ltac:(vm_compute;auto)) Y).
Qed.
Lemma captured next : DutEdge.updates d st next -> flag st 57254 = false ->
  word next 232786 = word next 232773.
Proof.
  intros U F.
  rewrite (CsrReadonly.sample d st H next 232773 32 235486 846 807 848 845 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)
    (PhysicalPc.get _ _ H 235486 32 848 845 ltac:(vm_compute;auto))),
    (CsrReadonly.sample d st H next 232786 32 323703 846 820 334 20 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) (hold38 F)).
  reflexivity.
Qed.
End Circuit.
End IrqHold.
