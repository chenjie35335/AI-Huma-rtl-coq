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
From Huma Require Import HumaDutCsrTrace HumaDutCsrEvent HumaDutCsrRoute
  HumaDutCsrSlots0 HumaDutCsrPins HumaDutCsrAlias HumaDutCsrIrq
  HumaDutCsrReadonly HumaDutCsrExact HumaDutRetire.
From Huma Require HumaEmbed.
Import CsrRoute PhysicalEvent PhysicalCsr.
Module CsrStep.

Lemma fixed j c : registered j = Some c -> spec c = pre c ->
  c = bank28 \/ c = bank32.
Proof.
  repeat first [discriminate | destruct j].
  all: intros Q; inversion Q; subst c; first [discriminate|auto].
Qed.
(* For MISA and MHARTID only the earlier write transaction matters.
   Nonterminal slots need no restrictions on those fields. *)
Definition changes st i :=
  forall j c, registered j = Some c -> spec c <> pre c -> transition st i c.
Definition contract old st i :=
  CsrIrq.arbitration old st /\ CsrExact.compatible st /\
  (terminal st i = true -> CsrReadonly.stable_pair old) /\ changes st i.
Lemma reduce start env snapshots k :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let i := lane (env (S k)) in
  (terminal st i = true -> CsrReadonly.stable_pair old) ->
  changes st i -> updates st i.
Proof.
  intros L old st i B U j c P. destruct (Z.eqb_spec (spec c) (pre c)) as [E|N].
  - intro T. destruct (B T) as [X Y]. destruct (CsrReadonly.prior _ _ _ _ L) as [A D].
    destruct (fixed _ _ P E) as [-> | ->]; [exact (A X T)|exact (D Y T)].
  - exact (U _ _ P N).
Qed.
Theorem trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  (PhysicalGuard.active (fst (snapshots k)) ->
    contract (fst (snapshots (Nat.pred k))) (fst (snapshots k)) (lane (env k))) ->
  forall j, (25 <= j <= 61)%nat -> passes (fst (snapshots k)) j.
Proof.
  intros L C j R. destruct k as [|k].
  - apply Forall_forall. intros p P.
    apply (proj1 (Forall_forall _ _) (Retire.initial_idle _ _ _ _ L) p).
    apply in_concat. exists (nth j checker_ports []). split; [apply nth_In;change (j < 71)%nat;lia|exact P].
  - apply (when_active _ _ _ _ j L ltac:(lia)). intro Act.
    destruct (C Act) as (E & A & B & U).
    destruct (le_dec j 26).
    + exact (PhysicalEvent.trace _ _ _ _ L (fun _ => CsrIrq.event _ _ _ _ L E) j ltac:(lia)).
    + destruct (classify j ltac:(lia)) as [F|[[a P]|(i & c & I & P & Q)]].
      * exact (HumaEmbed.identity_ports _ _ _ _ j L F).
      * exact (proj2 (CsrExact.exact_bank _ _ _ _ L Act) A j a P).
      * pose proof (regular _ _ _ _ _ _ L I P (reduce _ _ _ _ L B U)) as V.
        destruct Q as [-> | Q]; [exact V|].
        exact (proj1 (CsrAlias.aliases _ _ _ _ _ _ L Q) V).
Qed.
End CsrStep.
Print Assumptions CsrStep.trace.
