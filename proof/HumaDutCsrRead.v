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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode HumaDutLoadFetch
  HumaDutLoadHistory HumaDutCsrCommands HumaDutCsrExact HumaDutCsrEvent HumaDutCsrPins.
Import LoadLogic CsrCommands.
Module CsrRead.
(* The fetched instruction is classified independently of the reference
   CSR address.  CSRRS, CSRRC, CSRRSI and CSRRCI do not write for rs1=0. *)
Definition modifies_only op := In op [8307;12403;24691;28787].
Definition nonwrite inst :=
  ~ In (LoadHistory.key inst) [4211;20595] /\
  (modifies_only (LoadHistory.key inst) -> bitSlice inst 15 20 = 0).
Definition operand := tap_expr 5 (Tap 209152 32 (Some 15) 197%nat 62%nat).
Section Source.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Lemma rs1 : PhysicalGuard.active st ->
  modifies_only (decode st mod 2^32) -> bitSlice (word st 209152) 15 20 = 0 ->
  flag st 90726 = false.
Proof.
  intros [A _] C X.
  assert (V : G 5 operand 0).
  { rewrite <- X. exact (good_tap _ _ H 5 (Tap 209152 32 (Some 15) 197%nat 62%nat)
      ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)). }
  assert (W : G 5 (node 210189) (word st 210189)) by
    exact (good_tap _ _ H 5 (Tap 210189 5 None 393%nat 130%nat) ltac:(lia) ltac:(vm_compute;auto)).
  pose proof (decode_eq _ _ H 209427 198 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209427.
  pose proof (mux _ _ H 210196 399 226 5 209427 operand (node 210189) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209427 V W) as Y210196.
  pose proof (decode_eq _ _ H 209426 198 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209426.
  pose proof (mux _ _ H 210210 403 365 5 209426 operand (node 210196) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209426 V Y210196) as Y210210.
  pose proof (decode_eq _ _ H 209413 198 113 20595 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209413.
  pose proof (mux _ _ H 210212 406 655 5 209413 operand (node 210210) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209413 V Y210210) as Y210212.
  pose proof (decode_eq _ _ H 209404 198 112 24691 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209404.
  pose proof (mux _ _ H 210219 413 4 5 209404 operand (node 210212) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209404 V Y210212) as Y210219.
  pose proof (decode_eq _ _ H 209402 198 111 28787 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209402.
  pose proof (mux _ _ H 210234 415 857 5 209402 operand (node 210219) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209402 V Y210219) as Y210234.
  pose proof (decode_eq _ _ H 209387 198 110 4111 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209387.
  pose proof (mux _ _ H 210236 417 191 5 209387 operand (node 210234) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209387 V Y210234) as Y210236.
  assert (Z0 : G 5 (RV.lit 5 0) 0) by (split;[lia|reflexivity]).
  assert (R : G 5 (node 210236) 0).
  { revert C Y210236. unfold modifies_only,hit. generalize (decode st mod 2^32). intros v D J.
    destruct D as [<- | [<- | [<- | [<- | []]]]];exact J. }
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as OK.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as IRQ.
  assert (S : PhysicalGuard.read d st 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A).
  pose proof (mux _ _ H 210243 419 82 5 209125 (node 210236) (RV.lit 5 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) OK R Z0) as T.
  pose proof (mux _ _ H 210257 424 7 5 104581 (node 210243) (RV.lit 5 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S T Z0) as U.
  pose proof (mux _ _ H 210259 427 708 5 208728 (RV.lit 5 0) (node 210257) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) IRQ Z0 U) as F.
  assert (J : rd d st 210259 = value 5 0).
  { destruct (flag st 208728), (flag st 209125); exact (proj2 F). }
  assert (B : PhysicalGuard.read d st 90726 false).
  { apply (compute _ _ H 90726 1 431 456 (VExprUniOp VUniOr (node 210259))
      0 ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in J. now rewrite J. }
  unfold flag,word. rewrite (proj2 (PhysicalGuard.field d st _ _ B)). reflexivity.
Qed.
End Source.
Lemma no_write st :
  modifies_only (decode st mod 2^32) -> flag st 90726 = false -> quiet st.
Proof.
  intros C Z0. unfold quiet,writes,modifies,writes_i,clears_i,take,hit.
  rewrite Z0,!andb_false_r. revert C. generalize (decode st mod 2^32).
  intros c [<- | [<- | [<- | [<- | []]]]];repeat split.
Qed.
Theorem fetch start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in
  PhysicalGuard.active st ->
  nonwrite (LoadFetch.raw st (Slots.slot (env k))) ->
  CsrExact.compatible st.
Proof.
  intros L st Act [Non Read].
  destruct (LoadDecode.accepted st) eqn:E.
  2: { intros j a A S. unfold effect. now rewrite E. }
  pose proof (LoadFetch.fetch _ _ _ _ L Act) as F. fold st in F. rewrite E in F.
  pose proof (LoadHistory.canonical st) as D. rewrite F in D. rewrite <- D in Non,Read.
  apply CsrExact.clear. destruct (in_dec Z.eq_dec (decode st mod 2^32) [8307;12403;24691;28787]) as [Y|N].
  - destruct (at_edge _ _ _ _ L) as [d H]. apply (no_write st Y).
    apply (rs1 d st H Act Y). rewrite F. exact (Read Y).
  - apply other. cbn [In] in Non,N |- *. tauto.
Qed.
Theorem trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  nonwrite (LoadFetch.raw (fst (snapshots k)) (Slots.slot (env k))) ->
  forall j a, Unimplemented.address j = Some a ->
    PhysicalEvent.passes (fst (snapshots k)) j.
Proof.
  intros L N j a A. assert (R : (j < 71)%nat).
  { do 62 (destruct j;[lia|]). discriminate. }
  apply (PhysicalEvent.when_active _ _ _ _ _ L R).
  intro Act. exact (proj2 (CsrExact.exact_bank _ _ _ _ L Act) (fetch _ _ _ _ L Act N) j a A).
Qed.
End CsrRead.
