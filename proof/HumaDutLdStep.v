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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
Module LdStep.
Definition instruction st i := LoadHistory.key (LoadFetch.raw st i).
Definition payload prev st i :=
  bitSlice (LdTrace.report prev i) 38 70 = LoadAddress.address st /\
  bitSlice (LdTrace.report prev i) 0 6 = LoadHistory.bits (instruction st i).
Definition normal prev st i :=
  ((kind prev i =? 5) = LoadHistory.loads (instruction st i)) /\
  (kind prev i = 5 -> payload prev st i).
(* This intermediate form still has to connect the load-specific
   exception sources to the global reference exception vector. *)
Definition reference st i :=
  LoadDecode.accepted st = true ->
  LoadHistory.loads (instruction st i) = true ->
  flag st 99521 = LoadDecode.fault st.
Definition contract prev st i :=
  reference st i /\ (trap prev = false -> normal prev st i).
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Lemma irq : PhysicalGuard.active st ->
  flag st 208728 = PhysicalEvent.raised (CsrIrq.cause st).
Proof.
  intros [A _]. pose proof (CsrIrq.code d st H) as C.
  set (code := CsrIrq.cause st) in *. pose proof (proj1 C) as Bnd.
  pose proof (read_at _ _ H 208710 4 134 46 _ ltac:(vm_compute;auto) C) as X.
  assert (R : PhysicalGuard.read d st 208717 (PhysicalEvent.raised code)).
  { apply (compute _ _ H 208717 1 156 943 (VExprUniOp VUniOr (node 208710)) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in X.
    rewrite X. PhysicalEvent.small_code code Bnd. }
  assert (V : PhysicalGuard.read d st 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A).
  pose proof (gate_and _ _ H 208728 160 14 104581 208717 _ _ ltac:(vm_compute;reflexivity) V R) as K.
  unfold flag,word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ K)).
  destruct (PhysicalEvent.raised code);reflexivity.
Qed.
Lemma zero k p n : located p n k 1 -> flag st k = false -> word st k = 0.
Proof.
  intros L E. pose proof (tap_bit _ _ H k p n L) as T. rewrite E in T.
  unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ T)). reflexivity.
Qed.
Lemma fire prev i :
  PhysicalGuard.active st -> CsrIrq.arbitration prev st -> reference st i ->
  LoadHistory.fire st i = LoadHistory.loads (instruction st i) && negb (trap prev).
Proof.
  intros A [I S] J. pose proof (irq A) as Q. rewrite <- I in Q.
  unfold LoadHistory.fire. fold (instruction st i). unfold trap.
  destruct (CsrIrq.taken prev) eqn:T.
  - unfold LoadDecode.accepted. rewrite Q. cbn [negb andb orb].
    now rewrite andb_false_r.
  - rewrite (S eq_refl). cbn [orb].
    destruct (LoadHistory.loads (instruction st i)) eqn:K.
    + destruct (LoadDecode.accepted st) eqn:E.
      * rewrite (J E K). reflexivity.
      * assert (F : flag st 99521 = true).
        { destruct (flag st 99521) eqn:Y; [reflexivity|].
          pose proof (NpcFetch.normal_fetch d st H A
            (zero 208728 160 14 ltac:(vm_compute;auto) Q)
            (zero 99521 831 429 ltac:(vm_compute;auto) Y)) as Z0.
          unfold LoadDecode.accepted in E. rewrite Q in E. unfold flag in E. rewrite Z0 in E. discriminate. }
        rewrite F. reflexivity.
    + now rewrite andb_false_r.
Qed.
End Circuit.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i ->
  CsrIrq.arbitration prev st -> contract prev st i -> Commit.loads prev st i.
Proof.
  intros L st prev i E A [J N].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (fire d st H prev i (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) A J) as F.
  pose proof (LdTrace.retired _ _ _ _ L E) as U. fold prev i in U.
  destruct (LdTrace.table prev i (proj1 (Slots.on_trace _ _ _ _ L))) as [_ [P [W _]]].
  unfold Commit.loads. rewrite U,F,P,W.
  destruct (trap prev).
  - rewrite !andb_false_r. split;[reflexivity|discriminate].
  - destruct (N eq_refl) as [D Payload]. rewrite <- D, andb_true_r.
    split; [reflexivity|intro K;apply Z.eqb_eq in K; exact (Payload K)].
Qed.
End LdStep.
Print Assumptions LdStep.on_trace.
