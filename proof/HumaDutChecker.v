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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutLoadCore HumaDutParcels.
Import Bus LoadLogic.
From Huma Require Import HumaDutEffects HumaDutPriority HumaDutReadTrace HumaDutLoadDecode
  HumaDutLoadFetch HumaDutFetchLine HumaDutCapture HumaDutCapture0 HumaDutSlotsBank0
  HumaDutFence HumaDutWalkTrace HumaDutWalkPorts HumaDutEdgeRetire HumaDutRetire.
Import WalkPorts.
Module PhysicalChecker.
Definition matching prev st i :=
  (flag st 206619 = true \/ LoadDecode.accepted st = true) ->
  Capture.prior prev i instruction instruction_in = FetchLine.instruction prev i.
Definition contract prev st i :=
  matching prev st i /\ WalkTrace.contract st i /\ FenceTrace.contract st i /\ Effects.contract prev st i.
Definition checked st := Forall (DutTrace.guarded st) (List.concat checker_ports).
Lemma collect st :
  (forall n, (n<71)%nat -> passes st n) -> checked st.
Proof.
  intros F. apply Forall_forall. intros p P. apply in_concat in P as [l [L Q]].
  apply In_nth with (d:=[]) in L as [n [N E]].
  subst l. exact (proj1 (Forall_forall _ _) (F n N) p Q).
Qed.
Lemma assemble start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  (Priority.event (env j) (env (S j)) prev i ->
    matching prev st i /\ WalkTrace.contract st i /\ FenceTrace.contract st i /\
    (forall n, (17<=n<=61 \/ 67<=n<=70)%nat -> passes st n)) -> checked st.
Proof.
  intros L st prev i Q.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (ReadTrace.active_dec _ _ H) as [A|N];[|exact (PhysicalGuard.disabled _ _ _ _ L N)].
  destruct (Q (proj1 (EdgeRetire.active_iff _ _ _ _ L) A)) as (M & W & F & E).
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  assert (T : (flag st 206619 = true \/ LoadDecode.accepted st = true) ->
    source st i instruction = LoadFetch.raw st i).
  { intro B. unfold st,i. rewrite (Capture.previous _ _ _ _ _ _ _ L instruction_ff),
      (FetchLine.previous _ _ _ _ _ L I). exact (M B). }
  apply collect. intros n R.
  destruct (lt_dec n 2) as [P|P].
  - assert (K : flag st 206619 = true ->
      DutTrace.signal st 362347 1 1 /\ DutTrace.signal st 362349 1 1)
      by exact (fun B => Parcels.compare _ _ _ _ L (T (or_introl B))).
    destruct n as [|[|n]]; [| |lia].
    + constructor; [|constructor]. intro G. apply (fun B => proj1 (K B)).
      exact (require _ _ H 362346 0 198 94 334332 197 60 102860 196 21 206623 193 302 206619
        ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G).
    + constructor; [|constructor]. intro G. apply (fun B => proj2 (K B)).
      exact (require _ _ H 362348 2 198 95 334330 197 61 102882 196 21 206623 193 302 206619
        ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G).
  - destruct (lt_dec n 12); [exact (WalkTrace.check _ _ _ _ L W n ltac:(lia))|].
    destruct (lt_dec n 17); [exact (FenceTrace.check _ _ _ _ L F n ltac:(lia))|].
    destruct (in_dec Nat.eq_dec n [62;63;64;65;66]%nat) as [J|J].
    + exact (ReadTrace.on_trace _ _ _ _ L (fun _ U => T (or_intror U)) n ltac:(cbn in J;lia)).
    + exact (E n ltac:(cbn in J;lia)).
Qed.
Theorem step start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  (Priority.event (env j) (env (S j)) prev i -> contract prev st i) -> checked st.
Proof.
  intros L st prev i Q. apply (assemble _ _ _ _ L). intro A.
  destruct (Q A) as (M & W & F & E).
  exact (conj M (conj W (conj F (Effects.step _ _ _ _ L (fun _ => E))))).
Qed.
Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  (forall j, S j = k ->
    let prev := fst (snapshots j) in let i := Slots.slot (env k) in
    Priority.event (env j) (env k) prev i -> contract prev (fst (snapshots k)) i) ->
  checked (fst (snapshots k)).
Proof.
  intros L F. destruct k as [|j].
  - exact (Retire.initial_idle _ _ _ _ L).
  - exact (step _ _ _ _ L (F j eq_refl)).
Qed.
End PhysicalChecker.
Print Assumptions PhysicalChecker.on_trace.
