From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadGuard HumaDutReadLanes HumaDutReadZero.
Module DutRead.
Import Bus ReadLanes ReadGuard.
Definition passes st j := Forall (DutTrace.guarded st) (nth j checker_ports []).
Definition decoded st inst :=
  (DutTrace.signal st 100671 1 1 -> DutTrace.signal st 100686 5 (bitSlice inst 15 20)) /\
  (DutTrace.signal st 100689 1 1 -> DutTrace.signal st 100701 5 (bitSlice inst 20 25)).
Lemma read_pair start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in let i := Slots.slot (env k) in
  let inst := source st i instruction in
  DutTrace.signal st 104672 5 (bitSlice inst 15 20) /\
  DutTrace.signal st 104682 5 (bitSlice inst 20 25) /\
  DutTrace.signal st 104712 32 (bank_read st i (bitSlice inst 15 20)) /\
  DutTrace.signal st 104732 32 (bank_read st i (bitSlice inst 20 25)).
Proof.
  intros L st i inst. destruct (Slots.on_trace _ _ _ _ L) as [I F].
  destruct (Retire.operand_decode _ _ _ _ _ L (F _ instruction_checked)) as [A B].
  destruct (DutInput.at_edge _ _ _ _ L) as [d [H [U V]]].
  assert (R : routed d st).
  { intros f p n T. unfold input_at in T.
    destruct (row_at inputs p n) as [[j w b a e]|] eqn:E; [|contradiction].
    destruct a; [contradiction|]. change (j=f) in T. subst f.
    destruct (V _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (U _ _ _ E) X). }
  destruct (reads d st i H R I) as [X Y].
  refine (conj A (conj B _)). unfold inst. rewrite <- X,<- Y.
  exact (conj (F _ rs1_data_checked) (F _ rs2_data_checked)).
Qed.
Theorem x0 start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in passes st 62 /\ passes st 64.
Proof.
  intros L st. destruct k.
  { pose proof (Retire.initial_idle _ _ _ _ L) as Q.
    split;apply Forall_forall;intros p P;apply (proj1 (Forall_forall _ _) Q p);
      apply in_concat; [exists (nth 62 checker_ports [])|exists (nth 64 checker_ports [])];
      split; try exact P; apply nth_In;cbn [checker_ports List.length];lia. }
  destruct (Slots.on_trace _ _ _ _ L) as [I _].
  pose proof (ReadZero.zero_after _ _ _ _ L _ I) as Z0.
  destruct (read_pair _ _ _ _ L) as (A & B & X & Y).
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  split.
  - apply (pass _ _ H 62 ltac:(lia)). intro G.
    pose proof (not5 _ _ H 207890 104672 109 878 105 117 _ ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;auto) A (guard62 _ _ H G)) as K.
    rewrite K,Z0 in X. exists (bits 32 0). split;[|reflexivity].
    exact (read_at _ _ H 104712 32 168 74 _ ltac:(vm_compute;auto) X).
  - apply (pass _ _ H 64 ltac:(lia)). intro G.
    pose proof (not5 _ _ H 207893 104682 109 910 105 118 _ ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;auto) B (guard64 _ _ H G)) as K.
    rewrite K,Z0 in Y. exists (bits 32 0). split;[|reflexivity].
    exact (read_at _ _ H 104732 32 168 75 _ ltac:(vm_compute;auto) Y).
Qed.
Theorem address_and_data start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in let i := Slots.slot (env k) in
  decoded st (source st i instruction) ->
  passes st 63 /\ passes st 65 /\ passes st 66.
Proof.
  intros L st i [P Q]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (read_pair _ _ _ _ L) as (A & B & X & Y).
  split; [|split].
  - apply (pass _ _ H 63 ltac:(lia)). intro G.
    pose proof (P (PhysicalGuard.field _ _ _ _ (guard63 _ _ H G))) as Z.
    exists (bits 5 (bitSlice (source st i instruction) 15 20)), (bits 5 (bitSlice (source st i instruction) 15 20)).
    exact (conj (read_at _ _ H 104672 5 105 117 _ ltac:(vm_compute;auto) A)
      (conj (read_at _ _ H 100686 5 821 386 _ ltac:(vm_compute;auto) Z) eq_refl)).
  - apply (pass _ _ H 65 ltac:(lia)). intro G.
    pose proof (Q (PhysicalGuard.field _ _ _ _ (guard65 _ _ H G))) as Z.
    exists (bits 5 (bitSlice (source st i instruction) 20 25)), (bits 5 (bitSlice (source st i instruction) 20 25)).
    exact (conj (read_at _ _ H 104682 5 105 118 _ ltac:(vm_compute;auto) B)
      (conj (read_at _ _ H 100701 5 436 936 _ ltac:(vm_compute;auto) Z) eq_refl)).
  - apply (pass _ _ H 66 ltac:(lia)). intro G.
    destruct (guard66 _ _ H G) as [E1 [E2 K]].
    pose proof (equal5 _ _ H _ _ (P (PhysicalGuard.field _ _ _ _ E1)) (Q (PhysicalGuard.field _ _ _ _ E2)) K) as Eq.
    fold st i in X,Y. rewrite Eq in X.
    set (v := bits 32 (bank_read st i (bitSlice (source st i instruction) 20 25))).
    exists v,v. exact (conj (read_at _ _ H 104712 32 168 74 _ ltac:(vm_compute;auto) X)
      (conj (read_at _ _ H 104732 32 168 75 _ ltac:(vm_compute;auto) Y) eq_refl)).
Qed.
End DutRead.
Print Assumptions DutRead.x0.
Print Assumptions DutRead.address_and_data.
