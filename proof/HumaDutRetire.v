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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutInput HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3 HumaDutSlotsBank4.
Import Frame NativeStore Bus.
Module Retire.
Definition retired st i := bitSlice (word st 232806) (Z.of_nat i) (Z.of_nat i + 1).
Definition enabled env st :=
  DutTrace.signal env reset_n_id 1 1 /\ retired st (Slots.slot env) = 1.
Lemma unique st k w a b :
  DutTrace.signal st k w a -> DutTrace.signal st k w b -> a=b.
Proof. intros [_ A] [_ B]. rewrite A in B. now injection B. Qed.
Lemma reset_row : row_at inputs 0 1 = Some (RV.Eqn 2 1 false None (RV.resize 1 (RV.lit 1 0))).
Proof. vm_compute;reflexivity. Qed.
Lemma reset_path d st b : observed d st -> rd d st 2 = value 1 (Z.b2z b) ->
  DutTrace.signal st PhysicalGuard.running 1 (Z.b2z b).
Proof.
  intros H B.
  assert (N : rd d st 103886 = value 1 (Z.b2z (negb b))).
  { apply (compute _ _ H 103886 1 12 1237 (VExprUniOp VUniNot (node 2)) _ ltac:(vm_compute;reflexivity)).
    unfold node,ev,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in B. rewrite B. destruct b;reflexivity. }
  assert (A : rd d st 102855 = value 1 (Z.b2z b)).
  { apply (compute _ _ H 102855 1 50 1 (VExprUniOp VUniNeg (RV.resize 1 (node 103886))) _
      ltac:(vm_compute;reflexivity)).
    unfold node,ev,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in N. rewrite N. destruct b;reflexivity. }
  rewrite (proj1 (typed _ _ H 50 1 102855 1 ltac:(vm_compute;auto))) in A.
  split; [destruct b;cbn;lia|exact A].
Qed.
Lemma retirement_row st i : (i<8)%nat ->
  source st i valid = retired st i.
Proof. do 8 (destruct i; [intros;reflexivity|]). lia. Qed.
Theorem enable_iff start env snapshots k :
  DutTrace.legal start env snapshots k ->
  PhysicalGuard.active (fst (snapshots k)) <-> enabled (env k) (fst (snapshots k)).
Proof.
  intro L. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A D]]].
  destruct (D _ _ _ reset_row) as [z [B Z]].
  change (0 <= z < 2) in B. change (sfind 2 (env k) = value 1 z) in Z.
  assert (T : exists b, z=Z.b2z b).
  { assert (z=0 \/ z=1) as [-> | ->] by lia; [exists false|exists true];reflexivity. }
  destruct T as [b ->].
  pose proof (reset_path d _ b H (eq_trans (A _ _ _ reset_row) Z)) as N.
  destruct (Slots.on_trace _ _ _ _ L) as [I F].
  pose proof (F _ valid_checked) as S. unfold selected in S.
  rewrite retirement_row in S by exact I.
  split.
  - intros [S1 N1]. split.
    + pose proof (unique _ _ _ _ _ N N1) as E. rewrite E in Z. split;[cbn;lia|exact Z].
    + exact (unique _ _ _ _ _ S S1).
  - intros [[_ R] T]. rewrite T in S. split; [exact S|].
    change (sfind 2 (env k) = value 1 1) in R. rewrite R in Z.
    destruct b; [exact N|discriminate].
Qed.
Theorem no_report start env snapshots k :
  DutTrace.legal start env snapshots k ->
  ~ enabled (env k) (fst (snapshots k)) ->
  Forall (DutTrace.guarded (fst (snapshots k))) (List.concat checker_ports).
Proof.
  intros L Q. apply (PhysicalGuard.disabled _ _ _ _ L).
  exact (fun P => Q (proj1 (enable_iff _ _ _ _ L) P)).
Qed.
Theorem reset_idle start env snapshots k :
  DutTrace.legal start env snapshots k -> DutTrace.signal (env k) reset_n_id 1 0 ->
  Forall (DutTrace.guarded (fst (snapshots k))) (List.concat checker_ports).
Proof.
  intros L R. apply (no_report _ _ _ _ L). intros [H _].
  discriminate (unique _ _ _ _ _ R H).
Qed.
Theorem initial_idle start env snapshots k :
  DutTrace.legal start env snapshots k ->
  Forall (DutTrace.guarded (fst (snapshots O))) (List.concat checker_ports).
Proof.
  intros (m & ins & outs & rows & M & I & O1 & R & S & A & Trace).
  apply (reset_idle start env snapshots O); [|exact A].
  exists m,ins,outs,rows. split; [assumption|]. split; [assumption|].
  split;[assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
  intros j L. apply Trace; lia.
Qed.
Lemma operand_fields st i : (i<8)%nat ->
  source st i rs1_addr = bitSlice (source st i instruction) 15 20 /\
  source st i rs2_addr = bitSlice (source st i instruction) 20 25.
Proof. do 8 (destruct i; [intros;split;reflexivity|]). lia. Qed.
Theorem operand_decode start env snapshots k inst :
  DutTrace.legal start env snapshots k ->
  DutTrace.signal (fst (snapshots k)) 104611 32 inst ->
  DutTrace.signal (fst (snapshots k)) 104672 5 (bitSlice inst 15 20) /\
  DutTrace.signal (fst (snapshots k)) 104682 5 (bitSlice inst 20 25).
Proof.
  intros L U. destruct (Slots.on_trace _ _ _ _ L) as [I F].
  rewrite (unique _ _ _ _ _ U (F _ instruction_checked)).
  destruct (operand_fields (fst (snapshots k)) _ I) as [A B].
  rewrite <- A, <- B. exact (conj (F _ rs1_addr_checked) (F _ rs2_addr_checked)).
Qed.
End Retire.
Print Assumptions Retire.enable_iff.
Print Assumptions Retire.initial_idle.
Print Assumptions Retire.operand_decode.
