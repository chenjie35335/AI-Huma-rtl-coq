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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextBase.
Import StateNextBase.
From Huma Require Import HumaDutStateNextTable.
Import StateNextTable.
Module StateNext.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma leaf_ok i : (i<31)%nat ->
  full d st 1 (node (cmp (leaf_at i))) (agrees st (leaf_at i)).
Proof.
  intro B. assert (A : In (leaf_at i) leaves) by (apply nth_In; exact B).
  destruct (proj1 (Forall_forall _ _) certified _ A) as [X [Y Z]].
  exact (check d st H _ _ _ _ _ _ _ _ X Y Z).
Qed.
Lemma comparison :
  exists b, PhysicalGuard.read d st 174724 b /\
    (b = true <-> word st 358722 = 0 /\ Forall (agrees st) leaves).
Proof.
  pose proof (check_zero _ _ H) as T0.
  pose proof (leaf_ok 0%nat ltac:(lia)) as T1.
  pose proof (leaf_ok 1%nat ltac:(lia)) as T2.
  pose proof (leaf_ok 2%nat ltac:(lia)) as T3.
  pose proof (leaf_ok 3%nat ltac:(lia)) as T4.
  pose proof (leaf_ok 4%nat ltac:(lia)) as T5.
  pose proof (leaf_ok 5%nat ltac:(lia)) as T6.
  pose proof (leaf_ok 6%nat ltac:(lia)) as T7.
  pose proof (leaf_ok 7%nat ltac:(lia)) as T8.
  pose proof (leaf_ok 8%nat ltac:(lia)) as T9.
  pose proof (leaf_ok 9%nat ltac:(lia)) as T10.
  pose proof (leaf_ok 10%nat ltac:(lia)) as T11.
  pose proof (leaf_ok 11%nat ltac:(lia)) as T12.
  pose proof (leaf_ok 12%nat ltac:(lia)) as T13.
  pose proof (leaf_ok 13%nat ltac:(lia)) as T14.
  pose proof (leaf_ok 14%nat ltac:(lia)) as T15.
  pose proof (leaf_ok 15%nat ltac:(lia)) as T16.
  pose proof (leaf_ok 16%nat ltac:(lia)) as T17.
  pose proof (leaf_ok 17%nat ltac:(lia)) as T18.
  pose proof (leaf_ok 18%nat ltac:(lia)) as T19.
  pose proof (leaf_ok 19%nat ltac:(lia)) as T20.
  pose proof (leaf_ok 20%nat ltac:(lia)) as T21.
  pose proof (leaf_ok 21%nat ltac:(lia)) as T22.
  pose proof (leaf_ok 22%nat ltac:(lia)) as T23.
  pose proof (leaf_ok 23%nat ltac:(lia)) as T24.
  pose proof (leaf_ok 24%nat ltac:(lia)) as T25.
  pose proof (leaf_ok 25%nat ltac:(lia)) as T26.
  pose proof (leaf_ok 26%nat ltac:(lia)) as T27.
  pose proof (leaf_ok 27%nat ltac:(lia)) as T28.
  pose proof (leaf_ok 28%nat ltac:(lia)) as T29.
  pose proof (leaf_ok 29%nat ltac:(lia)) as T30.
  pose proof (leaf_ok 30%nat ltac:(lia)) as T31.
  pose proof (pair d st 1 1 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) T1 T0) as P2_0.
  pose proof (pair d st 1 1 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) T3 T2) as P2_2.
  pose proof (pair d st 1 1 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) T5 T4) as P2_4.
  pose proof (pair d st 1 1 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) T7 T6) as P2_6.
  pose proof (pair d st 1 1 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) T9 T8) as P2_8.
  pose proof (pair d st 1 1 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) T11 T10) as P2_10.
  pose proof (pair d st 1 1 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) T13 T12) as P2_12.
  pose proof (pair d st 1 1 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) T15 T14) as P2_14.
  pose proof (pair d st 1 1 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) T17 T16) as P2_16.
  pose proof (pair d st 1 1 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) T19 T18) as P2_18.
  pose proof (pair d st 1 1 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) T21 T20) as P2_20.
  pose proof (pair d st 1 1 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) T23 T22) as P2_22.
  pose proof (pair d st 1 1 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) T25 T24) as P2_24.
  pose proof (pair d st 1 1 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) T27 T26) as P2_26.
  pose proof (pair d st 1 1 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) T29 T28) as P2_28.
  pose proof (pair d st 1 1 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) T31 T30) as P2_30.
  pose proof (pair d st 2 2 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) P2_2 P2_0) as P4_0.
  pose proof (pair d st 2 2 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) P2_6 P2_4) as P4_4.
  pose proof (pair d st 2 2 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) P2_10 P2_8) as P4_8.
  pose proof (pair d st 2 2 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) P2_14 P2_12) as P4_12.
  pose proof (pair d st 2 2 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) P2_18 P2_16) as P4_16.
  pose proof (pair d st 2 2 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) P2_22 P2_20) as P4_20.
  pose proof (pair d st 2 2 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) P2_26 P2_24) as P4_24.
  pose proof (pair d st 2 2 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) P2_30 P2_28) as P4_28.
  pose proof (pair d st 4 4 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) P4_4 P4_0) as P8_0.
  pose proof (pair d st 4 4 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) P4_12 P4_8) as P8_8.
  pose proof (pair d st 4 4 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) P4_20 P4_16) as P8_16.
  pose proof (pair d st 4 4 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) P4_28 P4_24) as P8_24.
  pose proof (pair d st 8 8 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) P8_8 P8_0) as P16_0.
  pose proof (pair d st 8 8 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) P8_24 P8_16) as P16_16.
  pose proof (pair d st 16 16 _ _ _ _ ltac:(cbn;lia) ltac:(cbn;lia) P16_16 P16_0) as P32_0.
  destruct (reduce d st H _ _ P32_0 ltac:(vm_compute;reflexivity)) as [b [D E]].
  exists b. split;[exact D|]. rewrite E. split.
  - intro All. repeat match goal with H0 : _ /\ _ |- _ => destruct H0 end.
    split;[assumption|]. unfold leaves.
    repeat (constructor;[assumption|]). constructor.
  - intros [Z All]. rewrite Forall_forall in All.
    repeat split; first [exact Z| apply All; apply leaf_in; lia].
Qed.
End Circuit.

Lemma no_difference st : ~discrepancy st <-> Forall (agrees st) leaves.
Proof.
  rewrite Forall_forall. unfold discrepancy,agrees. split.
  - intros No r R. destruct (Z.eq_dec (word st (replay r)) (word st (arch r))) as [E|E].
    + exact E.
    + exfalso. apply No. now exists r.
  - intros Y [r [R N]]. exact (N (Y r R)).
Qed.

(* A disagreement can only involve x1..x31 on a non-reset sample.
   On cycle zero the environment supplies reset, regardless of the initial RAT. *)
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  let st := fst (snapshots j) in
  DutTrace.guarded st (nth 112 assert_ports (0,0)) <->
    (DutTrace.signal (env j) reset_n_id 1 1 -> ~discrepancy st).
Proof.
  intros L st. rewrite no_difference.
  change ((DutTrace.signal st 364896 1 1 -> DutTrace.signal st 364897 1 1) <->
    (DutTrace.signal (env j) reset_n_id 1 1 -> Forall (agrees st) leaves)).
  destruct (DutInput.at_edge _ _ _ _ L) as [d [H [I D]]]. fold st in H.
  destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
  change (0 <= z < 2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  destruct (ReadZero.bool1 z B) as [b ->].
  assert (R : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (I _ _ _ Retire.reset_row) Z).
  assert (G : PhysicalGuard.read d st 335304 b).
  { apply (compute _ _ H 335304 1 12 1243
      (VExprCond (node 2) (RV.lit 1 1) (RV.lit 1 0)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in R. rewrite R. destruct b;reflexivity. }
  pose proof (TrapAgreement.report d st H 364896 224 335304 b ltac:(vm_compute;reflexivity) G) as A.
  destruct (comparison d st H) as [u [Cell Result]].
  pose proof (TrapAgreement.report d st H 364897 225 174724 u ltac:(vm_compute;reflexivity) Cell) as P.
  assert (U : DutTrace.signal (env j) reset_n_id 1 (Z.b2z b)) by exact (conj B Z).
  split.
  - intros F Q. destruct b;[|discriminate (Retire.unique _ _ _ _ _ Q U)].
    specialize (F A). apply (fun T => proj2 (proj1 Result T)).
    destruct u; [reflexivity|discriminate (Retire.unique _ _ _ _ _ P F)].
  - intros F Q. destruct b;[|discriminate (Retire.unique _ _ _ _ _ Q A)].
    assert (Z0 : word st 358722 = 0).
    { destruct j.
      - destruct L as (m & ins & outs & rows & M & Inp & O & Rows & _ & Reset & _).
        discriminate (Retire.unique _ _ _ _ _ U Reset).
      - exact (x0 _ _ _ _ L). }
    rewrite (proj2 Result (conj Z0 (F U))) in P. exact P.
Qed.
End StateNext.
