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
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneSpan HumaDutRobDoneRoom HumaDutRobDoneOccupancy
 HumaDutRobDone HumaDutRobDoneGrant HumaDutRobDoneFree HumaDutInput HumaDutRetire.
Module RobCapacity.
Import RobOccupancy.
Definition valid st := 0<=Done.count st<=128.
Definition bounded st :=
  0<=used st<=Done.count st /\ used st<=8 /\
  0<=incoming st<=8 /\ Done.count st + incoming st<=128.
Definition next_count st :=
  if flag st 89879 then 0 else if flag st 57664 then word st 58833
  else Done.count st - used st + incoming st.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Lemma within_window i : (i<8)%nat ->
  EdgeRetire.rob_valid st i = 1 -> Z.of_nat i < Done.count st.
Proof.
  intros I M. unfold EdgeRetire.rob_valid in M. apply Z.eqb_eq in M.
  rewrite Reclaim.extract in M by lia.
  assert (T: flag st 58457=true).
  { destruct (flag st 58457) eqn:E;[reflexivity|].
    rewrite (IrqWindow.blocked d st H E),Z.bits_0 in M. discriminate. }
  rewrite (RobGrant.single_mask d st H) in M.
  destruct (CsrIrq.taken st || flag st 58453).
  - assert (i=0%nat) by (do 8 (destruct i;[try reflexivity;discriminate|]);lia).
    subst i. exact (proj2 (RobGrant.window d st H T)).
  - destruct (RobDone.prefix_bit d st H i I M) as [_ Q].
    exact (proj1 (proj1 (proj1 (proj1 (Q i (Nat.le_refl i)))))).
Qed.
Lemma safe : valid st -> bounded st.
Proof.
  intro V. destruct (RobSpan.spec _ _ H) as [N F]. destruct (RobRoom.bounded _ _ H) as [I [T _]].
  unfold RobFree.free in T. unfold valid in V.
  rewrite (Z.mod_small (128-Done.count st) 256) in T by lia.
  unfold bounded,used. split; [|lia]. split; [lia|].
  destruct (RobSpan.count st) as [|n] eqn:C;[lia|].
  pose proof (within_window n ltac:(lia) (proj2 (F n) ltac:(lia))). lia.
Qed.
Lemma step : valid st -> update st = next_count st /\ 0<=next_count st<=128.
Proof.
  intro V. pose proof (safe V) as S. unfold bounded in S. unfold valid in V.
  unfold update,next_count,keep. destruct (flag st 89879);[lia|].
  destruct (flag st 57664) eqn:T.
  - pose proof (RobRoom.branch _ _ H). rewrite (RobRoom.recovered _ _ H T), Z.add_0_r.
    rewrite Z.mod_small by lia. lia.
  - rewrite (Z.mod_small (Done.count st-used st) 256) by lia.
    rewrite Z.mod_small by lia. lia.
Qed.
End Circuit.
Lemma reset_value start env snapshots j :
  DutTrace.legal start env snapshots j ->
  exists b, DutTrace.signal (env j) reset_n_id 1 (Z.b2z b).
Proof.
  intro L. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A D]]].
  destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
  change (0<=z<2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  assert (z=0 \/ z=1) as [-> | ->] by lia; [exists false|exists true]; exact (conj B Z).
Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in valid st /\ bounded st.
Proof.
  intro L. induction j as [|j IH].
  - destruct (Frame.at_edge _ _ _ _ L) as [d H].
    assert (Z:DutTrace.signal (env O) reset_n_id 1 0).
    { destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & A & _). exact A. }
    assert (V:valid (fst (snapshots 1%nat))).
    { unfold valid. rewrite (RobOccupancy.on_trace _ _ _ _ false L Z). lia. }
    exact (conj V (safe _ _ H V)).
  - pose proof (DutEdge.previous _ _ _ _ L) as T. destruct (IH T) as [V _].
    destruct (Frame.at_edge _ _ _ _ T) as [d H].
    destruct (Frame.at_edge _ _ _ _ L) as [d' H'].
    destruct (reset_value _ _ _ _ T) as [b R].
    assert (W:valid (fst (snapshots (S (S j))))).
    { unfold valid. rewrite (RobOccupancy.on_trace _ _ _ _ b L R).
      destruct b; [|lia]. rewrite (proj1 (step _ _ H V)). exact (proj2 (step _ _ H V)). }
    exact (conj W (safe _ _ H' W)).
Qed.
End RobCapacity.
