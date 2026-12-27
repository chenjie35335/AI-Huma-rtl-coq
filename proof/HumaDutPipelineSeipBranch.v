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
From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneWinner HumaDutRobDonePacket
 HumaDutRobDoneCapacity HumaDutRobDoneOccupancy HumaDutRobDoneCursor HumaDutRobDoneHead
 HumaDutInput HumaDutRetire.
From Huma Require Import HumaDutRobDoneRedirect HumaDutRobDoneExecute.
Module PipelineSeipBranch.
Import RobRedirect RobWinner.
Definition idle st:=flag st 236644=false /\ flag st 236673=false.
Lemma clear start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st:=fst (snapshots j) in let next:=fst (snapshots (S j)) in
  idle st -> flag next 236994=false.
Proof.
  intros L st next [A0 B0].
  destruct (flag next 236994) eqn:M;[|reflexivity].
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  destruct (DutEdge.at_edge _ _ _ _ L) as [f [F U]].
  destruct (DutInput.at_edge _ _ _ _ K) as [g [G [A D]]].
  destruct (RobCapacity.reset_value _ _ _ _ K) as [r R].
  assert (Z:PhysicalGuard.read g st 2 r) by exact (eq_trans (A _ _ _ Retire.reset_row) (proj2 R)).
  unfold flag in M.
  rewrite (RobCursor.capture f st next 236994 1 330702 849 1022 309 6 F U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) in M.
  pose proof (RobHead.g g st G 330702 309 6 1 (node 158907) 0 r (Z.b2z (candidates st))
    ltac:(vm_compute;reflexivity) ltac:(lia) Z ltac:(lia)
    ltac:(destruct (candidates st); cbn;lia) (valid_d g st G)) as W.
  rewrite (proj1 (typed g st G 309 6 330702 1 ltac:(vm_compute;auto))) in W.
  unfold word in M. rewrite W in M.
  destruct r;[|discriminate].
  assert (V: candidates st=true) by (destruct (candidates st);[reflexivity|discriminate]).
  unfold candidates in V. destruct (flag st 89879);[discriminate|].
  apply orb_true_iff in V as [Y|Y].
  - pose proof (RobExecute.prerequisite _ _ G true Y) as R0. change (flag st 236673=true) in R0. congruence.
  - pose proof (RobExecute.prerequisite _ _ G false Y) as R0. change (flag st 236644=true) in R0. congruence.
Qed.
End PipelineSeipBranch.
