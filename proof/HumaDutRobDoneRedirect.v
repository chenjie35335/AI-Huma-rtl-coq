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
Module RobRedirect.
Import RobRecover RobWinner.
Definition candidates st :=
  if flag st 89879 then false else b st || a st.
Lemma valid_d d st : observed d st ->
  PhysicalGuard.read d st 158907 (candidates st).
Proof.
  intro H. pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as U.
  assert (N:PhysicalGuard.read d st 158911 (negb (flag st 89879))).
  { apply (compute _ _ H 158911 1 288 206 (VExprUniOp VUniNeg (RV.resize 1 (node 89879)))
      _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in U.
    rewrite U. destruct (flag st 89879);reflexivity. }
  pose proof (gate_and d st H 158907 306 217 53553 158911 _ _
    ltac:(vm_compute;reflexivity) (proj2 (proj2 (selectors _ _ H))) N) as Q.
  unfold candidates. destruct (flag st 89879); [now rewrite andb_false_r in Q|now rewrite andb_true_r in Q].
Qed.
Lemma edge start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st:=fst (snapshots j) in let next:=fst (snapshots (S j)) in
  repair next ->
  DutTrace.signal (env j) reset_n_id 1 1 /\ flag st 89879=false /\
   ((a st=true /\ redirect next=word st 236636) \/ (b st=true /\ redirect next=word st 236665)).
Proof.
  intros L st next [T _].
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  assert (M: flag next 236994=true).
  { destruct (flag next 236994) eqn:X; [reflexivity|].
    now rewrite (RobOccupancy.ordinary d next H X) in T. }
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
  destruct r;[|discriminate]. split;[exact R|].
  assert (V: candidates st=true) by (destruct (candidates st);[reflexivity|discriminate]).
  unfold candidates in V. destruct (flag st 89879);[discriminate|].
  split;[reflexivity|].
  unfold redirect. rewrite (RobCursor.capture f st next 236996 7 330699 849 1024 325 110 F U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
  destruct (good_tap g st G 7 (Tap 53551 83 (Some 44) 322 692)
    ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [B P].
  pose proof (RobHead.g g st G 330699 325 110 7 (tap_expr 7 (Tap 53551 83 (Some 44) 322 692)) 0 true _
    ltac:(vm_compute;reflexivity) ltac:(lia) Z ltac:(lia) B P) as Y.
  rewrite (proj1 (typed g st G 325 110 330699 7 ltac:(vm_compute;auto))) in Y.
  assert (E:word st 330699=RobPacket.target st) by (unfold word;rewrite Y;reflexivity).
  rewrite E. exact (RobPacket.chosen g st G V).
Qed.
End RobRedirect.
