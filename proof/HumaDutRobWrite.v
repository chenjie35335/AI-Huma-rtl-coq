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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank0
  HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutEdgeRetire HumaDutCapture HumaDutCapture0 HumaDutCapture1 HumaDutCapture2
  HumaDutCapture3 HumaDutWb HumaDutWbSelect HumaDutStoreTrace HumaDutPc
  HumaDutCsrTrace HumaDutCsrEvent HumaStore LatestVisibleWrite.
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutPriority HumaDutDest HumaDutDestTrace
  HumaDutLoadTrace HumaDutLoadFetch HumaDutLoadHistory HumaDutLoadAddress.
Import Bus Capture.
From Huma Require Import HumaDutStore HumaDutCommit HumaDutCsrIrq HumaDutLoadCore HumaDutReadRoute
 HumaDutReclaim HumaDutRobFlags HumaDutRobMask HumaDutInterrupt HumaDutWritePath
 HumaDutResultRd HumaDutResultPath HumaDutPrf HumaDutFrame HumaDutNpcEvent HumaDutChecker.
Import LoadLogic.
Module RobWrite.
Definition regno prev i := WB.destination (RobMask.writes prev i) (Dest.dest prev i mod 32).
Definition normal prev st i :=
  regno prev i = WritePath.target prev st i /\
  (regno prev i <> 0 -> Prf.result prev st i = ResultPath.result_value st (ResultPath.chosen st)).
(* The commit filter inhibits ECALL but delegates EBREAK to the decoder. *)
Definition breakpoint prev i :=
  RobFlags.kind prev i = 10 -> RobFlags.on prev i 85 = false \/ Dest.dest prev i = 0.
Definition contract prev st i :=
  if CsrIrq.taken prev then True else
  if CsrIrq.synchronous prev then breakpoint prev i else normal prev st i.
Lemma ebreak d st : Frame.observed d st ->
  flag st 89877 = (RobFlags.kind st 0 =? 10).
Proof.
  intro H. apply (ReadRoute.bit_value d st).
  apply (Frame.compute _ _ H 89877 1 218 289
    (test (tap_expr 5 (RobFlags.row 0 0)) (RV.lit 5 10)) _ ltac:(vm_compute;reflexivity)).
  destruct (good_tap _ _ H 5 (RobFlags.row 0 0) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as [U V].
  unfold test,Frame.ev,RV.resize,RV.cast. cbn [evalExpr]. unfold Frame.ev in V. rewrite V.
  change (NativeStore.value 1 (Z.land ((Z.b2z (pick st 5 (RobFlags.row 0 0) mod 2^5 =? 10) mod 2) mod 2) 1) =
    NativeStore.value 1 (Z.b2z (pick st 5 (RobFlags.row 0 0) =? 10))).
  rewrite (Z.mod_small _ _ U). destruct (_ =? _);reflexivity.
Qed.
Lemma suppressed d prev :
  Frame.observed d prev -> CsrIrq.synchronous prev = true ->
  breakpoint prev 0 -> RobMask.writes prev 0 = false.
Proof.
  intros H S K. unfold CsrIrq.synchronous in S.
  apply andb_true_iff in S as [_ S]. rewrite (ebreak d prev H), (RobFlags.control_logic d prev H) in S.
  unfold RobMask.writes. destruct (RobFlags.exceptions prev 0) eqn:E.
  - now rewrite andb_false_r.
  - cbn [orb] in S. apply Z.eqb_eq in S. destruct (K S) as [-> | ->].
    + reflexivity.
    + rewrite Z.eqb_refl. cbn [negb]. now rewrite andb_false_r.
Qed.
Theorem writeback start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i ->
  CsrIrq.arbitration prev st -> contract prev st i -> WritePath.writeback prev st i.
Proof.
  intros L st prev i E C T. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (DutEdge.previous _ _ _ _ L) as V.
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
  pose proof (Interrupt.selected d st H A) as R.
  rewrite <- (proj1 C) in R.
  pose proof (RobMask.on_trace _ _ _ _ i V I (proj2 (proj2 E))) as W.
  fold prev in W.
  unfold WritePath.writeback,WritePath.actual,WritePath.destination,ResultRd.trapped.
  rewrite W,R. unfold contract in T.
  destruct (CsrIrq.taken prev) eqn:D.
  - unfold RobMask.writes. rewrite D. cbn [negb]. rewrite andb_false_r.
    split;[reflexivity|intro N;exfalso;apply N;reflexivity].
  - rewrite <- (proj2 C D). destruct (CsrIrq.synchronous prev) eqn:B;[|exact T].
    assert (N : word st 99521 <> 0) by (rewrite (proj2 C D) in B;unfold flag in B;apply Z.eqb_eq in B;lia).
    pose proof (proj1 (NpcEvent.trap_slot _ _ _ _ i L I (CsrIrq.event _ _ _ _ L C)
      (or_intror N) (proj2 (proj2 E)))) as U.
    destruct (Frame.at_edge _ _ _ _ V) as [p P].
    rewrite U in T |- *. rewrite (suppressed p prev P B T).
    split;[reflexivity|intro J;exfalso;apply J;reflexivity].
Qed.
End RobWrite.
