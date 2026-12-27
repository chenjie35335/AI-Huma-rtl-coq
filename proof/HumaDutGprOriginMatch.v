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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained HumaDutWbRobAlloc
 HumaDutMatchTree HumaDutMatchDispatch HumaDutMatchMux HumaDutMatchRoutes HumaDutMatchLatch
 HumaDutMatchPath HumaDutStqWrite HumaDutCapture.
From Huma Require Import HumaDutGprOriginCert HumaDutGprOriginEdge HumaDutWbRobOrigin.
From Huma Require Import HumaDutGprCommit HumaDutWb HumaDutRobMask HumaDutRobFlags
 HumaDutCsrIrq HumaDutRobDoneIndex HumaDutRobDoneBase HumaDutRobDoneCursor HumaDutRobDonePort
 HumaDutRobDonePhysical HumaDutSqNextFields HumaDutSqNextEntries HumaDutGprOriginDispatch
 HumaDutWbRobCapture HumaDutMatchHistory HumaDutMatchReplay HumaDutMatchWrite.
From Huma Require Import HumaDutGprOrigin HumaDutMatchRead HumaDutMatchMux HumaDutMatchPort
  HumaDutFetchLine HumaDutCapture0 HumaDutPriority HumaDutChecker HumaDutLoadDecode.
Module GprOriginMatch.
Import GprOrigin.
Lemma enables :
  map (fun t => id (WbRobRest.alloc t)) WbRobEdge.tails =
  map (fun r => id (MatchWrite.enable r)) MatchHistory.rows.
Proof. vm_compute;reflexivity. Qed.
Local Opaque MatchHistory.rows WbRobEdge.tails.
Lemma same n r st : nth_error MatchHistory.rows n = Some r ->
 WbRobEdge.replaced st n = flag st (id (MatchWrite.enable r)).
Proof.
  intro R. assert (N:(n<128)%nat).
  { rewrite <- MatchReplay.sized. apply nth_error_Some. rewrite R. discriminate. }
  pose proof (nth_error_map (fun t => id (WbRobRest.alloc t)) n WbRobEdge.tails) as T.
  rewrite enables,nth_error_map,R,(nth_error_nth' WbRobEdge.tails WbRobEdge.dummy N) in T.
  cbn [option_map] in T. injection T as T.
  unfold WbRobEdge.replaced,WbRobCapture.reuse,WbRobEdge.entry. now rewrite <- T.
Qed.
Definition insn z := StqWrite.cut z 180 32.
Lemma packet snapshots k n r : nth_error MatchHistory.rows n = Some r ->
  MatchReplay.trace snapshots k n r = insn (replay snapshots k n).
Proof.
  intro R. induction k as [|k IH];[reflexivity|].
  destruct k as [|t];[reflexivity|].
  cbn [MatchReplay.trace replay]. unfold MatchReplay.at_cycle in *.
  rewrite (same _ _ _ R).
  destruct (flag (fst (snapshots (S t))) PhysicalGuard.running);[|reflexivity].
  destruct (flag (fst (snapshots (S t))) (id (MatchWrite.enable r)));[|exact IH].
  unfold packet_at,MatchReplay.input_packet,WbRobOrigin.choice,MatchReplay.at_cycle.
  destruct (MatchMux.chosen (fst (snapshots (S t))) (MatchPath.route n));reflexivity.
Qed.
Theorem dispatched start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let st:=fst (snapshots (S j)) in
  Z.to_nat (MatchRead.robid st i) = RobPhysical.index st i ->
  MatchReplay.dispatched snapshots (S j) i = insn (source snapshots (S j) i).
Proof.
  intros L I st E. unfold MatchReplay.dispatched,source,MatchReplay.at_cycle. fold st.
  rewrite E. destruct (nth_error MatchHistory.rows (RobPhysical.index st i)) as [r|] eqn:R.
  - exact (packet _ _ _ _ R).
  - apply nth_error_None in R. rewrite MatchReplay.sized in R.
    pose proof (proj1 (RobPort.coordinates st i (RobCursor.on_trace _ _ _ _ L) I)) as N.
    unfold RobPhysical.index in R. lia.
Qed.
End GprOriginMatch.
