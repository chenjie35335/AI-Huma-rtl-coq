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
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket HumaDutNpcDeepLane4 HumaDutNpcDeepLane5
  HumaDutNpcDeepLane13 HumaDutNpcDeepLane14 HumaDutNpcDeepLane15 HumaDutNpcNextOther
  HumaDutNpcNextLowTable HumaDutWbRobMask.
From Huma Require Import HumaDutNpcDeepPulse.
Module NpcDeepQuiet.
Import ReadZero NpcDeepGate NpcDeepPacket NpcNextOther NpcNextOrigin NpcDeepPulse.
Section Run.
Variables (start:State) (env:nat->State) (snapshots:nat->IFF) (j:nat).
Hypothesis L:DutTrace.legal start env snapshots (S j).
Let st:=fst (snapshots (S j)).
Lemma excluded p s z :
  checked_path p -> one (WbRobMask.cache pages) p s z -> writes st s=false.
Proof.
  intros T. unfold one,writes. destruct (ctrl s) as [g|];[|tauto].
  intros [E [A B]]. unfold WbRobMask.shape in A. unfold WbRobMask.eqn_at in B.
  rewrite WbRobMask.cache_ok in A,B.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (NpcDeepPacket.excluded _ _ _ _ _ L T) as R.
  destruct (proj1 T) as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Y).
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ B
    (tap_bit _ _ H _ _ _ (width_of _ _ _ Y)) (tap_bit _ _ H _ _ _ A)) as X.
  unfold st. rewrite E,(ReadRoute.bit_value _ _ _ _ X).
  destruct (flag (fst (snapshots (S j))) (id (completed (flow p)))) eqn:W.
  - rewrite (R W), andb_false_r. reflexivity.
  - reflexivity.
Qed.
Lemma quiet ps ss zs :
  Forall checked_path ps -> line (WbRobMask.cache pages) ps ss zs ->
  forall s, In s ss -> writes st s=false.
Proof.
  intros T. revert ss zs. induction T as [|p ps T D IH]; intros [|s ss] [|z zs] G t I0;
    try contradiction; try discriminate.
  destruct I0 as [<-|I0].
  - exact (excluded _ _ _ T (proj1 G)).
  - exact (IH ss zs (proj2 G) _ I0).
Qed.
Lemma all_rows rs zs :
  grid (WbRobMask.cache pages) rs zs -> forall r, In r rs ->
  forall s, In s (filter direct (nodes r)) -> writes st s=false.
Proof.
  revert zs. induction rs as [|r rs IH]; intros [|z zs] G t I0;try contradiction;try discriminate.
  destruct I0 as [<-|I0].
  - exact (quiet _ _ _ accepted_lanes (proj1 G)).
  - exact (IH zs (proj2 G) _ I0).
Qed.
Theorem lower_exact n : lower st n = residual st n.
Proof.
  unfold lower,residual. destruct (nth_error NpcNextLowTable.table n) as [r|] eqn:V;[|reflexivity].
  pose proof (all_rows _ _ connected r (nth_error_In _ _ V)) as K.
  assert (B:forall ss, (forall s, In s (filter direct ss) -> writes st s=false) ->
    existsb (writes st) ss = existsb (writes st) (filter NpcDeepPulse.keep ss)).
  { induction ss as [|s ss IH];intro P;[reflexivity|].
    unfold NpcDeepPulse.keep. cbn [existsb filter] in *. destruct (direct s) eqn:D.
    - rewrite (P s (or_introl eq_refl)). apply IH. intros t U. apply P. right. exact U.
    - change (writes st s || existsb (writes st) ss = writes st s || existsb (writes st) (filter NpcDeepPulse.keep ss)).
      rewrite (IH P). reflexivity. }
  exact (B _ K).
Qed.
End Run.
End NpcDeepQuiet.
