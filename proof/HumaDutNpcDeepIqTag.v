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
From Huma Require Import HumaDutNpcDeepIqTagCert HumaDutNpcDeepIqTagEdge HumaDutWbRobOrigin.
From Huma Require Import HumaDutGprCommit HumaDutWb HumaDutRobMask HumaDutRobFlags
 HumaDutCsrIrq HumaDutRobDoneIndex HumaDutRobDoneBase HumaDutRobDoneCursor HumaDutRobDonePort
 HumaDutRobDonePhysical HumaDutSqNextFields HumaDutSqNextEntries HumaDutNpcDeepIqTagDispatch
 HumaDutWbRobCapture HumaDutMatchHistory HumaDutMatchReplay HumaDutMatchWrite.
From Huma Require Import HumaDutGprOrigin.
Module NpcDeepIqTag.
Import GprOrigin.
Import NpcDeepIqTagCert NpcDeepIqTagEdge NpcDeepIqTagDispatch.
Definition get z a := StqWrite.cut z (src a) (width a).
Lemma zero a : get 0 a = 0.
Proof. destruct a;reflexivity. Qed.
Theorem history start env snapshots j n a :
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  stored (fst (snapshots (S j))) n a = get (replay snapshots (S j) n) a.
Proof.
  induction j as [|j IH];intros L N;pose proof (DutEdge.previous _ _ _ _ L) as Q;
    rewrite (capture _ _ _ _ _ _ L N).
  - rewrite (first _ _ _ Q). symmetry. apply zero.
  - rewrite (incoming_field _ _ _ _ _ _ Q N),(IH Q N).
    cbn [replay]. destruct (flag (fst (snapshots (S j))) PhysicalGuard.running);[|symmetry;apply zero].
    destruct (WbRobEdge.replaced (fst (snapshots (S j))) n);[|reflexivity].
    unfold selected_value,packet_at. destruct (WbRobOrigin.choice (fst (snapshots (S j))) n);
      [reflexivity|symmetry;apply zero].
Qed.
Theorem read start env snapshots j i a :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  StqWrite.cut (word (fst (snapshots (S j))) (Dest.row i)) (off a) (width a) =
    get (source snapshots (S j) i) a.
Proof.
  intros L I. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (RobCursor.on_trace _ _ _ _ L) as V.
  rewrite (RobPhysical.read _ _ _ H V I). unfold source.
  set (st := fst (snapshots (S j))). set (n:=RobPhysical.index st i).
  assert (N:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ V I)).
  rewrite <- (history _ _ _ _ _ a L N).
  assert (A:(n mod 8 < 8)%nat) by (apply Nat.mod_upper_bound;lia).
  assert (B:(n/8 < 16)%nat) by (apply Nat.div_lt_upper_bound;lia).
  exact (SqNextFields.read d st H (n mod 8) (n/8) (off a) (key n a) (width a) A B
    ltac:(destruct a;reflexivity)).
Qed.
End NpcDeepIqTag.
