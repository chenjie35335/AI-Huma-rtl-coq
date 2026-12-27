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
From Huma Require Import HumaDutCsrPathMarkerCert HumaDutCsrPathMarkerEdge HumaDutCsrPathMarkerDispatch
 HumaDutGprOrigin HumaDutStateNextRelease HumaDutStateNextRetiredTag HumaDutStateNextPushEvent HumaDutStateNextPushIndex.
Module CsrPathMarkerReplay.
Import GprOriginCert GprOrigin CsrPathMarkerCert CsrPathMarkerEdge CsrPathMarkerDispatch.
Definition marker z:=StqWrite.cut z 132 1.
Theorem history start env snapshots j n :
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  stored (fst (snapshots (S j))) n = marker (replay snapshots (S j) n).
Proof.
  induction j as [|j IH];intros L N;pose proof (DutEdge.previous _ _ _ _ L) as Q;
    rewrite (capture _ _ _ _ _ L N).
  - rewrite (first _ _ _ Q). reflexivity.
  - rewrite (incoming_field _ _ _ _ _ Q N),(IH Q N).
    cbn [replay]. destruct (flag (fst (snapshots (S j))) PhysicalGuard.running);[|reflexivity].
    destruct (WbRobEdge.replaced (fst (snapshots (S j))) n);[|reflexivity].
    unfold selected_value,packet_at. destruct (WbRobOrigin.choice (fst (snapshots (S j))) n);
      [reflexivity|reflexivity].
Qed.
Theorem read start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  StqWrite.cut (word (fst (snapshots (S j))) (Dest.row i)) 87 1 =
    marker (source snapshots (S j) i).
Proof.
  intros L I. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (RobCursor.on_trace _ _ _ _ L) as V.
  rewrite (RobPhysical.read _ _ _ H V I). unfold source.
  set (st := fst (snapshots (S j))). set (n:=RobPhysical.index st i).
  assert (N:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ V I)).
  rewrite <- (history _ _ _ _ _ L N).
  assert (A:(n mod 8 < 8)%nat) by (apply Nat.mod_upper_bound;lia).
  assert (B:(n/8 < 16)%nat) by (apply Nat.div_lt_upper_bound;lia).
  exact (SqNextFields.read d st H (n mod 8) (n/8) 87 (CsrPathMarkerCert.key n) 1 A B eq_refl).
Qed.
Theorem nonmove start env s j i:DutTrace.legal start env s (S j) -> (i<8)%nat ->
 RobFlags.on (fst(s (S j))) i 87=false -> marker (source s (S j) i)=0.
Proof.
 intros L I E. rewrite <- (read _ _ _ _ _ L I).
 change ((StqWrite.cut (word (fst(s (S j))) (Dest.row i)) 87 1=?1)=false) in E.
 apply Z.eqb_neq in E. pose proof (bitSlice_bounds 87 88 (word (fst(s (S j))) (Dest.row i))) as B.
 change (0<=StqWrite.cut (word (fst(s (S j))) (Dest.row i)) 87 1<2) in B. lia.
Qed.
End CsrPathMarkerReplay.
