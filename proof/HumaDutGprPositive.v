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
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
Module GprPositive.
Import GprOrigin GprOriginCert GprOriginMatch GprPositiveOp GprPositiveLookup GprPositiveAddress.
Lemma no_fault start env s j i :
  DutTrace.legal start env s j -> (i<8)%nat -> RobFlags.exceptions (fst (s j)) i=false ->
  clear (source s j i).
Proof.
  destruct j;[reflexivity|]. intros L I F. exact (StqFastTypePf.clean _ _ _ _ _ L I F).
Qed.
Theorem destination start env s j i :
  DutTrace.legal start env s (S j) -> (i<8)%nat ->
  let prev:=fst (s (S j)) in let z:=source s (S j) i in
  writer (insn z mod 128) ->
  GprCommit.destination prev i =
    if RobFlags.exceptions prev i || CsrIrq.taken prev then 0 else bitSlice (insn z) 7 12.
Proof.
  intros L I prev z W.
  destruct (RobFlags.exceptions prev i) eqn:F.
  - unfold prev. rewrite (GprOrigin.exact_destination _ _ _ _ _ L I).
    unfold GprOrigin.destination. fold prev. rewrite F. destruct (_ =? 1);reflexivity.
  - pose proof (from_packet _ _ _ _ _ L I W (no_fault _ _ _ _ _ L I F)) as A. fold prev z in A.
    now rewrite F in A.
Qed.
Theorem address start env s j :
  DutTrace.legal start env s (S j) ->
  let prev:=fst (s j) in let st:=fst (s (S j)) in let i:=Slots.slot (env (S j)) in
  let z:=source s j i in let x:=FetchLine.instruction prev i in
  Priority.event (env j) (env (S j)) prev i ->
  PhysicalChecker.matching prev st i -> normal prev st i ->
  encoding (insn z) ->
  GprCommit.destination prev i=GprAddr.rd st x /\ GprAddr.rd st x=bitSlice x 7 12.
Proof.
  intros L prev st i z x E M N K.
  exact (GprPositiveAddress.address _ _ _ _ L E M N K
    (no_fault _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L)) (proj1 N))).
Qed.
Theorem reduce start env s j :
  DutTrace.legal start env s (S j) ->
  let prev:=fst (s j) in let st:=fst (s (S j)) in let i:=Slots.slot (env (S j)) in
  let x:=insn (source s j i) in
  Priority.event (env j) (env (S j)) prev i ->
  PhysicalChecker.matching prev st i -> normal prev st i ->
  encoding x ->
  (GprCommit.contract s j i <->
   (bitSlice x 7 12<>0 -> UValue.write st x (Capture.prior prev i pc pc_in) =
      Some (ExLoadReplay.read s j i))).
Proof.
  intros L prev st i x E M N K.
  exact (GprPositiveAddress.reduce _ _ _ _ L E M N K
    (no_fault _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L)) (proj1 N))).
Qed.
Lemma needs prev st i n :
  GprCommit.destination prev i=GprAddr.rd st (FetchLine.instruction prev i) ->
  GprAddr.needs prev st i n.
Proof.
  intro D. unfold GprAddr.needs. cbv zeta. rewrite <- D. unfold GprCommit.destination.
  destruct (Nat.eqb n 67);[apply WB.writes_iff|]. unfold WB.destination.
  destruct (RobMask.writes prev i);[reflexivity|contradiction].
Qed.
Theorem on_trace start env s j n :
  DutTrace.legal start env s (S j) ->
  let prev:=fst (s j) in let st:=fst (s (S j)) in let i:=Slots.slot (env (S j)) in
  (67<=n<=68)%nat ->
  (Priority.event (env j) (env (S j)) prev i -> CsrIrq.taken prev=false ->
    RobFlags.exceptions prev i=false /\ ResultRd.trapped st=false /\ LoadDecode.accepted st=true /\
    PhysicalChecker.matching prev st i /\ encoding (insn (source s j i))) ->
  PhysicalEvent.passes st n.
Proof.
  intros L prev st i N H. refine (GprSplit.on_trace _ _ _ _ n L ltac:(lia) _).
  intros E R. cbv zeta. rewrite (proj2 (Nat.leb_gt n 66) ltac:(lia)),(proj2 (Nat.leb_le n 68) ltac:(lia)).
  destruct (H E R) as (F & T & A & M & K).
  exact (needs _ _ _ _ (proj1 (address _ _ _ _ L E M (conj F (conj R (conj T A))) K))).
Qed.
End GprPositive.
