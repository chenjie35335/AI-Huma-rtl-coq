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
Module GprPositiveAddress.
Import GprOrigin GprOriginCert GprOriginMatch GprPositiveOp GprPositiveLookup.
Definition clear z := StqWrite.cut z 8 1=0.
Definition write_fields z :=
  let r:=bitSlice (insn z) 7 12 in get z Address=r /\ get z Suppress=0 /\ get z Permit=Z.b2z (negb (r=?0)).
Theorem fields start env snapshots j i :
  DutTrace.legal start env snapshots j ->
  let z:=source snapshots j i in writer (insn z mod 128) -> clear z -> write_fields z.
Proof.
  intros L z. exact (GprPositiveReplay.row _ _ _ _ (RobPhysical.index (fst (snapshots j)) i) L).
Qed.
Lemma effect z trap irq :
  write_fields z ->
  GprOrigin.destination z trap irq =
    if trap || irq then 0 else bitSlice (insn z) 7 12.
Proof.
  intros (A & B & C). unfold GprOrigin.destination. rewrite A,B,C.
  set (r:=bitSlice (insn z) 7 12).
  assert (K:0<=r<32) by exact (bitSlice_bounds 7 12 _).
  rewrite (proj2 (Z.ltb_lt _ _) (proj2 K)),(Z.mod_small r 32 K).
  destruct (r=?0) eqn:E;[apply Z.eqb_eq in E;subst r;rewrite E|];destruct trap,irq;reflexivity.
Qed.
Theorem from_packet start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let prev:=fst (snapshots (S j)) in let z:=source snapshots (S j) i in
  writer (insn z mod 128) -> clear z ->
  GprCommit.destination prev i =
    if RobFlags.exceptions prev i || CsrIrq.taken prev then 0 else bitSlice (insn z) 7 12.
Proof.
  intros L I prev z W C. unfold prev.
  rewrite (GprOrigin.exact_destination _ _ _ _ _ L I).
  exact (effect _ _ _ (fields _ _ _ _ _ L W C)).
Qed.
Definition normal prev st i :=
  RobFlags.exceptions prev i=false /\ CsrIrq.taken prev=false /\
  ResultRd.trapped st=false /\ LoadDecode.accepted st=true.
Theorem address start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let prev:=fst (snapshots j) in let st:=fst (snapshots (S j)) in let i:=Slots.slot (env (S j)) in
  let z:=source snapshots j i in let x:=FetchLine.instruction prev i in
  Priority.event (env j) (env (S j)) prev i ->
  PhysicalChecker.matching prev st i -> normal prev st i ->
  encoding (insn z) -> clear z ->
  GprCommit.destination prev i=GprAddr.rd st x /\ GprAddr.rd st x=bitSlice x 7 12.
Proof.
  intros L prev st i z x E M [F [R [T A]]] K C.
  assert (N:z<>0).
  { intro Z. pose proof (writes _ K) as W. rewrite Z in W.
    unfold writer,GprPositivePins.codes in W. change (insn 0 mod 128) with 0 in W. cbn [In] in W. intuition lia. }
  pose proof (proj1 (GprOriginCommit.matching _ _ _ _ L E (or_introl N)) M (or_intror A)) as X.
  change (insn z=x) in X. rewrite <- X,(GprPositiveLookup.address st _ K T A).
  split;[|reflexivity]. pose proof (DutEdge.previous _ _ _ _ L) as P.
  destruct j as [|j].
  { destruct E as [_ [Q _]]. destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & Y & _).
    discriminate (Retire.unique _ _ _ _ _ Q Y). }
  pose proof (from_packet _ _ _ _ i P (proj1 (Slots.on_trace _ _ _ _ L)) (writes _ K) C) as B.
  fold prev z in B. now rewrite F,R in B.
Qed.
Theorem reduce start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let prev:=fst (snapshots j) in let st:=fst (snapshots (S j)) in let i:=Slots.slot (env (S j)) in
  let z:=source snapshots j i in let x:=insn z in
  Priority.event (env j) (env (S j)) prev i ->
  PhysicalChecker.matching prev st i -> normal prev st i ->
  encoding x -> clear z ->
  (GprCommit.contract snapshots j i <->
   (bitSlice x 7 12<>0 -> UValue.write st x (Capture.prior prev i pc pc_in) =
      Some (ExLoadReplay.read snapshots j i))).
Proof.
  intros L prev st i z x E M N K C.
  destruct (address _ _ _ _ L E M N K C) as [D V].
  assert (NZ:z<>0).
  { intro Z. pose proof (writes _ K) as W. unfold x in W. rewrite Z in W.
    unfold writer,GprPositivePins.codes in W. change (insn 0 mod 128) with 0 in W. cbn [In] in W. intuition lia. }
  pose proof (proj1 (GprOriginCommit.matching _ _ _ _ L E (or_introl NZ)) M
    (or_intror (proj2 (proj2 (proj2 N))))) as X.
  unfold GprCommit.contract. cbv zeta. unfold x,z,st,prev,i. rewrite X,D,V. tauto.
Qed.
End GprPositiveAddress.
