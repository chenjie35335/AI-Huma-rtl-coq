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
From Huma Require Import HumaDutGprOpPins HumaDutGprLastImmPins HumaDutStqFastTypeFlow.
From Huma Require Import HumaDutGprOpFlow HumaDutNpcDeepDecode HumaDutNpcDeepPins.
From Huma Require Import HumaDutNpcDeepFlow HumaDutCsrPathId HumaDutGprLastImmPins.
From Huma Require Import HumaDutPipelineField.
Module CsrPathFlow.
Import MatchTree MatchExtract MatchPipe MatchDecodeBus.
Inductive part := Kind | Fn3 | Imm | Mode | Addr.
Definition length e:=match e with Kind=>5|Fn3=>3|Imm=>32|Mode=>1|Addr=>12 end.
Definition dpos e:=match e with Kind=>113|Fn3=>103|Imm=>64|Mode=>107|Addr=>15 end.
Definition rpos e:=match e with Kind=>109|Fn3=>97|Imm=>58|Mode=>101|Addr=>9 end.
Definition raw e i:=match e with Kind=>StqFastTypeFlow.raw i|Fn3=>id (GprOpPins.f3 (GprOpPins.pin i))|Imm=>id (NpcDeepDecode.imm (NpcDeepPins.pin i))
 | Mode=>id (GprLastImmPins.out (GprLastImmPins.pin i)) | Addr=>id (CsrPathId.addr i) end.
Definition dec e i:=dkey i + match e with Kind=>9|Fn3=>5|Imm=>8|Mode=>20|Addr=> -4 end.
Definition ren e i:=rkey i + match e with Kind=>12|Fn3=>5|Imm=>8|Mode=>24|Addr=> -5 end.
Definition off e i := high i-146+dpos e.
Definition feeds e i :=
 let a:=decode_stage i in let b:=rename_stage i in let w:=length e in
 seek bus (off e i) w=Some (output_key i,dpos e) /\
 seek (fresh a) (dpos e) w=Some (raw e i,0) /\ seek (stale a) (dpos e) w=Some (dec e i,0) /\
 seek (fresh b) (rpos e) w=Some (dec e i,0) /\ seek (stale b) (rpos e) w=Some (ren e i,0) /\
 d_ff i w (dec e i) (off e i) /\ MatchPipeEdge.r_ff w (ren e i) i (rpos e).
Lemma layout e i : (i<8)%nat -> feeds e i.
Proof. intro I. destruct e;
 [exact (NpcDeepFlow.layout NpcDeepFlow.Kind i I)|exact (NpcDeepFlow.layout NpcDeepFlow.Fn3 i I)|
 exact (NpcDeepFlow.layout NpcDeepFlow.Imm i I)|exact (GprOpFlow.layout GprOpFlow.SrcImm i I)|].
 do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition db e st i := slice st (single (dec e i)) (length e).
Definition rb e st i := slice st (single (ren e i)) (length e).
Definition wb e st i := cut (word st (in_key i)) (rpos e) (length e).
Lemma latchD start env s j i e :
  DutTrace.legal start env s (S j) -> (i<8)%nat ->
  let st:=fst (s j) in db e (fst (s (S j))) i =
    if powered (env j) then if take_decode st then slice st (single (raw e i)) (length e) else db e st i else 0.
Proof.
 intros L I. destruct (layout e i I) as (A&B&C&_&_&F&_).
 exact (PipelineField.decode _ _ _ _ _ (dpos e) (length e) (raw e i) (dec e i) L I
   ltac:(destruct e;cbn [dpos];lia) ltac:(destruct e;cbn [length];lia)
   ltac:(destruct e;cbn [dpos length];lia) A B C F).
Qed.
Lemma latchR start env s j i e :
  DutTrace.legal start env s (S j) -> (i<8)%nat ->
  rb e (fst (s (S j))) i = wb e (fst (s j)) i.
Proof.
  intros L I. destruct (DutEdge.at_edge _ _ _ _ L) as [v [G U]].
  destruct (layout e _ I) as (_&_&_&_&_&_&T).
  exact (MatchPipeEdge.capture _ _ _ _ _ _ _ _ _ _ _ _ G U T ltac:(lia)).
Qed.
Lemma dispatch start env s j i e :
  DutTrace.legal start env s j -> (i<8)%nat ->
  let st:=fst (s j) in wb e st i =
  if powered (env j) then if take_rename st then db e st i else rb e st i else 0.
Proof.
 intros L I. destruct (layout e i I) as (_&_&_&A&B&_).
 exact (PipelineField.rename _ _ _ _ _ (rpos e) (length e) (dec e i) (ren e i) L I
   ltac:(destruct e;cbn [rpos];lia) ltac:(destruct e;cbn [length];lia)
   ltac:(destruct e;cbn [rpos length];lia) A B).
Qed.
End CsrPathFlow.
