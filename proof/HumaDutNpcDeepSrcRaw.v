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
From Huma Require Import HumaDutNpcDeepVector HumaDutNpcDeepInverse HumaDutNpcDeepRaw
  HumaDutNpcDeepFlow HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeGate
  HumaDutStqFastTypeAlu HumaDutStqFastTypeLink HumaDutGprOriginMatch HumaDutNpcDeepFormats
  HumaDutNpcNextDirect HumaDutNpcNextIndirect HumaDutMatchRoutes HumaDutLoadHistory.
From Huma Require Import HumaDutNpcDeepSrcFlow HumaDutNpcDeepBundle HumaDutStqFastTypeEval HumaDutMatchFtqLogic.
Module NpcDeepSrcRaw.
Import ReadZero NpcDeepVector StqFastTypeTree StqFastTypeGate StqFastTypeEval.
Lemma circuit i : (i<8)%nat -> let x:=StqFastTypePins.port i in
 drives (NpcDeepSrcFlow.pin i) 1 (VExprBinOp VBinBAnd
   (tap_expr 1 (t (root (bits x)) 22 15)) (op (valid x))).
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Lemma jal d st i : observed d st -> (i<8)%nat ->
 word st (id (raw (StqFastTypePins.port i)))=1 ->
 word st (id (NpcDeepSrcFlow.pin i))=0.
Proof.
 intros H I E1.
 set (x:=StqFastTypePins.port i) in *. set (q:=queue x). set (k:=code st q).
 assert (C:NpcDeepInverse.branch (word st (id (raw x)))=true) by (rewrite E1;reflexivity).
 destruct (NpcDeepInverse.decode _ _ _ H I C) as [K A0]. fold x q k in K,A0.
 pose proof (proj1 (NpcDeepRaw.fields _ _ _ H I K A0)) as F. fold x q k in F.
 assert (J:k=111).
 { rewrite E1 in F. destruct K as [B|[B|B]];rewrite B in F;[discriminate F|discriminate F|exact B]. }
 destruct (StqFastTypePins.each _ I) as (Q & T & A & D & _).
 fold x q in Q,T,A,D.
 destruct (NpcDeepVector.vector _ _ H _ Q _ T) as (z & P & O).
 destruct (NpcDeepVector.wires _ _ I K) as [L0 M0].
 fold x q k in L0,M0,O. specialize (O L0). rewrite M0 in O.
 pose proof (MatchFtqBus.same _ _ _ _ _ P) as E.
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 assert (B:Z.testbit (word st (id (root (bits x)))) 15=false).
 { apply (f_equal (fun v=>Z.testbit v 15)) in O. cbv beta in O. unfold observe in O.
   rewrite !Z.land_spec,J in O. rewrite E. change (Z.testbit z 15 && true=false) in O.
   now rewrite andb_true_r in O. }
 pose proof (GprPositiveBit.tap _ _ H _ 22 15 _ U ltac:(lia) ltac:(lia) B) as Y.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ A)) as V.
 assert (G:PhysicalGuard.read d st (id (NpcDeepSrcFlow.pin i)) false).
 { apply (compute _ _ H _ _ _ _ _ _ (circuit _ I)).
   unfold ev,RV.resize,RV.cast,op,node in *. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in V. fold x. rewrite Y,V. destruct (flag st (id (valid x)));reflexivity. }
 apply (MatchFtqBus.same d st _ 1 0). split;[lia|exact G].
Qed.
End NpcDeepSrcRaw.
