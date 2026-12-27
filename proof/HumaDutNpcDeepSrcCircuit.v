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
From Huma Require Import HumaDutNpcDeepSrcPins HumaDutNpcDeepSrcFlow HumaDutNpcDeepSrcLatch HumaDutNpcDeepIqTree HumaDutNpcDeepIqBranch HumaDutMatchFtqLogic.
Module NpcDeepSrcCircuit.
Import ReadZero NpcDeepIqBranch NpcDeepSrcPins MatchExtract.
Section Gates.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma bits i : (i<8)%nat ->
 let v:=NpcDeepFlow.rb NpcDeepFlow.Kind st i in
 B (id (jump (lane i))) ((v=?1)||(v=?2)) /\ B (id (jalr (lane i))) (v=?2).
Proof.
 intros I v. destruct (coords _ I) as [K B].
 assert (C:verify (WbRobMask.cache ps) (lane i)=true) by
   (apply (proj1 (forallb_forall _ _) certified);apply nth_In;exact I).
 unfold verify in C. rewrite !andb_true_iff in C. destruct C as (((U&A)&D)&T).
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (GprPositiveMask.width _ _ _ U)) as V.
 assert (F:v=word st (id (kind (lane i)))).
 { unfold v,NpcDeepFlow.rb. rewrite <- K. change (bitSlice (word st (id (kind (lane i)))) 0 5=word st (id (kind (lane i)))).
   rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. exact (Z.mod_small _ _ (proj1 V)). }
 rewrite F.
 pose proof (equal _ _ H _ 5 _ _ _ 1 (GprPositiveMask.extract _ _ _ _ A) V
  ltac:(split;[lia|reflexivity])) as J.
 pose proof (equal _ _ H _ 5 _ _ _ 2 (GprPositiveMask.extract _ _ _ _ D) V
  ltac:(split;[lia|reflexivity])) as Q.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ T) J Q) as S.

 exact (conj S Q).
Qed.
Lemma gates i : (i<8)%nat -> routed d st ->
 let v:=NpcDeepFlow.rb NpcDeepFlow.Kind st i in
 v=1 \/ v=2 ->
 NpcDeepSrcLatch.safe v (NpcDeepSrcFlow.rb NpcDeepSrcFlow.Src st i) ->
 (cut (word st (id (pair (row i)))) 0 1=?1)=(v=?2).
Proof.
 intros I U v J A.
 destruct (pins _ I) as (K & E & D & F & M & N & T & _).
 destruct (bits _ I) as [Y R]. fold v in Y,R.
 replace ((v=?1)||(v=?2)) with true in Y by (destruct J as [->| ->];reflexivity).
 pose proof (tap_bit _ _ H _ _ _ E) as X.
 pose proof (tap_bit _ _ H _ _ _ D) as W.
 assert (S:B (id (sel (row i))) (v=?2)).
 { apply (compute _ _ H _ _ _ _ _ _ F). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in X,R. rewrite R,X.
   destruct J as [J|J];[|rewrite J;reflexivity].
   specialize (A J).
   change (cut (word st (NpcDeepSrcFlow.ren NpcDeepSrcFlow.Src i)) 0 1=0) in A.
   rewrite <- K in A.
   pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ E)) as Z0.
   unfold cut in A. rewrite StqWrite.cut_zero,(Z.mod_small _ _ Z0) in A by lia.
   unfold flag. rewrite A,J. reflexivity. }
 destruct (U _ _ _ N) as [u L].
 assert (P:B (id (mid (row i))) (v=?2)).
 { apply (compute _ _ H _ _ _ _ _ _ M). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in S,Y. unfold rd in L. rewrite S,Y,L. destruct (v=?2);reflexivity. }
 assert (G:good d st 2 (op (pair (row i))) (Z.b2z (v=?2))).
 { split;[destruct (v=?2);cbn;lia|].
   apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,join,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in W,X,Y,P. rewrite W,X,Y,P.
   destruct (v=?2), (flag st (id (en (row i)))), (flag st (id (rdflag (row i))));reflexivity. }
 rewrite (MatchFtqBus.same _ _ _ _ _ G). destruct (v=?2);reflexivity.
Qed.
End Gates.
End NpcDeepSrcCircuit.
