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
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutGprOpFlow HumaDutGprOpRaw HumaDutGprOpPins HumaDutGprLastImmRaw HumaDutGprLastImmPins
 HumaDutGprLastNormal HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeEval HumaDutStqFastTypeGate HumaDutExAlu.

From Huma Require Import HumaDutLoadHistory HumaDutStqFastTypeFlow HumaDutPc HumaDutCsrPathId HumaDutCsrPathFlow HumaDutCsrPathRaw HumaDutCsrPathField HumaDutCsrNormalImmediate HumaDutNpcDeepFormats HumaDutNpcDeepDecode HumaDutNpcDeepPins.

From Huma Require Import HumaDutGprIqHistory HumaDutCsrPathDecoded HumaDutRobDoneDispatch HumaDutGprOpIqTree
 HumaDutGprOpIqPacket HumaDutGprOpIqRoute HumaDutCsrPathIqFf HumaDutCsrPathIq.
From Huma Require Import HumaDutCsrPathDispatch HumaDutNpcDeepSrcFlow HumaDutCsrPathIqSrcRead HumaDutStqFastTypeQBDTag HumaDutCsrPathIqEnReplay.
Module CsrPathIqEnRoute.
Import ReadZero MatchTree MatchExtract MatchDecodeBus CsrPathFlow CsrPathDispatch.
Module En:=NpcDeepSrcFlow.
Definition hi:=StqFastTypeQBDTag.high.
Definition lo:=StqFastTypeQBDTag.low.
Definition dest i:=L (CsrPathIqSrcRead.enables i) 67 (nth i [444;464;484;504;524;544;564;582]%nat 0%nat).
Lemma wires i:(i<8)%nat ->
 id (hi i)=En.ren En.Src i /\
 drives (dest i) 2 (VExprCond (op (lane (pins i))) (RV.lit 2 0) (join 2 1 (op (hi i)) (op (lo i)))).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split|]);lia. Qed.
Lemma select d st i : observed d st -> (i<8)%nat -> word st (ren Kind i)=7 ->
 word st (En.ren En.Src i)=1 -> cut (word st (CsrPathIqSrcRead.enables i)) 1 1=1.
Proof.
 intros H I X.
 destruct (certify _ I) as (W&A&B&C&D&E&Y&Z0&_).
 pose proof (proj2 (PhysicalPc.get d st H _ _ _ _ W)) as R. change (rd d st (ren Kind i)=value 5 (word st (ren Kind i))) in R. rewrite X in R.
 set (p:=pins i) in *. fold p in C,Z0.
 assert (J:PhysicalGuard.read d st (id (jump p)) false).
 { apply (compute _ _ H _ _ _ _ _ _ A). unfold ev,op,node,RV.resize,RV.cast.
   cbn [evalExpr sfbits]. unfold rd in R. change (id (ty i)) with (ren Kind i). now rewrite R. }
 assert (K:PhysicalGuard.read d st (id (branch p)) false).
 { apply (compute _ _ H _ _ _ _ _ _ B). unfold ev,op,node,RV.resize,RV.cast.
   cbn [evalExpr sfbits]. unfold rd in R. change (id (ty i)) with (ren Kind i). now rewrite R. }
 assert (M:PhysicalGuard.read d st (id (lane p)) false).
 { apply (compute _ _ H _ _ _ _ _ _ C). unfold ev,join,op,node,RV.resize,RV.cast.
   cbn [evalExpr sfbits]. unfold PhysicalGuard.read in J,K. unfold rd in J,K. now rewrite J,K. }
 intro U. destruct (wires _ I) as [Q V]. rewrite <-Q in U.
 destruct (StqFastTypeQBDTag.pins _ I) as (T1&T2&_).
 pose proof (tap_bit _ _ H _ _ _ T1) as X1. pose proof (tap_bit _ _ H _ _ _ T2) as X2.
 unfold hi in U. unfold flag in X1. rewrite U in X1.
 assert (O:good d st 2 (op (dest i)) (if flag st (id (lo i)) then 3 else 2)).
 { split;[destruct (flag _ _);lia|].
   apply (compute _ _ H _ _ _ _ _ _ V).
   unfold ev,join,op,node,RV.resize,RV.cast,hi,lo. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in M,X1,X2. fold p. rewrite M,X1,X2. destruct (flag st (id (StqFastTypeQBDTag.low i)));reflexivity. }
 change (cut (word st (id (dest i))) 1 1=1). rewrite (MatchFtqBus.same _ _ _ _ _ O).
 destruct (flag _ _);reflexivity.
Qed.
Lemma sent init env s t i:
 DutTrace.legal init env s (S t) -> (i<8)%nat -> let z:=WbRobOrdinary.packet s t i in
 cut z 109 5=7 -> cut z 8 1=0 ->
 cut (word (fst(s(S t))) (CsrPathIqSrcRead.enables i)) 1 1=1.
Proof.
 intros L I z K F. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (DutEdge.at_edge _ _ _ _ L) as [u [G U]].
 apply (select _ _ _ H I).
 - destruct (CsrPathFlow.layout Kind i I) as (_&_&_&_&_&_&FF). exact (eq_trans (Capture.capture _ _ _ G U _ _ _ FF) K).
 - destruct (En.layout En.Src i I) as (_&_&_&_&_&_&FF).
   exact (eq_trans (Capture.capture _ _ _ G U _ _ _ FF) (CsrPathIqEnReplay.sent _ _ _ _ i (DutEdge.previous _ _ _ _ L) I K F)).
Qed.
End CsrPathIqEnRoute.
