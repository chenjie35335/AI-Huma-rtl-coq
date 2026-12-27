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
From Huma Require Import HumaDutCsrPathDispatch HumaDutCsrPathLink HumaDutCsrNormalSlotFields HumaDutCsrNormalIssue.
Module CsrPathRename.
Import ReadZero MatchTree MatchExtract MatchDecodeBus CsrPathFlow CsrPathDecoded CsrPathDispatch.
Lemma read start env s t m j x :
 DutTrace.legal start env s (S t) -> (m<8)%nat ->
 let z:=WbRobOrdinary.packet s t m in let st:=fst (s (S t)) in
 CsrPathField.kind x -> GprOriginMatch.insn z=x -> cut z 8 1=0 -> cut z 109 5=7 ->
 maps st m (word j 16304) ->
 CsrNormalIssue.rob j=RobDispatch.index st m /\ CsrPathLink.fields j x.
Proof.
 intros L I z st K T F R U.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H Y]].
 destruct (Frame.at_edge _ _ _ _ L) as [a A]. fold st in A.
 assert (V:forall e, word st (ren e m)=intended x e).
 { intro e. destruct (layout e m I) as (_&_&_&_&_&_&P).
   pose proof (Capture.capture _ _ _ H Y _ _ _ P) as Q.
   assert (W:word st (ren e m)=wb e (fst (s t)) m) by (destruct e;exact Q).
   rewrite W,<-T. apply (CsrPathDecoded.sent _ _ _ _ _ e (DutEdge.previous _ _ _ _ L) I).
   - change (CsrPathField.kind (GprOriginMatch.insn z)). now rewrite T.
   - exact F.
   - exact R. }
 destruct (certify _ I) as (_&_&_&_&_&_&_&_&X1&X2&X3&X4&X5).
 pose proof (CsrPathDispatch.select _ _ _ A I (V Kind)) as Z.
 pose proof (GprOpIqTree.well_bus _ I) as G.
 pose proof (proj1 (GprOpIqTree.wires _ I)) as W.
 assert (P:forall p,cut (word j 16304) (CsrPathIqFf.start p) (CsrPathIqFf.width p)=
   cut (contents st (GprOpIqTree.bus m)) (CsrPathIqFf.start p) (CsrPathIqFf.width p)).
 { intro p. rewrite (U p). apply GprOpIqPacket.low;destruct p;cbn [CsrPathIqFf.start CsrPathIqFf.width];lia. }
 unfold CsrNormalIssue.rob,CsrPathLink.fields,CsrNormalIssue.cmd,CsrNormalIssue.imm,CsrNormalIssue.immediate,
   CsrNormalIssue.address,CsrNormalSlotFields.incoming.
 change StqWrite.cut with cut.
 specialize (P CsrPathIqFf.Rob) as P1. specialize (P CsrPathIqFf.Addr) as P2.
 specialize (P CsrPathIqFf.Zimm) as P3. specialize (P CsrPathIqFf.Fn) as P4.
 specialize (P CsrPathIqFf.Mode) as P5.
 cbn [CsrPathIqFf.start CsrPathIqFf.width] in P1,P2,P3,P4,P5.
 rewrite P1,P2,P3,P4,P5.
 repeat apply conj.
 - rewrite (extract st _ 19 7 _ _ G ltac:(lia) ltac:(lia) ltac:(rewrite W;lia) X1).
   unfold cut. rewrite StqWrite.cut_zero by lia. reflexivity.
 - rewrite (full _ _ _ 114 3 _ A G ltac:(lia) ltac:(lia) ltac:(rewrite W;lia) X4
    ltac:(rewrite (V Fn3);exact (bitSlice_bounds 12 15 _))). exact (V Fn3).
 - assert (B:0<=word st (id (send (pins m)))<2^32).
   { rewrite Z,(V Imm). pose proof (bitSlice_bounds 15 20 x) as Q.
     change (0<=bitSlice x 15 20<32) in Q. cbn [intended]. lia. }
   rewrite (full _ _ _ 75 32 _ A G ltac:(lia) ltac:(lia) ltac:(rewrite W;lia) X3 B),Z. exact (V Imm).
 - assert (B:0<=word st (ren Mode m)<2^1).
   { rewrite (V Mode). cbn [intended]. destruct (4<=?LoadHistory.funct3 x);cbn;lia. }
   rewrite (full _ _ _ 118 1 _ A G ltac:(lia) ltac:(lia) ltac:(rewrite W;lia) X5 B),(V Mode).
   cbn [intended]. destruct (4<=?LoadHistory.funct3 x);reflexivity.
 - rewrite (full _ _ _ 26 12 _ A G ltac:(lia) ltac:(lia) ltac:(rewrite W;lia) X2
    ltac:(rewrite (V Addr);exact (bitSlice_bounds 20 32 _))). exact (V Addr).
Qed.
End CsrPathRename.
