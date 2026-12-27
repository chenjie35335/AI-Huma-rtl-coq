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
Module CsrPathDispatch.
Import ReadZero MatchTree MatchExtract MatchDecodeBus CsrPathFlow CsrPathDecoded.
Record controls:=Controls {send:link; lane:link; other:link; zimm:link; jump:link; branch:link}.
Definition taps:=[
 Controls (L 276597 67 445) (L 276598 17 343) (L 223087 2 435) (L 235514 848 873) (L 276600 2 428) (L 276599 2 427);
 Controls (L 276531 67 465) (L 276532 18 33) (L 223107 2 650) (L 235549 848 908) (L 276534 2 643) (L 276533 2 642);
 Controls (L 276468 67 485) (L 276469 18 141) (L 223129 2 871) (L 235584 848 943) (L 276471 2 864) (L 276470 2 863);
 Controls (L 276407 67 505) (L 276408 19 42) (L 223149 2 1098) (L 235619 848 978) (L 276410 2 1091) (L 276409 2 1090);
 Controls (L 276346 67 525) (L 276347 19 150) (L 223171 2 1331) (L 235654 848 1013) (L 276349 2 1324) (L 276348 2 1323);
 Controls (L 276284 67 545) (L 276285 20 57) (L 223190 3 170) (L 235689 848 1048) (L 276287 3 163) (L 276286 3 162);
 Controls (L 276237 67 565) (L 276238 20 165) (L 223210 3 415) (L 235724 848 1083) (L 276240 3 408) (L 276239 3 407);
 Controls (L 276179 67 583) (L 276180 21 70) (L 223231 3 662) (L 235759 848 1118) (L 276182 3 656) (L 276181 3 655)].
Definition pins i:=nth i taps (Controls (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)).
Definition ty i:=L (ren Kind i) 848 (877+35*i).
Definition dst i:=nth i RobDispatch.destination 0.
Definition wires i:=
 let p:=pins i in let tr:=GprOpIqTree.bus i in
 atwidth (ty i) 5 /\
 drives (jump p) 1 (VExprBinOp VBinEq (op (ty i)) (RV.lit 5 2)) /\
 drives (branch p) 1 (VExprBinOp VBinEq (op (ty i)) (RV.lit 5 1)) /\
 drives (lane p) 1 (VExprUniOp VUniOr (join 2 1 (op (jump p)) (op (branch p)))) /\
 atwidth (other p) 32 /\ atwidth (zimm p) 32 /\ id (zimm p)=ren Imm i /\
 drives (send p) 32 (VExprCond (op (lane p)) (op (other p)) (op (zimm p))) /\
 seek tr 19 7=Some (dst i,0) /\ seek tr 26 12=Some (ren Addr i,0) /\
 seek tr 75 32=Some (id (send p),0) /\ seek tr 114 3=Some (ren Fn3 i,0) /\
 seek tr 118 1=Some (ren Mode i,0).
Lemma certify i:(i<8)%nat -> wires i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma select d st i : observed d st -> (i<8)%nat -> word st (ren Kind i)=7 ->
 word st (id (send (pins i)))=word st (ren Imm i).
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
 rewrite <-Y. exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ 32 _ _ _ _ _ _ Z0
   ltac:(lia) M (PhysicalPc.get _ _ H _ _ _ _ D) (PhysicalPc.get _ _ H _ _ _ _ E))).
Qed.
Definition maps st i u:=CsrPathIq.same u (GprOpIqPacket.payload (contents st (GprOpIqTree.bus i))).
Lemma mapped start env s t m j :
 DutTrace.legal start env s j -> (S t<=j)%nat -> (m<8)%nat ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 GprIqHistory.route s t m j 16304 ->
 maps (fst(s(S t))) m (word (fst(s j)) 16304).
Proof.
 intros L N I P R. destruct (CsrPathIq.traced _ _ _ _ _ _ _ L P R) as [p [O U]].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) L N)) as [d H].
 rewrite (GprOpIqRoute.forwarded _ _ H _ _ I O) in U. exact U.
Qed.
End CsrPathDispatch.
