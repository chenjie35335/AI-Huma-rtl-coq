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
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally HumaDutRobDoneOffers HumaDutRobDoneSend HumaDutRobDoneHead.
From Huma Require Import HumaDutGprIqCount HumaDutGprIqCompare HumaDutGprIqSelect HumaDutGprOpIqRoute
 HumaDutGprIqOneHot HumaDutGprIqHistory HumaDutGprIqLayout HumaDutGprIqStage HumaDutGprIqOrder
 HumaDutGprIqExclusive HumaDutGprIqActive HumaDutGprIqRequest HumaDutGprIqDispatch HumaDutGprIqGrant.
From Huma Require Import HumaDutNpcDeepBackLeast.

From Huma Require Import HumaDutCsrPathRowLaunch.
Module StqFastTypeQBHeldReady.
Import ReadZero GprIqOneHot CsrPathRowLaunch.
Lemma ready d st l : observed d st -> (l<6)%nat -> flag st (emit l)=true ->
 flag st (id (avail (lane l)))=true.
Proof.
 intros H J. destruct (wires l J) as (O & P & R & V & A & I & B & K & C & U & F ).
 set (p:=lane l) in *.
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (proj1 (GprIqOneHot.cert _ J))) as X.
 set (x:=word st (id (source l))) in *. destruct X as [X Y].
 assert (Z0:PhysicalGuard.read d st (id (nz p)) (negb (x=?0))).
 { apply (compute _ _ H _ _ _ _ _ _ O). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold rd in Y. rewrite Y.
   change (value 1 (Z.land ((Z.b2z (negb ((x mod 2^64)=?0)) mod 2) mod 2) 1)=value 1 (Z.b2z (negb (x=?0)))).
   rewrite (Z.mod_small _ _ X). destruct (x=?0);reflexivity. }
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ R Z0 (tap_bit _ _ H _ _ _ P)) as R0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ A R0 (tap_bit _ _ H _ _ _ V)) as A0.
 destruct (good_tap d st H 1 _ ltac:(lia) I) as [L E].
 destruct (bool1 _ L) as [v Q]. rewrite Q in E.
 assert (B0:PhysicalGuard.read d st (id (b p))
   (negb (x=?0) && flag st 32689 && flag st (id (avail p)) && v)).
 { apply (compute _ _ H _ _ _ _ _ _ B). unfold ev,la,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in E. rewrite E. unfold op,node. cbn [evalExpr]. unfold PhysicalGuard.read in A0. rewrite A0. cbn [ReadZero.id].
   destruct (negb (x=?0) && flag st 32689 && flag st (id (avail p))),v;reflexivity. }
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C (tap_bit _ _ H _ _ _ K) B0) as C0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ F C0 (tap_bit _ _ H _ _ _ U)) as F0.
 change (flag st (id (last p))=true -> flag st (id (avail p))=true).
 rewrite (ReadRoute.bit_value _ _ _ _ F0),!andb_true_iff,negb_true_iff,Z.eqb_neq.
 intros [[_ [[_ A1] _]] _]. exact A1.
Qed.
End StqFastTypeQBHeldReady.
