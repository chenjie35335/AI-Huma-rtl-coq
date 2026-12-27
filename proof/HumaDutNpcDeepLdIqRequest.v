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
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally
 HumaDutNpcDeepLdIqCount HumaDutNpcDeepLdIqCompare HumaDutNpcDeepLdIqSelect HumaDutNpcDeepLdIqRoute HumaDutRobDoneOffers.
Module NpcDeepLdIqRequest.
Import Stq StqWrite NpcDeepLdIqRank NpcDeepLdIqCompare.
Definition fire i:=nth i [(Pin 219865 67 449);(Pin 219906 67 469);(Pin 219947 67 489);(Pin 219987 67 509);(Pin 220028 67 529);(Pin 220069 67 549);(Pin 220110 67 569);(Pin 220151 67 587)] zero.
Definition send i:=nth i [Pin 223706 436 949;Pin 223729 453 8;Pin 223748 455 297;Pin 223767 455 298;
 Pin 223786 455 299;Pin 223807 455 300;Pin 223826 455 301;Pin 223847 455 302] zero.
Definition ps:=[67;102;103;436;440;453;455;457]%nat.
Definition both i:=VExprBinOp VBinLAnd (ref (send i)) (ref (fire i)).
Definition gate i:=VExprBinOp VBinLAnd (RobTally.raw i) (ref (fire i)).
Definition check f i:= shape_b f (linkof (send i)) 1 && shape_b f (linkof (fire i)) 1 &&
 drives_b f (linkof (act i)) 1 (both i) &&
 if (i<?7)%nat then drives_b f (linkof (source i)) 1 (gate i) else true.
Lemma verified : let f:=WbRobMask.cache ps in forallb (check f) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ports i : (i<8)%nat ->
 at_pin (send i) 1 /\ at_pin (fire i) 1 /\ drives (act i) 1 (both i) /\
 ((i<7)%nat -> drives (source i) 1 (gate i)).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) verified i (proj2 (in_seq 8 0 i) ltac:(lia))) as T.
 unfold check in T. rewrite !andb_true_iff in T. destruct T as (((F & P) & G) & Y).
 split;[exact (GprPositiveMask.width _ _ _ F)|]. split;[exact (GprPositiveMask.width _ _ _ P)|].
 split;[exact (GprPositiveMask.extract _ _ _ _ G)|]. intro K. rewrite (proj2 (Nat.ltb_lt i 7) K) in Y.
 exact (GprPositiveMask.extract _ _ _ _ Y).
Qed.
Lemma wire_id i : (i<8)%nat -> id (send i)=nth i RobTally.send 0.
Proof. intro I. do 8 (destruct i;[reflexivity|]);lia. Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma active i : (i<8)%nat ->
 flag_of st (act i) = (flag st (nth i RobTally.send 0) && flag_of st (fire i)).
Proof.
 intro I. rewrite <- (wire_id i I). destruct (ports _ I) as (S0 & F & G & _).
 exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _ G
   (flagbit _ _ H _ S0) (flagbit _ _ H _ F))).
Qed.
Lemma counted i : (i<7)%nat -> flag_of st (act i)=true -> req st i=true.
Proof.
 intro I. rewrite active by lia. rewrite andb_true_iff. intros [A B].
 assert (T:Done.implies_one d st (nth i RobTally.send 0) (RobOffers.permits st i)).
 { destruct i;[exact (RobOffers.lane0 _ _ H)|].
   destruct i;[exact (RobOffers.lane1 _ _ H)|].
   destruct i;[exact (RobOffers.lane2 _ _ H)|].
   destruct i;[exact (RobOffers.lane3 _ _ H)|].
   destruct i;[exact (RobOffers.lane4 _ _ H)|].
   destruct i;[exact (RobOffers.lane5 _ _ H)|].
   destruct i;[exact (RobOffers.lane6 _ _ H)|]. lia. }
 destruct T as [x [U V]]. rewrite (ReadRoute.bit_value _ _ _ _ U) in A.
 destruct (V A) as [[O _] _]. destruct (ports i ltac:(lia)) as (_ & F & _ & G).
 assert (R:PhysicalGuard.read d st (id (source i)) true).
 { apply (compute _ _ H _ _ _ _ _ _ (G I)). unfold gate,ev,RV.resize,RV.cast. cbn [evalExpr].
   pose proof (RobTally.offered d st H i ltac:(lia)) as Y. rewrite O in Y.
   unfold ev in Y. rewrite Y. unfold ref,node. cbn [evalExpr].
   pose proof (flagbit d st H _ F) as Z. rewrite B in Z. unfold PhysicalGuard.read in Z. rewrite Z. reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ R).
Qed.
Lemma selected m j : RobEnqueue.active st m -> flag_of st (fire m)=true ->
 (j<6)%nat -> rank st m=Z.of_nat j -> NpcDeepLdIqRoute.owns st m j.
Proof.
 intros [M X] A J K. apply (NpcDeepLdIqSelect.owns d st H _ _ M J counted);[|exact K].
 rewrite active by lia. unfold RobTally.take in X. rewrite A,(proj1 (proj1 (andb_true_iff _ _) X)). reflexivity.
Qed.
End Logic.
End NpcDeepLdIqRequest.
