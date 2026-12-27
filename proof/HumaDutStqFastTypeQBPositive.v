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
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate.
From Huma Require Import HumaDutStqFastTypeVec HumaDutStqFastTypeEval HumaDutStqFastTypePins.
From Huma Require Import HumaDutStqFastTypeQBDecodeTag HumaDutStqFastTypeQBPrefix HumaDutStqFastTypeQBGrantPins HumaDutStqFastTypeQBRank HumaDutStqFastTypeQBPack HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeFlow HumaDutStqFastTypeAlu HumaDutReclaim.
From Huma Require Import HumaDutStqFastTypeQBDecodePort HumaDutStqFastTypeQBFree HumaDutStqFastTypeQBSelection HumaDutStqFastTypeQBSiblings HumaDutStqFastTypeQBUnion HumaDutStqFastTypeQBSlots.
From Huma Require Import HumaDutStqFastTypeQBNonzero HumaDutStqFastTypeQBTagReplay HumaDutNpcDeepLifeGiven HumaDutNpcNextExpect HumaDutMatchPipeEdge HumaDutMatchPath HumaDutMatchDispatch HumaDutWbRobEnqueue HumaDutMatchPipe HumaDutMatchReplay HumaDutMatchDecodeBus.
Module StqFastTypeQBPositive.
Import MatchDecodeBus MatchPipeEdge StqFastTypeFlow.
Definition ty st i:=pick st 5 (MatchDispatch.f21 (WbRobEnqueue.lane i)).
Definition source (s:nat->IFF) i (o:option nat) := match o with
 | Some r => MatchPipe.slice (fst (s r)) (MatchPipe.single (raw i)) 5
 | None => 0 end.
Lemma view st i : (i<8)%nat -> rb st i=StqWrite.cut (ty st i) 0 5.
Proof. intros I. do 8 (destruct i;[reflexivity|]);lia. Qed.
Lemma pipeline start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 db (fst (s (S j))) i=source s i (decode_time env s (S j)) /\
 rb (fst (s (S j))) i=source s i (rename_time env s (S j)).
Proof.
 intros L I. induction j as [|j IH];rewrite (latchD _ _ _ _ _ L I),(latchR _ _ _ _ _ L I),
  (dispatch _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I).
 - cbn [decode_time rename_time]. rewrite (begin_reset _ _ _ _ L). split;reflexivity.
 - destruct (IH (DutEdge.previous _ _ _ _ L)) as [D R].
   rewrite D,R. cbn [decode_time rename_time]. unfold MatchReplay.at_cycle.
   destruct (powered (env (S j))), (take_decode (fst (s (S j)))), (take_rename (fst (s (S j))));split;reflexivity.
Qed.
Theorem positive start env s a i : DutTrace.legal start env s a -> (0<a)%nat ->
 RobEnqueue.active (fst (s a)) i -> NpcDeepLifeGiven.branch (fst (s a)) i ->
 ty (fst (s a)) i<>1 -> 0<StqFastTypeQBTagReplay.dispatched (fst (s a)) i<32.
Proof.
 intros L A H C J. pose proof (proj1 H) as I.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ L A H) as [r [R [T [P W]]]].
 assert (U:(0<r)%nat) by (destruct r;[rewrite (begin_reset _ _ _ _ L) in P;discriminate|lia]).
 destruct a;[lia|]. pose proof (proj2 (pipeline _ _ _ _ _ L I)) as B.
 rewrite R,(view _ _ I) in B.
 change (NpcNextExpect.control (ty (fst (s (S a))) i)=true) in C.
 unfold NpcNextExpect.control in C. rewrite !orb_true_iff,!Z.eqb_eq in C.
 assert (N:StqFastTypeQBDecodePort.need (fst (s r)) i).
 { unfold StqFastTypeQBDecodePort.need. cbn [source] in B. rewrite <- B.
   destruct C as [[C|C]|C];[rewrite C;reflexivity|contradiction|rewrite C;reflexivity]. }
 destruct (StqFastTypeQBNonzero.exists_tag _ _ _ _ _ (MatchPath.earlier _ _ _ _ r L ltac:(lia)) U I W N) as [k [K E]].
 rewrite (proj1 (StqFastTypeQBTagReplay.assigned _ _ _ _ _ _ _ L I R K) E). exact K.
Qed.
End StqFastTypeQBPositive.
