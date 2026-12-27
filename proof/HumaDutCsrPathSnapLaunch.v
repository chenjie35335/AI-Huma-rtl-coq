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
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecZero HumaDutSpecFlush HumaDutSpecTimeline HumaDutSpecCheckpoint
 HumaDutSpecAnchor HumaDutSpecMap HumaDutSpecLast HumaDutWbRobRetained.
From Huma Require Import HumaDutSpecBank0 HumaDutSpecChoose HumaDutSpecRegister HumaDutSpecRestore HumaDutSpecSnapshot HumaDutSpecClock HumaDutMoveSample HumaDutGprPermitPins HumaDutStateNextPriority.
Import StateNextMap MatchTree.
From Huma Require Import HumaDutSpecSavePins.
Import SpecSavePins.
From Huma Require Import HumaDutSpecSaveWires HumaDutSpecSavePort.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutStateNextExclusive HumaDutResultCheck HumaDutResult.
From Huma Require Import HumaDutCsrPathFreeChoice HumaDutCsrPathSnapSelect.
From Huma Require Import HumaDutCsrPathSnapPins HumaDutCsrPathSnapEnable
 HumaDutStqFastTypeQBFireRoute HumaDutStqFastTypeQBTagReplay HumaDutStqFastTypeQBTagPort
 HumaDutStqFastTypeFlow.
From Huma Require Import HumaDutCsrPathSnapClaim HumaDutCsrPathSnapInvariant HumaDutStqFastTypeQBValid
 HumaDutMatchPipeEdge HumaDutRobDoneTally HumaDutRobDoneOffers HumaDutStqFastTypeQBPositive
 HumaDutNpcDeepLifeGiven HumaDutNpcNextExpect.
Module CsrPathSnapLaunch.
Import CsrPathSnapClaim CsrPathSnapInvariant StqFastTypeFlow StqFastTypeQBFireRoute MatchDecodeBus.
Definition typ i:=L (dec i) 863 (234+i*29).
Lemma network i:(i<8)%nat ->
 atwidth (typ i) 5 /\ drives (link i 2) 1 (eq5 (typ i) 4) /\ drives (link i 3) 1 (eq5 (typ i) 2) /\
 drives (link i 1) 1 (StateNextMap.lor (op (link i 2)) (op (link i 3))) /\
 drives (start i) 1 (StateNextMap.land (op (go i)) (op (link i 1))).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
Lemma fire d st i:observed d st -> (i<8)%nat -> sent st i=true ->
 db st i=2 \/ db st i=4 -> flag st (id (CsrPathSnapEnable.en (Z.to_nat (StqFastTypeQBTagReplay.dec st i))))=true.
Proof.
 intros H I F K. destruct (network _ I) as (D&A&B&C&E).
 pose proof (compare _ _ H _ _ 4 D ltac:(lia) A) as X.
 pose proof (compare _ _ H _ _ 2 D ltac:(lia) B) as Y.
 set (v:=word st (id (typ i))) in *.
 assert (T:db st i=v).
 { change (StqWrite.cut v 0 5=v). rewrite StqWrite.cut_zero by lia.
   exact (Z.mod_small _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ D))). }
 rewrite T in K.
 assert (R:PhysicalGuard.read d st (id (link i 1)) true).
 { apply (compute _ _ H _ _ _ _ _ _ C).
   unfold StateNextMap.lor,ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in X,Y. rewrite X,Y. destruct K as [-> | ->];reflexivity. }
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ E (launched H _ I) R) as Z.
 rewrite F in Z. exact (CsrPathSnapClaim.fired _ _ H _ I Z).
Qed.
Lemma trace init env s j i:DutTrace.legal init env s (S j) -> (i<8)%nat ->
 let st:=fst(s (S j)) in RobTally.offer st i=true -> rb st i=2 \/ rb st i=4 ->
 written env s (Z.to_nat (StqFastTypeQBTagReplay.dispatched st i)) (S j).
Proof.
 intros L I. induction j as [|j IH];intros st V;
 destruct (StqFastTypeQBValid.offered_before _ _ _ _ _ L I V) as [P W].
 - rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in P. discriminate.
 - pose proof (DutEdge.previous _ _ _ _ L) as J. unfold st.
   rewrite (latchR _ _ _ _ _ L I),(dispatch _ _ _ _ _ J I),(StqFastTypeQBTagReplay.rename _ _ _ _ _ L I),P.
   destruct (take_rename (fst(s(S j)))) eqn:A.
   + intro K. exists (S j). split;[lia|]. split.
     * destruct (Frame.at_edge _ _ _ _ J) as [d H]. exact (fire _ _ _ H I
        (proj2 (andb_true_iff _ _) (conj (StqFastTypeQBFireRoute.fresh _ _ _ _ _ L I V A) A)) K).
     * intros u U. replace u with (S j) by lia. exact P.
   + intro K. destruct (IH J W K) as (p&T&D&R). exists p. split;[lia|]. split;[exact D|].
     intros u U. destruct (Nat.eq_dec u (S j)) as [->|];[exact P|apply R;lia].
Qed.
Theorem launched_tag init env s j i:DutTrace.legal init env s (S j) ->
 let st:=fst(s(S j)) in RobEnqueue.active st i -> NpcDeepLifeGiven.branch st i ->
 StqFastTypeQBPositive.ty st i<>1 ->
 written env s (Z.to_nat (StqFastTypeQBTagReplay.dispatched st i)) (S j).
Proof.
 intros L st [I V] C X. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 apply (trace _ _ _ _ _ L I (proj1 (proj1 (RobOffers.eligible _ _ H _ I V)))).
 rewrite (StqFastTypeQBPositive.view _ _ I). fold st.
 change (NpcNextExpect.control (StqFastTypeQBPositive.ty st i)=true) in C.
 unfold NpcNextExpect.control in C. rewrite !orb_true_iff,!Z.eqb_eq in C.
 destruct C as [[C|C]|C];[right;rewrite C;reflexivity|contradiction|left;rewrite C;reflexivity].
Qed.
End CsrPathSnapLaunch.
