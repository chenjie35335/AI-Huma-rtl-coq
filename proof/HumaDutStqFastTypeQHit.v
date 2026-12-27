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
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQPins.
Module StqFastTypeQHit.
Import StqFastTypeQPins.
Local Opaque array StqUpdate.all.
Local Notation member := (StqUpdate.member (row_at cells)).
Lemma width p e : drives p 1 e -> member p 1.
Proof. intro D. unfold StqUpdate.member. rewrite D. split;reflexivity. Qed.
Lemma request i : (i<8)%nat -> member (req i) 1.
Proof. intro I. do 8 (destruct i;[vm_compute;auto|]);lia. Qed.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma any p k i :
 (forall j,(j<8)%nat -> member (p j) 1) ->
 drives k 1 (VExprUniOp VUniOr (pack8 p)) ->
 (i<8)%nat -> flag_of st (p i)=true -> flag_of st k=true.
Proof.
 intros M D I E. set (a:=fun j=>flag_of st (p j)) in *.
 assert (T:forall j,(j<8)%nat -> ArbMarks.mark d st 1 (ref (p j)) (a j)).
 { intros j J. apply ArbMarks.one. exact (flagbit _ _ H _ (M j J)). }
 pose proof (fun j k J K=> ArbMarks.pair d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (T j J) (T k K)) as two.
 pose proof (fun j k l m J K L U=> ArbMarks.pair d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) (two j k J K) (two l m L U)) as four.
 pose proof (ArbMarks.pair d st 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
   (four 7%nat 6%nat 5%nat 4%nat ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
   (four 3%nat 2%nat 1%nat 0%nat ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))) as A.
 rewrite (StqDataForward.reduce _ _ H _ _ _ _ A D).
 change (a i=true) in E.
 do 8 (destruct i;[rewrite E;now repeat rewrite ?orb_true_r,?orb_true_l|]);lia.
Qed.
Lemma compare p x q : 0<=q<64 ->
 drives p 1 (if q=?0 then VExprUniOp VUniNot (ref x) else VExprBinOp VBinEq (ref x) (RV.lit 6 q)) ->
 rd d st (id x)=value 6 q -> PhysicalGuard.read d st (id p) true.
Proof.
 intros Q A X. apply (compute _ _ H _ _ _ _ _ _ A).
 destruct (q=?0) eqn:E.
 - apply Z.eqb_eq in E. subst. unfold ev,ref,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in X. rewrite X. reflexivity.
 - unfold ev,ref,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in X. rewrite X.
   assert (T:exists n, (n<64)%nat /\ q=Z.of_nat n) by (exists (Z.to_nat q);lia).
   destruct T as [n [N ->]]. do 64 (destruct n;[reflexivity|]);lia.
Qed.
Theorem allocated q i : 0<=q<64 -> (i<8)%nat ->
 flag_of st (req i)=true -> rd d st (id (ptr i))=value 6 q -> SqNextControl.fresh st q=true.
Proof.
 intros Q I W G. destruct (valid_at _ Q) as [D C].
 refine (any (fun j=>fst (ports q j)) _ i (fun j J=>width _ _ (proj1 (C j J))) D I _).
 destruct (C i I) as [A B]. pose proof (flagbit d st H _ (request i I)) as V. rewrite W in V.
 exact (ReadRoute.bit_value d st _ _ (Stq.conjunction d st H _ _ _ _ _ A V (compare _ _ _ Q B G))).
Qed.
End Net.
End StqFastTypeQHit.
