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
From Huma Require Import HumaDutStqFastTypeQHit HumaDutStqFastTypeQCursor.
Module StqFastTypeQReverse.
Import StqFastTypeQPins StqFastTypeQHit StqFastTypeQCursor.
Local Opaque array StqUpdate.all.
Local Notation member := (StqUpdate.member (row_at cells)).
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma some p k :
 (forall j,(j<8)%nat -> member (p j) 1) ->
 drives k 1 (VExprUniOp VUniOr (pack8 p)) ->
 flag_of st k=true -> exists i,(i<8)%nat /\ flag_of st (p i)=true.
Proof.
 intros M D. set (a:=fun j=>flag_of st (p j)) in *.
 assert (T:forall j,(j<8)%nat -> ArbMarks.mark d st 1 (ref (p j)) (a j)).
 { intros j J. apply ArbMarks.one. exact (flagbit _ _ H _ (M j J)). }
 pose proof (fun j k J K=> ArbMarks.pair d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (T j J) (T k K)) as two.
 pose proof (fun j k l m J K L U=> ArbMarks.pair d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) (two j k J K) (two l m L U)) as four.
 pose proof (ArbMarks.pair d st 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
   (four 7%nat 6%nat 5%nat 4%nat ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
   (four 3%nat 2%nat 1%nat 0%nat ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))) as A.
 rewrite (StqDataForward.reduce _ _ H _ _ _ _ A D).
 rewrite !orb_true_iff. intro V.
 repeat match goal with V:_ \/ _ |- _=>destruct V as [V|V] end;
 match type of V with a ?j=true=>exists j;split;[lia|exact V] end.
Qed.
Definition pos i:=(start st+count st i) mod 64.
Lemma compare i q : (i<8)%nat -> 0<=q<64 ->
 drives (snd (ports q i)) 1 (test q i) ->
 PhysicalGuard.read d st (id (snd (ports q i))) (pos i=?q).
Proof.
 intros I Q D.
 assert (A:rd d st (id (ptr i))=value 6 (pos i)) by
   exact (SqCursor.add6 d st H _ _ _ _ _ (ptr_all i I) (origin d st H) (low_logic d st H i I)).
 assert (B:0<=pos i<2^6) by (unfold pos;apply Z.mod_pos_bound;lia).
 apply (compute _ _ H _ _ _ _ _ _ D). unfold test. destruct (q=?0) eqn:J.
 - apply Z.eqb_eq in J. subst q. unfold ev,RV.resize,RV.cast,ref,node. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
   set (x:=pos i) in *.
   change (value 1 (Z.land ((Z.b2z ((x mod 2^6) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? 0))).
   rewrite (Z.mod_small _ _ B). destruct (x=?0);reflexivity.
 - unfold ev,RV.resize,RV.cast,ref,node. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
   set (x:=pos i) in *.
   change (value 1 (Z.land ((Z.b2z ((x mod 2^6) =? (q mod 2^6)) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? q))).
   rewrite (Z.mod_small _ _ B), (Z.mod_small q (2^6) ltac:(lia)). destruct (x=?q);reflexivity.
Qed.
Theorem selected q : 0<=q<64 -> SqNextControl.fresh st q=true ->
 exists i,(i<8)%nat /\ enabled st i=true /\ pos i=q.
Proof.
 intros Q W. destruct (valid_at _ Q) as [D C].
 destruct (some (fun i=>fst (ports q i)) _ (fun i I=>width _ _ (proj1 (C i I))) D W) as [i [I V]].
 destruct (C i I) as [A B].
 unfold flag_of in V. rewrite (ReadRoute.bit_value _ _ _ _ (Stq.conjunction d st H _ _ _ _ _ A
   (flagbit d st H _ (request i I)) (compare i q I Q B))),andb_true_iff,Z.eqb_eq in V.
 exists i. exact (conj I V).
Qed.
End Net.
End StqFastTypeQReverse.
