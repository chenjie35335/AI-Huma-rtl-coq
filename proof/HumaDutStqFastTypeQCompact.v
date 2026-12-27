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
From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoCompact HumaDutStqFastTypeAmoCause HumaDutStqFastTypeQSend HumaDutStqFastTypeQHit HumaDutStqFastTypeQPins HumaDutStqFastTypeQGrant HumaDutStqFastTypeQRank HumaDutRobDoneSend HumaDutRobDoneOffers.
Module StqFastTypeQCompact.
Import StqFastTypeAmoTree StqFastTypeQSend.
Definition issued i := nth i [(Pin 224459 440 594);(Pin 224460 455 277);(Pin 224462 457 8);(Pin 224463 457 34);(Pin 224464 457 60);(Pin 224465 457 86);(Pin 224466 457 112);(Pin 224467 457 138)] (Pin 0 0 0).
Definition selectors := [[(Pin 224314 123 553);(Pin 224316 134 175);(Pin 224318 134 179);(Pin 224320 134 183);(Pin 224322 134 187);(Pin 224324 134 191);(Pin 224326 134 195);(Pin 224328 134 199)];
[(Pin 224348 123 554);(Pin 224351 134 176);(Pin 224353 134 180);(Pin 224355 134 184);(Pin 224357 134 188);(Pin 224360 134 192);(Pin 224362 134 196);(Pin 224364 134 200)];
[(Pin 224382 123 555);(Pin 224384 134 177);(Pin 224386 134 181);(Pin 224388 134 185);(Pin 224390 134 189);(Pin 224393 134 193);(Pin 224395 134 197);(Pin 224397 134 201)];
[(Pin 224416 123 556);(Pin 224419 134 178);(Pin 224421 134 182);(Pin 224423 134 186);(Pin 224425 134 190);(Pin 224427 134 194);(Pin 224429 134 198);(Pin 224431 134 202)]].
Definition selected p i := nth i (nth p selectors []) (Pin 0 0 0).
Definition ctrl (x:tap) := Pin (Bus.key x) (Bus.page x) (Bus.index x).
Definition step p i := VExprBinOp VBinLAnd (ref (issued i)) (ref (selected p i)).
Fixpoint spec p t :=
 match t with
 | Merge _ a b=>spec p a /\ spec p b
 | Mask _ i r=>offset r=None /\ at_pin (selected p i) 1 /\ drives (ctrl r) 1 (step p i)
 end.
Lemma layout p : (p<4)%nat -> spec p (StqFastTypeAmoCompact.ports p).
Proof. intro P. do 4 (destruct p;[vm_compute;repeat constructor|]);lia. Qed.
Lemma links i : (i<8)%nat -> drives (issued i) 1 (VExprBinOp VBinLAnd (ref (sendp i)) (ref (store i))).
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma sent p t i : (i<8)%nat -> spec p t -> route st t i -> flag_of st (issued i)=true.
Proof.
 induction t as [l k r|l a U b V];intro I.
 - intros [N [S D]] [<- X]. unfold pick in X. rewrite N in X.
   assert (E:flag st (id (ctrl r))=true) by (unfold flag;change ((word st (Bus.key r)=?1)=true);now rewrite X).
   rewrite (ReadRoute.bit_value d st _ _ (Stq.conjunction _ _ H _ _ _ _ _ D
      (flagbit d st H _ (StqFastTypeQHit.width _ _ (links k I))) (flagbit _ _ H _ S))) in E.
   exact (proj1 (andb_prop _ _ E)).
 - intros [A B] [T|T];[exact (U I A T)|exact (V I B T)].
Qed.
Theorem dispatch n i : (i<8)%nat -> StqFastTypeAmoCause.dispatched st n i ->
 RobEnqueue.active st i /\ flag_of st (store i)=true /\ StqFastTypeQRank.req st i=true.
Proof.
 intros I [p [P [_ V]]]. pose proof (sent p _ i I (layout p P) V) as E.
 destruct (checked i I) as (K&_&_&_&_&_&_&_&_&_&_&S&T).
 unfold flag_of in E. rewrite (ReadRoute.bit_value d st _ _ (Stq.conjunction _ _ H _ _ _ _ _ (links i I)
      (flagbit _ _ H _ T) (flagbit _ _ H _ S))) in E.
 apply andb_true_iff in E as [X Y]. unfold flag_of in X. rewrite K in X.
 pose proof (proj2 (RobSend.accept d st H i I) X) as A.
 split;[exact A|]. split;[exact Y|].
 unfold StqFastTypeQRank.req. rewrite <- (proj2 (proj2 (proj2 (StqFastTypeQGrant.links _ I)))).
 rewrite (wanted d st H i I),(proj1 (proj1 (RobOffers.eligible d st H i I (proj2 A)))),Y. reflexivity.
Qed.
End Net.
End StqFastTypeQCompact.
