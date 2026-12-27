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
From Huma Require Import HumaDutStqFastTypeQWait HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutNpcNextGates HumaDutNpcNextExpect HumaDutNpcNextCarry HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb HumaDutSqNextFields HumaDutSqNextEntries HumaDutStqFastTypeQEdge HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQFall HumaDutStqFastTypeQSeen HumaDutStqFastTypeQIssue
 HumaDutStqFastTypeQGrant HumaDutStqFastTypeQAddress HumaDutStqFastTypeQDecoded HumaDutStqFastTypeQCursor
 HumaDutStqFastTypeQLife HumaDutStqFastTypeQTag HumaDutStqFastTypeQPlain HumaDutStqFastTypeQRank
 HumaDutStqFastTypeQSend HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.
From Huma Require Import HumaDutStqFastTypeQOpEdge HumaDutStqFastTypeQOpLink HumaDutStqFastTypeQOwned.
From Huma Require Import HumaDutStqFastTypeQOpAccess HumaDutLdOwnerClass HumaDutRobDoneOffers.
From Huma Require Import HumaDutStqFastTypeQOpClass.
From Huma Require Import HumaDutStqFastTypeQReady HumaDutStqFastTypeQFree HumaDutMemReadyStore HumaDutMemReadyRing.
From Huma Require Import HumaDutStqFastTypeQSurvive HumaDutStqFastTypeQWalk.
From Huma Require Import HumaDutStqFastTypeQKeep HumaDutStqFastTypeQBalance.
From Huma Require Import HumaDutStqArray HumaDutStqFastTypeQAccount HumaDutStqFastTypeQExact.
From Huma Require Import HumaDutStqFastTypeQIdLayout.
From Huma Require Import HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQPins.
From Huma Require Import HumaDutStqFastTypeQIdCert HumaDutStqFastTypeQHit HumaDutStqFastTypeQReverse.
From Huma Require Import HumaDutStqFastTypeQIdMux HumaDutStqFastTypeQOwners HumaDutRobDoneDispatch.
From Huma Require Import HumaDutStqFastTypeQRoom HumaDutRobDoneSend.
From Huma Require Import HumaDutStqFastTypeQIdUnique HumaDutStqFastTypeQIdMatrix.
From Huma Require HumaStoreChecker.
Module StqFastTypeQIdOr.
Import StqUpdate StqFastTypeQIdCert StqFastTypeQIdMatrix.
Definition code st i:=parts (parts (grab st (slot i) 0 7) (word st (id (funct i))) 7 3)
  (parts (word st (id (gen i))) (word st (id (low i))) 1 1) 10 2.
Lemma index st i : (i<8)%nat -> cut (code st i) 5 7=RobDispatch.index st i.
Proof.
 intro I. unfold code. rewrite cut_split by lia. rewrite (proj2 (Z.ltb_ge 5 2) ltac:(lia)).
 rewrite cut_split by lia. rewrite (proj2 (Z.ltb_ge (5-2) 3) ltac:(lia)).
 change (cut (grab st (slot i) 0 7) 0 7=RobDispatch.index st i).
 unfold grab,RobDispatch.index. rewrite !cut_zero,Z.mod_mod by lia.
 destruct (inputs_ok _ I) as (_&_&_&_&E). rewrite E. reflexivity.
Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G:=(good d st).
Local Notation B:=(PhysicalGuard.read d st).
Lemma payload i : (i<8)%nat -> G 12 (encode i) (code st i).
Proof.
 intro I. destruct (inputs_ok _ I) as (A&X&C&D&_). unfold code,encode.
 apply (LoadAddress.combine _ _ 10 2);try lia.
 - apply (LoadAddress.combine _ _ 7 3);try lia.
   + apply (fragment _ _ H);try lia;exact A.
   + apply (full _ _ H);try lia;exact X.
 - apply (LoadAddress.combine _ _ 1 1);try lia;apply (full _ _ H);try lia;assumption.
Qed.
Lemma masked_value j i b : B (id (gate j i)) b -> (i<8)%nat ->
 drives (masked j i) 12 (mask j i) ->
 G 12 (ref (masked j i)) (if b then code st i else 0).
Proof.
 intros Y V R. destruct (payload _ V) as [C T].
 assert (M:ev d st (fill j i) = value 12 (if b then Z.ones 12 else 0)).
 { unfold ev,fill,ref,node,join,RV.cast. cbn [evalExpr].
   unfold PhysicalGuard.read in Y. rewrite Y. destruct b;reflexivity. }
 split;[destruct b;lia|]. apply (compute _ _ H _ _ _ _ _ _ R).
 apply Pack.resize_same;[lia|destruct b;lia|].
 unfold ev in T,M |- *. unfold mask. cbn [evalExpr]. rewrite T,M. destruct b.
 - change (value 12 (Z.land ((code st i mod 2^12) mod 2^12) (Z.ones 12)) = value 12 (code st i)).
   rewrite Z.land_ones by lia. now rewrite !Zmod_mod,(Z.mod_small _ _ C).
 - change (value 12 (Z.land ((code st i mod 2^12) mod 2^12) 0) = value 12 0).
   now rewrite Z.land_0_r.
Qed.
Lemma merged p a b x y :
 drives p 12 (VExprBinOp VBinBOr a b) -> G 12 a x -> G 12 b y -> G 12 (ref p) (Z.lor x y).
Proof.
 intros R [X A] [Y C].
 assert (P:0<=Z.lor x y<2^12).
 { apply (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ _ Z.lor_spec eq_refl); auto;lia. }
 split;[exact P|]. apply (compute _ _ H _ _ _ _ _ _ R). apply Pack.resize_same;[lia|exact P|].
 unfold ev in A,C |- *. cbn [evalExpr]. rewrite A,C.
 change (value 12 (Z.lor ((x mod 2^12) mod 2^12) ((y mod 2^12) mod 2^12)) =
   value 12 (Z.lor x y)).
 now rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y).
Qed.
Variable j:nat.
Hypothesis J:(j<8)%nat.
Variable i:nat.
Hypothesis I:(i<8)%nat.
Hypothesis U:forall b,(b<8)%nat -> flag_of st (gate j b)=Nat.eqb i b.
Lemma one b : (b<8)%nat -> G 12 (ref (masked j b)) (if Nat.eqb i b then code st b else 0).
Proof.
 intro D. destruct (links _ J) as (_&_&M&_).
 apply (masked_value j b);[|exact D|apply M;assumption].
 rewrite <- (U b D). exact (flagbit _ _ H _ (StqFastTypeQHit.width _ _
    (proj2 (StqFastTypeQOwners.certified _ J) b D))).
Qed.
Lemma prefix b : (b<8)%nat -> G 12 (ref (accum j b)) (if Nat.leb i b then code st i else 0).
Proof.
 destruct (links _ J) as (F&_&_&A).
 induction b as [|b IH];intro D.
 - rewrite F. pose proof (one O D) as W. destruct i;exact W.
 - specialize (IH ltac:(lia)).
   pose proof (merged _ _ _ _ _ (A b ltac:(lia)) IH (one _ D)) as X.
   destruct (Nat.lt_trichotomy i (S b)) as [T|[->|T]].
   + rewrite (proj2 (Nat.leb_le i b) ltac:(lia)),(proj2 (Nat.eqb_neq i (S b)) ltac:(lia)),Z.lor_0_r in X.
     rewrite (proj2 (Nat.leb_le i (S b)) ltac:(lia)). exact X.
   + rewrite (proj2 (Nat.leb_gt (S b) b) ltac:(lia)), Nat.eqb_refl,Z.lor_0_l in X. rewrite Nat.leb_refl. exact X.
   + rewrite (proj2 (Nat.leb_gt i b) ltac:(lia)),(proj2 (Nat.eqb_neq i (S b)) ltac:(lia)),Z.lor_0_r in X.
     rewrite (proj2 (Nat.leb_gt i (S b)) ltac:(lia)). exact X.
Qed.
Theorem selected : StqFastTypeQIdMux.owner st j=RobDispatch.index st i.
Proof.
 destruct (links _ J) as (_&E&_&A). destruct (prefix 7%nat ltac:(lia)) as [_ W].
 rewrite (proj2 (Nat.leb_le i 7) ltac:(lia)) in W.
 unfold StqFastTypeQIdMux.owner,grab. rewrite <- E.
 rewrite (Stq.result _ _ H _ _ _ _ (A 6%nat ltac:(lia)) W). apply index;assumption.
Qed.
End Logic.
Theorem dispatched d st q : observed d st -> 0<=q<64 -> SqNextControl.fresh st q=true ->
 exists i, StqFastTypeQExact.writer st q i /\ StqFastTypeQIdentity.incoming st q=RobDispatch.index st i.
Proof.
 intros H Q F. destruct (StqFastTypeQIdMux.picked _ _ H q Q F) as (j&J&W&P&E).
 destruct (StqFastTypeQIdUnique.singleton _ _ H j J W) as (i&I&T&U).
 rewrite P in T. exists i. exact (conj T (eq_trans E (selected _ _ H j J i I U))).
Qed.
End StqFastTypeQIdOr.
