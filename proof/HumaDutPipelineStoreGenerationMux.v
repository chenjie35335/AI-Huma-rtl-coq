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
From Huma Require Import HumaDutPipelineStoreGenerationFf HumaDutLdOwnerOrigin HumaDutStqFastTypeQIdOr.
Module PipelineStoreGenerationMux.
Import StqUpdate StqFastTypeQIdLayout StqFastTypeQPins StqFastTypeQHit StqFastTypeQIdCert
 StqFastTypeQIdMux StqFastTypeQIdMatrix StqFastTypeQIdOr.
Definition generation st i:=grab st (tags i) 1 1.
Lemma lowbit st i : cut (contents st i) 35 1=generation st i.
Proof.
 unfold contents. rewrite cut_split by lia. rewrite (proj2 (Z.ltb_lt 35 43) ltac:(lia)).
 rewrite cut_split by lia. rewrite (proj2 (Z.ltb_ge 35 35) ltac:(lia)).
 rewrite cut_split by lia. change (cut (generation st i) 0 1=generation st i).
 rewrite cut_zero by lia. unfold generation,grab,cut.
 rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.mod_mod by lia. reflexivity.
Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Variable q:Z.
Hypothesis Q:0<=q<64.
Theorem picked : SqNextControl.fresh st q=true ->
 exists i,(i<8)%nat /\ StqFastTypeQCursor.enabled st i=true /\
   StqFastTypeQReverse.pos st i=q /\ PipelineStoreGenerationFf.incoming st q=generation st i.
Proof.
 intro X. destruct (valid_at q Q) as [D C].
 destruct (StqFastTypeQReverse.some _ _ H (fun i=>fst (ports q i)) _ (fun i I=>width _ _ (proj1 (C i I))) D X) as [j [J V]].
 destruct (winning _ _ H q Q 7%nat ltac:(lia) (ex_intro _ j (conj (proj1 (Nat.lt_succ_r j 7) J) V))) as [i [I [Y W]]].
 assert (U:(i<8)%nat) by lia. destruct (C _ U) as [A B].
 unfold hit,flag_of in Y. rewrite (ReadRoute.bit_value _ _ _ _ (Stq.conjunction d st H _ _ _ _ _ A
   (flagbit d st H _ (request i U)) (StqFastTypeQReverse.compare _ _ H i q U Q B))),andb_true_iff,Z.eqb_eq in Y.
 exists i. refine (conj U (conj (proj1 Y) (conj (proj2 Y) _))).
 unfold PipelineStoreGenerationFf.incoming,grab. rewrite <- (proj1 (checked q Q)). fold (read st q 7%nat).
 now rewrite W,lowbit.
Qed.
Lemma encoded i : (i<8)%nat ->
 cut (code st i) 1 1=snd (LdOwnerOrigin.assigned st i).
Proof.
 intro I. unfold code. rewrite cut_split by lia. rewrite (proj2 (Z.ltb_lt 1 2) ltac:(lia)).
 rewrite cut_split by lia. change (cut (word st (id (gen i))) 0 1=snd (LdOwnerOrigin.assigned st i)).
 rewrite cut_zero by lia. do 8 (destruct i;[reflexivity|]);lia.
Qed.
Theorem dispatched : SqNextControl.fresh st q=true ->
 exists i, StqFastTypeQExact.writer st q i /\ PipelineStoreGenerationFf.incoming st q=snd (LdOwnerOrigin.assigned st i).
Proof.
 intros F. destruct (picked F) as (j&J&W&P&E).
 destruct (StqFastTypeQIdUnique.singleton _ _ H j J W) as (i&I&T&U).
 rewrite P in T. exists i. split;[exact T|]. rewrite E.
 destruct (links _ J) as (_&X&_&A). destruct (StqFastTypeQIdOr.prefix _ _ H j J i I U 7%nat ltac:(lia)) as [_ Z].
 rewrite (proj2 (Nat.leb_le i 7) ltac:(lia)) in Z.
 unfold generation,grab. rewrite <- X.
 rewrite (Stq.result _ _ H _ _ _ _ (A 6%nat ltac:(lia)) Z). apply encoded;assumption.
Qed.
End Logic.
End PipelineStoreGenerationMux.
