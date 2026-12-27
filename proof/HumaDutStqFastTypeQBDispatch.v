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
From Huma Require Import HumaDutStqFastTypeQIdUnique HumaDutStqFastTypeQBMatrix.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutStqFastTypeQBOr HumaDutStqFastTypeQBCapture HumaDutStqFastTypeQBClear HumaDutExLoadBits HumaDutStqFastTypeQBLayout HumaDutStqFastTypeQIdLayout.
Module StqFastTypeQBDispatch.
Import StqUpdate StqFastTypeQIdCert StqFastTypeQIdMux StqFastTypeQPins StqFastTypeQHit
 StqFastTypeQBMatrix StqFastTypeQBClear.
Definition dep st i k:=Z.testbit (word st (id (stage i))) k.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma inverted k : 0<=k<32 -> Z.testbit (word st 35029) k=negb (cleared st k).
Proof.
 intro I.
 pose proof (PhysicalPc.get d st H 236992 32 849 1020 ltac:(vm_compute;auto)) as A.
 exact (ExLoadBits.drive d st H (ReadZero.L 35029 5 880) 32
  (ExLoadBits.invert (RV.resize 32 (node 236992))) _ ltac:(lia) ltac:(vm_compute;reflexivity)
   (ExLoadBits.inverted _ _ _ _ _ (ExLoadBits.sized d st 32 _ _ ltac:(lia)
       (ExLoadBits.from_good d st 32 (node 236992) _ A))) k I).
Qed.
Lemma chosen i k : (i<8)%nat -> 0<=k<32 ->
 Z.testbit (StqFastTypeQBOr.code st i) k=dep st i k && negb (cleared st k).
Proof.
 intros I K. destruct (inputs_ok i I) as [A [B R]].
 unfold dep. rewrite <-inverted by lia.
 exact (ExLoadBits.drive d st H (ReadZero.L (id (source i)) (pg (source i)) (ix (source i))) 32
   (VExprBinOp VBinBAnd (ref (stage i)) (node 35029)) _ ltac:(lia) R
   (ExLoadBits.conjunction d st 32 _ _ _ _
      (ExLoadBits.from_good _ _ _ _ _ (full d st H _ 32 ltac:(lia) B))
      (ExLoadBits.from_good d st 32 (node 35029) _ (PhysicalPc.get d st H 35029 32 5 880 ltac:(vm_compute;auto)))) k K).
Qed.
Lemma packed i : (i<8)%nat -> cut (contents st i) 3 32=word st (id (data_pin i)).
Proof.
 intro I. unfold contents. rewrite cut_split by lia. rewrite (proj2 (Z.ltb_lt 3 43) ltac:(lia)).
 rewrite cut_split by lia. rewrite (proj2 (Z.ltb_lt 3 35) ltac:(lia)).
 rewrite cut_split by lia. change (cut (word st (id (data_pin i))) 0 32=word st (id (data_pin i))).
 rewrite cut_zero by lia. apply Z.mod_small. exact (proj1 (full d st H _ 32 ltac:(lia) (proj2 (pins i I)))).
Qed.
Lemma selected q : 0<=q<64 -> SqNextControl.fresh st q=true ->
 exists i,StqFastTypeQExact.writer st q i /\ StqFastTypeQBCapture.written st q=StqFastTypeQBOr.code st i.
Proof.
 intros Q X. destruct (valid_at q Q) as [D C].
 destruct (StqFastTypeQReverse.some _ _ H (fun i=>fst (ports q i)) _ (fun i I=>width _ _ (proj1 (C i I))) D X) as [j [J V]].
 destruct (winning d st H q Q 7%nat ltac:(lia) (ex_intro _ j (conj (proj1 (Nat.lt_succ_r j 7) J) V))) as [i [I [Y W]]].
 assert (U:(i<8)%nat) by lia. destruct (C _ U) as [A B].
 unfold hit,flag_of in Y. rewrite (ReadRoute.bit_value _ _ _ _ (Stq.conjunction d st H _ _ _ _ _ A
   (flagbit d st H _ (request i U)) (StqFastTypeQReverse.compare _ _ H i q U Q B))),andb_true_iff,Z.eqb_eq in Y.
 destruct (StqFastTypeQIdUnique.singleton d st H i U (proj1 Y)) as [k [K [T Z0]]].
 rewrite (proj2 Y) in T. exists k. split;[exact T|].
 change (cut (word st (id (StqFastTypeQIdLayout.payload q))) 3 32=StqFastTypeQBOr.code st k).
 rewrite <- (proj1 (StqFastTypeQIdCert.checked q Q)). fold (read st q 7%nat).
 now rewrite W,packed,(StqFastTypeQBOr.selected d st H i U k K Z0) by lia.
Qed.
End Logic.
Theorem fresh start env s j q :
 DutTrace.legal start env s (S j) -> 0<=q<64 ->
 let st:=fst (s j) in let after:=fst (s (S j)) in SqNextControl.fresh st q=true ->
 exists i,StqFastTypeQExact.writer st q i /\
 forall k,0<=k<32 -> Z.testbit (tag after q) k=dep st i k && negb (cleared st k).
Proof.
 intros L Q st after F. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (selected d st H q Q F) as [i [A W]]. exists i. split;[exact A|].
 intros k K. unfold after. rewrite (StqFastTypeQBCapture.bit_at _ _ _ _ _ _ L Q K). fold st.
 rewrite F,W. exact (chosen d st H i k (proj1 (proj1 A)) K).
Qed.
End StqFastTypeQBDispatch.
