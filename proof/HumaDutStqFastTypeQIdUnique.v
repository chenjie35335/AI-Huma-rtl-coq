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
 HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace
 HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutNpcNextGates HumaDutNpcNextExpect HumaDutNpcNextCarry
 HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb HumaDutSqNextFields
 HumaDutSqNextEntries HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQIssue HumaDutStqFastTypeQGrant HumaDutStqFastTypeQCursor
 HumaDutStqFastTypeQRank HumaDutStqFastTypeQSend HumaDutStqCommit HumaDutNpc HumaDutLdEnable
 HumaDutSqNextGeneration.

From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray HumaDutStqFastTypeQExact.


From Huma Require Import HumaDutStqFastTypeQHit HumaDutStqFastTypeQReverse.
From Huma Require Import HumaDutStqFastTypeQOwners HumaDutRobDoneDispatch.
From Huma Require Import HumaDutStqFastTypeQRoom HumaDutRobDoneSend.
Module StqFastTypeQIdUnique.
Import StqFastTypeQSend StqFastTypeQHit StqFastTypeQRank StqFastTypeQOwners StqUpdate StqFastTypeQRoom.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Variable j:nat.
Hypothesis J:(j<8)%nat.
Hypothesis W:StqFastTypeQCursor.enabled st j=true.
Lemma selected i : (i<8)%nat -> flag_of st (owner j i)=true ->
 StqFastTypeQExact.writer st (StqFastTypeQReverse.pos st j) i.
Proof.
 intros I V. destruct (certified j J) as [L O].

 destruct (StqFastTypeQGrant.links _ I) as [P [M [K Y]]].
 destruct (StqFastTypeQSend.checked _ I) as (F&_&_&_&_&_&_&C&_&D&_&_&S).
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ (proj1 (links i I)) (flagbit _ _ H _ D) (allowed _ _ H i I)) as G.
 pose proof (LoadLogic.mux d st H _ _ _ 8 _ _ _ _ _ 0 M ltac:(lia) G (power _ _ H _ _ I P)
   (conj (A:=0<=0<2^8) ltac:(lia) eq_refl)) as Z0.
 assert (T:proper 1 (read_field (sel i) 8 (Z.of_nat j))).
 { split;[|cbn [read_field offset size];lia]. unfold located,drives in *. cbn [read_field Bus.page Bus.index Bus.key].
   rewrite M. split;reflexivity. }
 pose proof (RobFlags.bit_at d st H _ T) as U.
 pose proof (flagbit _ _ H _ S) as X. rewrite <- K in X.
 unfold flag_of in V. rewrite (ReadRoute.bit_value _ _ _ _ (LdOwnerClass.both _ _ H _ _ _ _ _ (O i I) X U)) in V.
 apply andb_true_iff in V as [B V].
 change ((bitSlice (word st (id (sel i))) (Z.of_nat j) (Z.of_nat j+1)=?1)=true) in V.
 rewrite (Stq.result d st H _ _ _ _ M (proj2 Z0)),Reclaim.extract in V by lia.
 destruct (_ && _) eqn:E;[|rewrite Z.bits_0 in V;discriminate].
 apply andb_true_iff in E as [E R]. apply Z.ltb_lt in R.
 assert (A:rank st i=Z.of_nat j).
 { destruct (Z.eq_dec (rank st i) (Z.of_nat j));[assumption|].
   pose proof (RobTally.range (req st) i) as H0. fold (rank st i) in H0.
   rewrite Z.pow2_bits_false in V by lia. discriminate. }
 split.
 - apply (proj2 (RobSend.accept d st H i I)). rewrite <- F,<-K. exact B.
 - rewrite Y in E. split;[exact E|]. unfold StqFastTypeQIssue.index,StqFastTypeQReverse.pos.
   rewrite (StqFastTypeQExact.packed _ _ H j ltac:(lia)).
   apply (StqFastTypeQExact.requests _ _ H _ J) in W. now rewrite Z.min_l,A by lia.
Qed.
Theorem singleton :
 exists i,(i<8)%nat /\ StqFastTypeQExact.writer st (StqFastTypeQReverse.pos st j) i /\
 forall b,(b<8)%nat -> flag_of st (owner j b)=Nat.eqb i b.
Proof.
 destruct (certified j J) as [L O].
 destruct (StqFastTypeQReverse.some d st H (owner j) _ (fun t Y0=>width _ _ (O t Y0)) L W) as [i [I V]].
 pose proof (selected i I V) as T.
 exists i. refine (conj I (conj T _)). intros b B.
 destruct (Nat.eq_dec i b) as [->|D];[now rewrite Nat.eqb_refl|].
 rewrite (proj2 (Nat.eqb_neq i b) D).
 destruct (flag_of st (owner j b)) eqn:E;[|reflexivity].
 exfalso. exact (D (StqFastTypeQExact.unique _ _ _ _ T (selected b B E))).
Qed.
End Logic.
End StqFastTypeQIdUnique.
