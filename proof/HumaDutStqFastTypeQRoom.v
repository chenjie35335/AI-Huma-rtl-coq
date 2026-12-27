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
From Huma Require Import HumaDutStqFastTypeQSend HumaDutStqFastTypeQHit HumaDutStqFastTypeQRank HumaDutStqFastTypeQOwners HumaDutStqFastTypeQCursor HumaDutLdOwnerClass HumaDutLdOwnerShift HumaDutRobDoneEnqueue HumaDutRobDoneOffers.
From Huma Require Import HumaDutStqFastTypeQGrant HumaDutStqFastTypeQReverse HumaDutRobDoneSend HumaDutMemReadyRing.
Module StqFastTypeQRoom.
Import StqFastTypeQSend StqFastTypeQHit StqFastTypeQRank StqFastTypeQOwners StqUpdate.
Definition free st:=(64-MemReadyRing.count st) mod 128.
Definition room i:=nth i [(Pin 220340 123 536);(Pin 220368 134 154);(Pin 220397 134 157);(Pin 220425 134 160);(Pin 220454 134 163);(Pin 220482 134 166);(Pin 220511 134 169);(Pin 220540 134 172)] (Pin 0 0 0).
Definition rank7 i:=join 7 4 (RV.lit 3 0) (ref (acc i 7)).
Lemma links i : (i<8)%nat ->
 drives (grant i) 1 (VExprBinOp VBinLAnd (ref (want i)) (ref (room i))) /\
 drives (room i) 1 (VExprBinOp VBinLt (rank7 i) (node 158363)).
Proof. intro I. do 8 (destruct i;[vm_compute;split;reflexivity|]);lia. Qed.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma capacity : good d st 7 (node 158363) (free st).
Proof.
 destruct (PhysicalPc.get d st H 247222 7 856 712 ltac:(vm_compute;auto)) as [X A].
 split;[apply Z.mod_pos_bound;lia|].
 apply (compute _ _ H 158363 7 13 122 (VExprBinOp VBinSub (RV.lit 7 64) (node 247222))
    _ ltac:(vm_compute;reflexivity)). unfold ev,RV.resize,RV.cast,node. cbn [evalExpr].
 unfold rd in A. rewrite A.
 change (value 7 (Z.land (((64-word st 247222 mod 2^7) mod 2^7) mod 2^7) (Z.ones 7))
          = value 7 ((64-word st 247222) mod 2^7)).
 rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X) by lia. reflexivity.
Qed.
Lemma allowed i : (i<8)%nat -> PhysicalGuard.read d st (id (room i)) (rank st i <? free st).
Proof.
 intro I. destruct capacity as [X A].
 destruct (total d st H i I) as [Y P].
 pose proof (join_value d st 3 4 (RV.lit 3 0) (ref (acc i 7)) 0 (rank st i)
   ltac:(lia) ltac:(lia) eq_refl P) as B.
 rewrite Done.joined,Z.mul_0_l,Z.add_0_l in B by lia.
 change (ev d st (rank7 i)=value 7 (rank st i)) in B.
 apply (compute _ _ H _ _ _ _ _ _ (proj2 (links i I))). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
 unfold ev in A,B. rewrite B,A.
 change (value 1 (Z.land ((Z.b2z ((rank st i mod 2^7) <? (free st mod 2^7)) mod 2) mod 2) 1) =
    value 1 (Z.b2z (rank st i <? free st))).
 rewrite (Z.mod_small _ _ X),(Z.mod_small (rank st i) (2^7) ltac:(lia)). destruct (_ <? _);reflexivity.
Qed.
Lemma issued j : (j<8)%nat -> StqFastTypeQCursor.enabled st j=true ->
 exists i, RobEnqueue.active st i /\ req st i=true /\ rank st i=Z.of_nat j /\ Z.of_nat j<free st.
Proof.
 intros J W. destruct (certified j J) as [L O].
 destruct (StqFastTypeQReverse.some d st H (owner j) _ (fun t Y0=>width _ _ (O t Y0)) L W) as [i [I V]].
 destruct (StqFastTypeQGrant.links _ I) as [P [M [K Y]]].
 destruct (StqFastTypeQSend.checked _ I) as (F&_&_&_&_&_&_&C&_&D&_&_&S).
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ (proj1 (links i I)) (flagbit _ _ H _ D) (allowed i I)) as G.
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
 rewrite A in R. exists i. split.
 - apply (proj2 (RobSend.accept d st H i I)). rewrite <- F,<-K. exact B.
 - rewrite Y in E. exact (conj E (conj A R)).
Qed.
End Net.
End StqFastTypeQRoom.
