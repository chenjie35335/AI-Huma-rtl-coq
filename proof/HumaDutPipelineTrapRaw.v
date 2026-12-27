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
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate HumaDutStqFastTypeVec.
From Huma Require Import HumaDutPipelineTrapVector HumaDutStqFastTypeEval HumaDutStqFastTypePins
 HumaDutGprPermitTree HumaDutGprPermitPins HumaDutReclaim.
Module PipelineTrapRaw.
Import GprPermitTree.
Lemma inhibit d st x : observed d st -> checked (row_at cells) x ->
 Z.testbit (word st (id (root (bits x)))) 16=false -> word st (id (permit x))=0.
Proof.
 intros H [Q [V [R [T [A D]]]]] F.
  assert (U:atwidth (root (bits x)) 22).
  { destruct (bits x);cbn [tree root] in T |- *;
    [|destruct T as [_ [_ T]]|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
  pose proof (good_tap d st H 1 (t (root (bits x)) 22 16) ltac:(lia)
    ltac:(split;[exact U|cbn [t offset size];lia])) as [L G].
  rewrite <- Reclaim.extract in F by lia.
  change ((pick st 1 (t (root (bits x)) 22 16) =? 1)=false) in F.
  destruct (bool1 _ L) as [b K]. rewrite K in F,G. destruct b;[discriminate|].
  pose proof (TrapLogic.band d st H _ _ _ _ _ false _ A G (tap_bit d st H _ _ _ R)) as M.
  pose proof (TrapLogic.band d st H _ _ _ _ _ false _ D M (tap_bit d st H _ _ _ V)) as W.
  unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ W)). reflexivity.
Qed.
Import StqFastTypeTree StqFastTypeGate StqFastTypeEval.
Lemma same i:(i<8)%nat ->
 id (root (bits (StqFastTypePins.port i)))=
 id (GprPermitTree.root (GprPermitTree.bits (GprPermitPins.port i))).
Proof. intro I. do 8 (destruct i;[reflexivity|]);lia. Qed.
Lemma typed d st i : observed d st -> (i<8)%nat ->
 let x:=StqFastTypePins.port i in
 StqWrite.cut (word st (id (raw x))) 0 5=10 ->
 word st (id (GprPermitTree.permit (GprPermitPins.port i)))=0.
Proof.
 intros H I x.
 destruct (StqFastTypePins.each _ I) as (Q&T&A&D&_). fold x in Q,T,A,D.
 set (q:=queue x) in *.
 destruct (PipelineTrapVector.vector _ _ H _ Q _ T) as (z&P&F).
 pose proof (MatchFtqBus.same _ _ _ _ _ P) as E.
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 destruct (good_tap d st H 5 (t (root (bits x)) 22 17) ltac:(lia)
   ltac:(split;[exact U|cbn [t offset size];lia])) as [L G].
 pose proof (upper_ok z (proj1 P)) as B.
 assert (J:pick st 5 (t (root (bits x)) 22 17)=upper z).
 { change (bitSlice (word st (id (root (bits x)))) 17 22=upper z).
   rewrite E,bitSlice_alt by lia. unfold bitSlice',upper. rewrite Z.shiftr_div_pow2 by lia.
   unfold upper in B. rewrite Z.shiftr_div_pow2 in B by lia. exact (Z.mod_small _ _ B). }
 rewrite J in G.
 assert (V:PhysicalGuard.read d st (id (valid x)) (accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K R].
   apply (compute _ _ H _ _ _ _ _ _ A). fold q.
   unfold ev,RV.resize,RV.cast,accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K) as [b Z]. rewrite Z. destruct b;reflexivity. }
 assert (M:good d st 5 (op (raw x)) (if accepts st q then upper z else 0)).
 { split;[destruct (accepts _ _);lia|].
   apply (compute _ _ H _ _ _ _ _ _ D).
   apply Pack.resize_same;[lia|destruct (accepts _ _);lia|].
   unfold ev,band,repeat5,op,join,node,RV.cast. cbn [evalExpr sfbits].
   unfold ev in G. unfold PhysicalGuard.read in V. rewrite G,V.
   destruct (accepts st q).
   - change (value 5 (Z.land (upper z mod 2^5 mod 2^5) (Z.ones 5))=value 5 (upper z)).
     now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ B) by lia.
   - change (value 5 (Z.land (upper z mod 2^5 mod 2^5) 0)=value 5 0). now rewrite Z.land_0_r. }
 rewrite StqWrite.cut_zero by lia.
 rewrite (MatchFtqBus.same _ _ _ _ _ M),(Z.mod_small _ _ (proj1 M)).
 destruct (accepts st q);[intro Kind|discriminate].
 apply (inhibit _ _ _ H (GprPermitPins.each _ I)).
 rewrite <-(same i I). fold x. rewrite E.
 destruct (good_tap d st H 7 (t q 43 11) ltac:(lia)
   ltac:(split;[exact Q|cbn [t offset size];lia])) as [Bounds _].
 exact (PipelineTrapVector.inhibit _ _ (F (PipelineTrapVector.wires _ _ I Bounds)) Kind).
Qed.
End PipelineTrapRaw.
