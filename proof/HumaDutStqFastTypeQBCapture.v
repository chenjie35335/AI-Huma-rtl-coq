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
From Huma Require Import HumaDutStqFastTypeQBLayout HumaDutExLoadBits HumaDutRobFlags.
From Huma Require Import HumaDutStqFastTypeQBClear.
Module StqFastTypeQBCapture.
Import StqUpdate StqFastTypeQBLayout StqFastTypeQBClear.
Local Opaque pins all.
Definition written st q:=grab st (payload q) 3 32.
Theorem update start env s j q :
 DutTrace.legal start env s (S j) -> 0<=q<64 ->
 let st:=fst (s j) in let after:=fst (s (S j)) in
 tag after q=(if SqNextControl.fresh st q then written st q else lower st q).
Proof.
 intros L Q st after. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (check _ Q) as (J&_&B&C&_&_&_&G&Z0&A). destruct (StqUpdate.valid _ Q) as (V&F&_).
 pose proof (fragment _ _ H (payload q) 44 3 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F) as Y.
 pose proof (LoadAddress.combine d st 32 5 _ (RV.lit 5 0) _ 0 ltac:(lia) ltac:(lia) Y
    (conj (A:=0<=0<2^5) ltac:(lia) eq_refl)) as P.
 pose proof (LoadAddress.combine _ _ 2 3 _ _ _ _ ltac:(lia) ltac:(lia)
    (full _ _ H _ 2 ltac:(lia) B) (full _ _ H _ 3 ltac:(lia) C)) as X.
 pose proof (full _ _ H _ 32 ltac:(lia) (member_driven _ _ _ G)) as T.
 pose proof (LoadAddress.combine _ _ 32 5 _ _ _ _ ltac:(lia) ltac:(lia) T X) as N.
 pose proof (Stq.result _ _ H _ _ _ _ Z0 (proj2 (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ Z0 ltac:(lia)
   (flagbit _ _ H _ V) P N))) as E.
 destruct (fragment _ _ H _ 37 5 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (member_driven _ _ _ Z0)) as [M S0].
 pose proof (resize_same d st 32 _ _ ltac:(lia) M S0) as R.
 pose proof (U _ _ _ A eq_refl eq_refl _ R) as W. cbn [RV.lhs] in W.
 unfold tag. rewrite <-J. unfold word at 1. fold st after in W. rewrite W. fold st in E.
 unfold grab at 1. rewrite E. unfold SqNextControl.fresh,a. destruct (flag_of st (alloc (port_at q))).
 - rewrite cut_split by lia. change (cut (written st q) 0 32=written st q).
   rewrite cut_zero by lia. exact (Z.mod_small _ _ (proj1 Y)).
 - rewrite cut_split by lia. change (cut (lower st q) 0 32=lower st q).
   rewrite cut_zero by lia. exact (Z.mod_small _ _ (proj1 T)).
Qed.
Theorem bit_at start env s j q k :
 DutTrace.legal start env s (S j) -> 0<=q<64 -> 0<=k<32 ->
 let st:=fst (s j) in let after:=fst (s (S j)) in
 Z.testbit (tag after q) k=
 if SqNextControl.fresh st q then Z.testbit (written st q) k
 else if MemReadyStore.live st q then Z.testbit (tag st q) k && negb (cleared st k)
 else Z.testbit (tag st q) k.
Proof.
 intros L Q K st after. unfold after. rewrite (update _ _ _ _ _ L Q). fold st.
 destruct (SqNextControl.fresh st q) eqn:F;[reflexivity|].
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [A B]]].
 assert (R:routed d st).
 { intros f p n U. unfold input_at in U.
   destruct (row_at inputs p n) as [[k0 w b0 a0 e]|] eqn:D;[|contradiction].
   destruct a0;[contradiction|]. change (k0=f) in U. subst f.
   destruct (B _ _ _ D) as [v [_ V]]. eexists. exact (eq_trans (A _ _ _ D) V). }
 rewrite (held d st H q Q R F),(active d st H q Q).
 destruct (MemReadyStore.live st q);[exact (masked d st H q Q k K)|reflexivity].
Qed.
End StqFastTypeQBCapture.
