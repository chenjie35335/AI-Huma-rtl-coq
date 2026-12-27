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
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecZero HumaDutSpecFlush HumaDutSpecTimeline HumaDutSpecCheckpoint
 HumaDutSpecAnchor HumaDutSpecMap HumaDutSpecLast HumaDutWbRobRetained.
From Huma Require Import HumaDutSpecBank0 HumaDutSpecChoose HumaDutSpecRegister HumaDutSpecRestore HumaDutSpecSnapshot HumaDutSpecClock HumaDutMoveSample HumaDutGprPermitPins HumaDutStateNextPriority.
Import StateNextMap MatchTree.
From Huma Require Import HumaDutSpecSavePins.
Import SpecSavePins.
From Huma Require Import HumaDutSpecSaveWires HumaDutSpecSavePort.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutStateNextExclusive HumaDutResultCheck HumaDutResult.
From Huma Require Import HumaDutCsrPathFreeChoice HumaDutCsrPathSnapSelect.
From Huma Require Import HumaDutCsrPathSnapPins HumaDutStateNextCount HumaDutStateNextCounter
 HumaDutStateNextBalance HumaDutStateNextCounterPort HumaDutStateNextReusedTag HumaDutStateNextPushIndex.
From Huma Require Import HumaDutCsrPathRefPins HumaDutRobDoneTally HumaDutRobDoneDispatch HumaDutRobDoneCursor HumaDutExDivTrace.
From Huma Require Import HumaDutCsrPathRefEdge HumaDutStateNextPushPayload HumaDutCsrPathFreeClaim.
From Huma Require Import HumaDutCsrPathRefVolume HumaDutCsrPathFreeBudget HumaDutCsrPathSnapRepair.
From Huma Require Import HumaDutCsrPathRefBudget HumaDutStqFastTypeQBUnited HumaDutStqFastTypeQPlain
 HumaDutCsrPathSnapInvariant HumaDutCsrPathExtraTag.
From Huma Require Import HumaDutCsrPathRefLocal HumaDutStateNextPoolHistory HumaDutStateNextPushEvent.
From Huma Require Import HumaDutCsrPathRefGap HumaDutCsrPathMarkerOrigin.
From Huma Require Import HumaDutCsrPathRefSeed HumaDutCsrPathLimitArrival HumaDutCsrPathOldRelease.
From Huma Require Import HumaDutCsrPathRefBound.
From Huma Require Import HumaDutCsrPathRefPositive.
Module CsrPathRefConserve.
Import CsrPathRefEdge CsrPathRefPositive CsrPathRefBound CsrPathRefSeed CsrPathFreeClaim
 CsrPathFreeBudget RobTally StateNextPushIndex WbRobRetained.
Local Opaque volume.
Lemma reset init env s j:DutTrace.legal init env s (S j) -> ExDivTrace.rst env j=false ->
 33<=mass (fst(s(S j))) O.
Proof.
 intros L R. assert (Z:volume (fun v=>CsrPathRefPins.seed (Z.to_nat v)) 128=33) by (vm_compute;reflexivity).
 rewrite <-Z. unfold mass. apply CsrPathRefPositive.mono. intros v V. unfold state. rewrite CsrPathRefBudget.at_start.
 pose proof (tick _ _ _ _ (Z.to_nat v) L ltac:(lia)) as E. rewrite R,Z2Nat.id in E by lia.
 rewrite E;lia.
Qed.
Definition preserved st:=
 (forall i,(i<8)%nat -> alloc st i=true -> refs st (Prf.preg st i) i=0) /\
 (forall v,0<=v<128 -> refs st v 8<8).
Lemma next_mass init env s j:DutTrace.legal init env s (S j) -> ExDivTrace.rst env j=true ->
 let st:=fst(s j) in preserved st -> mass st O+takes st<=mass (fst(s(S j))) O+gives st.
Proof.
 intros L R st [F M]. pose proof (DutEdge.previous _ _ _ _ L) as K.
 assert (A:mass st 8<=mass (fst(s(S j))) O).
 { unfold mass. apply CsrPathRefPositive.mono. intros v V. unfold state. rewrite CsrPathRefBudget.at_start.
   pose proof (tick _ _ _ _ (Z.to_nat v) L ltac:(lia)) as E. rewrite R,Z2Nat.id in E by lia.
   rewrite E. fold st. specialize (M v V). unfold score,CsrPathRefVolume.state.
   destruct (Z.ltb_spec 0 (refs st v 8)).
   - rewrite Z.mod_small by lia. rewrite (proj2 (Z.ltb_lt 0 (refs st v 8)) ltac:(lia));lia.
   - destruct (0<?refs st v 8 mod 8);cbn [Z.b2z];lia. }
 assert (T:forall n,(n<=8)%nat -> mass st O+tally (alloc st) n<=mass st n+tally (frees st) n).
 { induction n as [|n IH];intro N;[cbn [tally];lia|]. specialize (IH ltac:(lia)).
   pose proof (change_slot _ _ _ _ _ K N (F _ N)) as D. cbv zeta in D. fold st in D. cbn [tally];lia. }
 specialize (T 8%nat ltac:(lia)). unfold takes,gives,rank. lia.
Qed.
Definition safe env (s:nat->IFF) k:=forall j,(0<j<k)%nat -> ExDivTrace.rst env j=true -> preserved (fst(s j)).
Lemma series init env s p q:DutTrace.legal init env s p -> safe env s p ->
 (q<p)%nat -> ExDivTrace.rst env q=false -> (forall u,(q<u<p)%nat -> ExDivTrace.rst env u=true) ->
 33+total takes s q p<=mass (fst(s p)) O+total gives s q p.
Proof.
 induction p as [|p IH];intros L G T Q R;[lia|]. cbn [total].
 destruct (Nat.ltb_spec q p) as [P|P].
 - pose proof (IH (DutEdge.previous _ _ _ _ L) ltac:(intros j J;apply G;lia) P Q ltac:(intros;apply R;lia)).
   pose proof (next_mass _ _ _ _ L (R p ltac:(lia)) (G p ltac:(lia) (R p ltac:(lia)))) as X. cbv zeta in X. lia.
 - assert (p=q) by lia. subst p. pose proof (reset _ _ _ _ L Q). lia.
Qed.
Theorem sufficient init env s k:DutTrace.legal init env s k -> safe env s k -> CsrPathSnapRepair.balanced env s k.
Proof.
 intros L G q j J Q R _ _. pose proof (prefix _ _ _ _ (S j) L ltac:(lia)) as P.
 pose proof (series _ _ _ _ q P ltac:(intros u U;apply G;lia) ltac:(lia) Q ltac:(intros;apply R;lia)).
 pose proof (start_mass (fst(s(S j)))). unfold funded. lia.
Qed.
End CsrPathRefConserve.
