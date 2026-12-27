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
Module CsrPathRefBudget.
Import CsrPathRefEdge CsrPathRefVolume CsrPathFreeBudget CsrPathFreeClaim RobTally StateNextPushIndex StateNextPushPayload.
Definition collision st i:= alloc st i && negb (enter st i).
Definition overflow st i:= leave st i && negb (frees st i).
Definition fee st:=tally (collision st) 8 + tally (overflow st) 8.
Lemma modulo f n:volume (fun v=>f v mod 8) n=volume f n.
Proof.
 induction n;[reflexivity|]. cbn [volume]. rewrite IHn. unfold score.
 replace (- (f (Z.of_nat n) mod 8)) with (0 - (f (Z.of_nat n) mod 8)) by lia. rewrite Zminus_mod_idemp_r by lia. rewrite Z.sub_0_l. reflexivity.
Qed.
Lemma at_start st v: state st O v=StateNextCounterPort.count st v.
Proof.
 unfold state,refs,StateNextReusedTag.changes. cbn [tally];lia.
Qed.
Lemma update init env s j:DutTrace.legal init env s (S j) ->
 mass (fst(s(S j))) O=if ExDivTrace.rst env j then mass (fst(s j)) 8 else 231.
Proof.
 intro L. unfold mass. destruct (ExDivTrace.rst env j) eqn:R.
 - rewrite <- (modulo (state (fst(s j)) 8) 128).
   apply CsrPathRefVolume.same. intros v V. rewrite at_start.
   pose proof (CsrPathRefEdge.tick _ _ _ _ (Z.to_nat v) L ltac:(lia)) as E.
   rewrite R,Z2Nat.id in E by lia. exact E.
 - replace 231 with (volume (fun v=>CsrPathRefPins.seed (Z.to_nat v)) 128) by (vm_compute;reflexivity).
   apply CsrPathRefVolume.same. intros v V. rewrite at_start.
   pose proof (CsrPathRefEdge.tick _ _ _ _ (Z.to_nat v) L ltac:(lia)) as E.
   rewrite R,Z2Nat.id in E by lia. exact E.
Qed.
Lemma bound st:0<=mass st O<=896.
Proof. exact (bounded (state st O) 128). Qed.
Local Opaque volume mass.
Lemma missing f g n:tally f n<=tally g n+tally (fun i=>f i && negb (g i)) n.
Proof.
 induction n as [|n IH];cbn [tally];[lia|].
 destruct (f n),(g n);cbn [andb negb Z.b2z];lia.
Qed.
Lemma delta st:8*(takes st-gives st-fee st)<=mass st 8-mass st O.
Proof.
 rewrite CsrPathRefVolume.packet. unfold takes,gives,rank,fee,collision,overflow.
 pose proof (missing (alloc st) (enter st) 8). pose proof (missing (leave st) (frees st) 8). lia.
Qed.
Theorem history init env s p q:DutTrace.legal init env s p -> (q<p)%nat ->
 ExDivTrace.rst env q=false -> (forall u,(q<u<p)%nat -> ExDivTrace.rst env u=true) ->
 8*(total takes s q p-total gives s q p-total fee s q p)<=mass (fst(s p)) O-231.
Proof.
 induction p as [|p IH];intros L T Q R;[lia|]. rewrite (update _ _ _ _ L).
 cbn [total]. destruct (Nat.ltb_spec q p) as [B|B].
 - rewrite (R p ltac:(lia)). pose proof (IH (DutEdge.previous _ _ _ _ L) B Q ltac:(intros;apply R;lia)).
   pose proof (delta (fst(s p))). lia.
 - replace p with q by lia. rewrite Q. lia.
Qed.
Lemma coverage init env s p q:DutTrace.legal init env s p -> (q<p)%nat ->
 ExDivTrace.rst env q=false -> (forall u,(q<u<p)%nat -> ExDivTrace.rst env u=true) ->
 total takes s q p<=83+total gives s q p+total fee s q p.
Proof.
 intros L T Q R. pose proof (history _ _ _ _ _ L T Q R) as H.
 pose proof (bound (fst(s p))) as B. lia.
Qed.
Definition safe env s k:=
 forall q j,(q<j<k)%nat -> ExDivTrace.rst env q=false ->
  (forall r,(q<r<=j)%nat -> ExDivTrace.rst env r=true) ->
  flag (fst(s j)) 89879=true -> total gives s q (S j)<=32 -> total fee s q (S j)<=12.
Theorem sufficient init env s k:DutTrace.legal init env s k -> safe env s k ->
 CsrPathSnapRepair.balanced env s k.
Proof.
 intros L G q j J Q R F N. specialize (G _ _ J Q R F N).
 pose proof (coverage _ _ _ _ q (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) ltac:(lia) Q
   ltac:(intros;apply R;lia)). unfold funded. lia.
Qed.
End CsrPathRefBudget.
