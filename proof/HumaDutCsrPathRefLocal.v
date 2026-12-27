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
Module CsrPathRefLocal.
Import CsrPathRefEdge CsrPathRefVolume CsrPathFreeBudget CsrPathFreeClaim RobTally StateNextPushIndex StateNextPushPayload CsrPathRefBudget.
Definition conditions st:=
 forall i,(i<8)%nat -> Reclaim.enabled st i=true ->
 (alloc st i=true -> refs st (Prf.preg st i) i mod 8=0) /\
 let after:=refs st (released st i) (S i) in after<>8 /\ after<>(-8).
Lemma exact_release init env s j i:DutTrace.legal init env s j -> (i<8)%nat ->
 let st:=fst(s j) in
 overflow st i=true <-> Reclaim.enabled st i=true /\
 (refs st (released st i) (S i)=8 \/ refs st (released st i) (S i)=(-8)).
Proof.
 intros L I st. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 pose proof (StateNextReusedTag.on_trace _ _ _ _ _ L I) as E. cbv zeta in E. fold st in E.
 set (v:=released st i) in *.
 assert (V:0<=v<128) by exact (bitSlice_bounds 88 95 (word st (Dest.row i))).
 assert (C:0<=StateNextCounterPort.count st v<8).
 { pose proof (proj1 (CsrPathRefEdge.current _ _ (Z.to_nat v) H ltac:(lia))) as B.
   rewrite Z2Nat.id in B by lia. exact B. }
 assert (B: -8<=refs st v (S i)<16).
 { unfold refs,StateNextReusedTag.changes. pose proof (range (StateNextCount.ref st true v) (S i)).
   pose proof (range (StateNextCount.ref st false v) (S i)). lia. }
 assert (F:frees st i=true <-> Reclaim.enabled st i=true /\ refs st v (S i)=0).
 { rewrite E. unfold refs. split;intros [X Y];split;auto;lia. }
 unfold overflow,leave,zero. rewrite !andb_true_iff,Z.eqb_eq,negb_true_iff.
 fold v. set (n:=refs st v (S i)) in *. pose proof (Z.div_mod n 8 ltac:(lia)).
 assert (K:n mod 8=0 <-> n=(-8) \/ n=0 \/ n=8).
 { pose proof (Z.mod_pos_bound n 8 ltac:(lia));lia. }
 rewrite K. clear - F. destruct (frees st i),(Reclaim.enabled st i);intuition congruence.
Qed.
Lemma fee_zero init env s j:DutTrace.legal init env s j ->
 conditions (fst(s j)) -> fee (fst(s j))=0.
Proof.
 intros L G. set (st:=fst(s j)) in *.
 assert (Z:forall i,(i<8)%nat -> collision st i=false /\ overflow st i=false).
 { intros i I. split.
   - unfold collision,enter,zero. destruct (alloc st i) eqn:A;[|reflexivity].
     pose proof (proj1 (proj1 (andb_true_iff _ _) A)) as E.
     rewrite E,(proj1 (G _ I E) A),Z.eqb_refl. reflexivity.
   - apply not_true_is_false. intro X. destruct (proj1 (exact_release _ _ _ _ _ L I) X) as [E V].
     destruct (proj2 (G _ I E));tauto. }
 assert (A:forall n,(n<=8)%nat -> tally (collision st) n+tally (overflow st) n=0).
 { induction n as [|n IH];intro N;[reflexivity|]. cbn [tally]. rewrite (proj1 (Z _ N)),(proj2 (Z _ N)).
   cbn [Z.b2z]. specialize (IH ltac:(lia));lia. }
 apply A;lia.
Qed.
Definition guards env (s:nat->IFF) k:=
 forall j,(0<j<k)%nat -> ExDivTrace.rst env j=true -> conditions (fst(s j)).
Lemma safe init env s k:DutTrace.legal init env s k -> guards env s k -> CsrPathRefBudget.safe env s k.
Proof.
 intros L G q j J Q R _ _.
 assert (Y:forall p,(q<=p<=j)%nat -> total fee s q (S p)=0).
 { induction p as [|p IH];intro P;[reflexivity|].
   change ((if Nat.ltb q (S p) then total fee s q (S p)+fee (fst(s(S p))) else 0)=0).
   destruct (Nat.ltb_spec q (S p)) as [U|U];[|reflexivity].
   rewrite (IH ltac:(lia)),(fee_zero _ _ _ _
     (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(lia)) (G (S p) ltac:(lia) (R (S p) ltac:(lia)))). reflexivity. }
 rewrite Y by lia;lia.
Qed.
Definition budget env s k:= CsrPathSnapRepair.balanced env s k \/ CsrPathRefBudget.safe env s k \/ guards env s k.
Lemma sufficient init env s k:DutTrace.legal init env s k -> budget env s k -> CsrPathSnapRepair.balanced env s k.
Proof.
 intros L [G|G];[exact G|]. apply (CsrPathRefBudget.sufficient _ _ _ _ L).
 destruct G as [G|G];[exact G|exact (safe _ _ _ _ L G)].
Qed.
Theorem retiring init env s j:DutTrace.legal init env s (S j) ->
 StqFastTypeQPlain.no_atomic s (S j) -> StqFastTypeQBUnited.pending env s (S j) ->
 budget env s (S j) -> CsrPathExtraTag.retiring (fst(s (S j))).
Proof.
 intros L N A G. exact (CsrPathSnapRepair.retiring _ _ _ _ L N A (sufficient _ _ _ _ L G)).
Qed.
End CsrPathRefLocal.
