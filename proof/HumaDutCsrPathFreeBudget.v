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
From Huma Require Import HumaDutStateNextMux HumaDutStateNextArray HumaDutStateNextWindow HumaDutStateNextDepth.
From Huma Require Import HumaDutResetOffers HumaDutResetDispatch HumaDutResetRename HumaDutArbBus HumaDutNpcNextCache HumaDutRobDoneOffers HumaDutRobDoneSpan HumaDutRobDoneTally HumaDutCsrIrq.
From Huma Require Import HumaDutCsrPathFreeOffer HumaDutStateNextPriority HumaDutStateNextBalance.
From Huma Require Import HumaDutCsrPathFreeValid HumaDutCsrPathFreeBlock.
From Huma Require Import HumaDutCsrPathFreeBits HumaDutCsrPathFreeOrigin HumaDutGprPermitFlow.
From Huma Require Import HumaDutCsrPathFreeReq HumaDutStateNextExclusive HumaDutCsrPathFreeTag.
From Huma Require Import HumaDutCsrPathFreeFire HumaDutStateNextPushRank.
From Huma Require Import HumaDutCsrPathFreeSum HumaDutExDivTrace HumaDutStateNextPushSpan HumaDutStateNextPushIndex HumaDutStateNextPoolHistory HumaDutStateNextSeed HumaDutCsrPathFreeZero.
From Huma Require Import HumaDutCsrPathFreeHead HumaDutCsrPathFreeRetire HumaDutCsrPathFreeOrigin HumaDutStateNextRetiredTag.
From Huma Require Import HumaDutCsrPathFreeSnapshot HumaDutSpecClock HumaDutSpecCheckpoint
 HumaDutSpecRegister HumaDutCsrPathFreeHole HumaDutCsrPathFreeGuard HumaDutStateNextPushEvent HumaDutStateNextReusedTag HumaDutWbRobNonzero.
From Huma Require Import HumaDutCsrPathFreeClaim HumaDutCsrPathFreeCursor HumaDutCsrPathFreeRecover.
Module CsrPathFreeBudget.
Import CsrPathFreeHole CsrPathFreeClaim CsrPathFreeCursor CsrPathFreeRecover
 StateNextWindow StateNextPushIndex StateNextPushSpan StateNextPoolHistory.
Definition takes st:=RobTally.tally (alloc st) 8.
Definition gives st:=rank st 8.
Fixpoint total (f:State->Z) (s:nat->IFF) (k p:nat) :=
 match p with O=>0 | S j=>if Nat.ltb k j then total f s k j + f (fst(s j)) else 0 end.
Definition funded s k p:=total takes s k p<=95+total gives s k p.
Lemma packet st:0<=takes st<=8 /\ 0<=gives st<=8.
Proof. exact (conj (RobTally.range (alloc st) 8) (RobTally.range (frees st) 8)). Qed.
Lemma replay init env s p a k:
 DutTrace.legal init env s p -> 95<=a<128 -> (k<p)%nat -> ExDivTrace.rst env k=false ->
 kept env s a k p ->
 let st:=fst(s p) in
 0<=cursor st<=total takes s k p /\ tailptr st=95+total gives s k p /\ 95<=tailptr st<=a.
Proof.
 induction p as [|p IH];intros L A K R W st;[lia|].
 unfold st,tailptr. rewrite (CsrPathFreeCursor.step _ _ _ _ L),(tail _ _ _ _ L).

 cbn [total]. destruct (Nat.ltb_spec k p) as [N|N];[|assert (p=k) by lia;subst p;rewrite R;lia].
 destruct (W p ltac:(lia)) as [Z F]. rewrite Z.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (IH P A N R ltac:(unfold kept;intros;apply W;lia)) as [G [B T]].
 destruct (Frame.at_edge _ _ _ _ P) as [d H]. set (x:=fst (s p)) in *.
 pose proof (proj2 (enabled _ _ a H ltac:(lia))) as Y.
 assert (D:gives x<=a-tailptr x).
 { apply Z.nlt_ge. intro U. rewrite (Y ltac:(unfold distance;fold (tailptr x);rewrite Z.mod_small by lia;exact U)) in F. discriminate. }
 rewrite (advanced _ _ H). unfold StateNextPushRank.position. fold (tailptr x) (takes x) (gives x).
 destruct (packet x) as [M E].
 rewrite (Z.mod_small (tailptr x+gives x) 128) by lia.
 pose proof (Z.mod_pos_bound (cursor x+takes x) 128 ltac:(lia)).
 pose proof (Z.mod_le (cursor x+takes x) 128 ltac:(lia) ltac:(lia)). lia.
Qed.
Definition guards env s k n :=
 forall t m, WbRobNonzero.allocated_lane s k n t m ->
 forall p, CsrPathFreeOrigin.window env s t m p ->
 forall h,(h<8)%nat -> CsrPathFreeTag.pick (fst(s p)) m h=true ->
 let a:=address (fst(s p)) h in
 (forall q j,(q<j<p)%nat -> ExDivTrace.rst env q=false -> kept env s a q p -> 95<=a ->
   flag (fst(s j)) 89879=true -> total gives s q (S j)<=32 -> funded s q (S j)) /\
 ~StateNextRetiredTag.released_from env s p a 0.
Lemma safe init env s k n:
 DutTrace.legal init env s k -> guards env s k n -> CsrPathFreeRetire.clean env s k n.
Proof.
 intros L G. apply (CsrPathFreeRecover.safe _ _ _ _ _ L).
 intros t m Alloc p Window h H Y a. destruct (G _ _ Alloc _ Window _ H Y) as [C N]. split;[|exact N].
 intros q j J R W B (_&H0&_&F&T).
 pose proof (proj1 Window) as I. pose proof (proj1 (proj1 Alloc)) as U.
 pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as LP.
 assert (A:0<=a<128) by (apply Z.mod_pos_bound;lia).
 destruct (replay _ _ _ _ a q LP ltac:(lia) ltac:(lia) R ltac:(unfold kept;intros;apply W;lia)) as [X [D E]].
 specialize (C q j J R W B F ltac:(lia)). unfold funded in C.
 unfold tailptr in D. rewrite (tail _ _ _ _ LP),(proj1 (W j J)) in D.
 rewrite (CsrPathFreeCursor.step _ _ _ _ LP),(proj1 (W j J)) in X.
 change (tailptr (fst(s j))+gives (fst(s j))<word (fst(s j)) 218442) in T.
 unfold StateNextPushRank.position in D. fold (tailptr (fst(s j))) (gives (fst(s j))) in D.
 pose proof (Z.mod_le (tailptr (fst(s j))+gives (fst(s j))) 128).
 assert (B0:0<=tailptr (fst(s j))+gives (fst(s j))).
 { pose proof (packet (fst(s j))). lia. }
 lia.
Qed.
End CsrPathFreeBudget.
