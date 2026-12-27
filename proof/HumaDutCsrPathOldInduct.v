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
From Huma Require Import HumaDutCsrPathFreeBudget HumaDutCsrPathFreeFire HumaDutCsrPathOldRelease
 HumaDutCsrPathOldLaunch HumaDutCsrPathOldMaintain HumaDutCsrPathOldSwitch HumaDutCsrPathOldLookup
 HumaDutSpecTimeline HumaDutSpecSwitch.
Module CsrPathOldInduct.
Import CsrPathOldMaintain CsrPathFreeBudget CsrPathFreeFire StateNextWindow StateNextPoolHistory WbRobRetained.
Definition guards env s k :=
 (forall q j,(q<j<k)%nat -> ExDivTrace.rst env q=false ->
  (forall r,(q<r<=j)%nat -> ExDivTrace.rst env r=true) ->
  flag (fst(s j)) 89879=true -> total gives s q (S j)<=32 -> funded s q (S j)) /\
 (forall j,(0<j<k)%nat -> ExDivTrace.rst env j=true -> restored (fst(s j))) /\
 forall j i t m p,(j<k)%nat -> CsrPathOldRelease.launched env s j i t m p ->
   CsrPathOldLaunch.hit (fst(s p)) m=true -> CsrPathOldLaunch.bypass (fst(s p)) m<>0.
Section Run.
Variables init:State.
Variables (env:nat->State) (s:nat->IFF) (k:nat).
Hypothesis L:DutTrace.legal init env s k.
Hypothesis G:guards env s k.
Lemma released j a i:(j<k)%nat ->
 (forall p,(0<p<j)%nat -> sound (fst (s p))) ->
 ~StateNextRetiredTag.physical env s j a 0 i.
Proof.
 intros J S0 P. destruct (CsrPathOldRelease.physical _ _ _ _ _ _ _ (prefix _ _ _ _ (S j) L J) P)
   as (t&m&p&V&X). pose proof V as (A&W&_).
 pose proof (proj1 (proj1 A)) as T. pose proof (proj1 (proj1 (proj2 A))) as M.
 destruct W as (B&_&_&D&F&_). unfold CsrPathOldLaunch.old in X.
 destruct (CsrPathOldLaunch.hit _ _) eqn:Y;[exact (proj2 (proj2 G) _ _ _ _ _ J V Y X)|].
 destruct p as [|p];[lia|].
 pose proof (prefix _ _ _ _ (S p) L ltac:(lia)) as H.
 pose proof (CsrPathOldLookup.range _ _ _ _ _ H M D F) as R.
 destruct (Frame.at_edge _ _ _ _ H) as [d U].
 rewrite (CsrPathOldLookup.lookup _ _ _ U M R) in X.
 exact (S0 (S p) ltac:(lia) _ R X).
Qed.
Lemma budget p a:(p<=k)%nat -> 0<=a<128 ->
 forall q j,(q<j<p)%nat -> ExDivTrace.rst env q=false -> kept env s a q p -> 95<=a ->
 ~CsrPathFreeRecover.overrun (fst(s j)).
Proof.
 intros P A q j J R W B (_&H0&_&F&T).
 pose proof (prefix _ _ _ _ (S j) L ltac:(lia)) as LP.
 destruct (CsrPathFreeBudget.replay _ _ _ _ a q LP ltac:(lia) ltac:(lia) R ltac:(unfold kept;intros;apply W;lia)) as [X [D E]].
 pose proof (proj1 G q j ltac:(lia) R ltac:(intros r U;exact (proj1 (W r ltac:(lia)))) F ltac:(lia)) as C.
 unfold funded in C.
 unfold CsrPathFreeHole.tailptr in D. rewrite (StateNextPushSpan.tail _ _ _ _ LP),(proj1 (W j J)) in D.
 rewrite (CsrPathFreeCursor.step _ _ _ _ LP),(proj1 (W j J)) in X.
 change (CsrPathFreeHole.tailptr (fst(s j))+gives (fst(s j))<word (fst(s j)) 218442) in T.
 unfold StateNextPushRank.position in D. fold (CsrPathFreeHole.tailptr (fst(s j))) (gives (fst(s j))) in D.
 pose proof (Z.mod_le (CsrPathFreeHole.tailptr (fst(s j))+gives (fst(s j))) 128).
 assert (B0:0<=CsrPathFreeHole.tailptr (fst(s j))+gives (fst(s j))).
 { pose proof (packet (fst(s j))). lia. }
 lia.
Qed.
Lemma fresh j:(0<j<=k)%nat -> ExDivTrace.rst env j=true ->
 (forall p,(0<p<j)%nat -> sound (fst(s p))) -> healthy (fst(s j)).
Proof.
 intros J R Q m M U X. pose proof (prefix _ _ _ _ j L (proj2 J)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (CsrPathFreeValid.granted _ _ _ H M (issued _ _ _ H M U)) as (h&I&V).
 destruct (CsrPathFreeTag.selected _ _ H _ _ M I V) as [D E].
 set (a:=address (fst(s j)) h) in *. assert (A:0<=a<128) by (apply Z.mod_pos_bound;lia).
 destruct (latest _ _ _ _ a 0 P (proj1 J) A (eq_trans (eq_sym E) X)) as (q&T&Z&W).
 destruct Z as [[B Y]|Write].
 - assert (F:95<=a) by (destruct (a<?95) eqn:K;[lia|apply Z.ltb_ge in K;lia]).
   apply (CsrPathFreeRecover.excluded _ _ _ _ h P (proj1 D)
     (fun u v J0 R0 W0=>budget j a (proj2 J) A u v J0 R0 W0 F)).
   exact (conj F (ex_intro _ q (conj T (conj B W)))).
 - assert (Last:last env s a 0 j q) by exact (conj T (conj (or_intror Write) W)).
   destruct (StateNextRetiredTag.retired _ _ _ _ a 0 q P R A Last Write) as [l Phys].
   exact (released q a l ltac:(lia) ltac:(intros;apply Q;lia) Phys).
Qed.
Lemma maintained j:(0<j<=k)%nat -> sound (fst(s j)).
Proof.
 induction j as [j IH] using lt_wf_ind. intro J. destruct j as [|j];[lia|].
 pose proof (prefix _ _ _ _ (S j) L (proj2 J)) as P.
 destruct (Nat.eq_dec j O) as [Z|N];[apply (CsrPathOldMaintain.step _ _ _ _ P);auto|].
 destruct (ExDivTrace.rst env j) eqn:R.
 - apply (CsrPathOldMaintain.step _ _ _ _ P). right. split;[apply IH;lia|].
   split;[apply fresh;[lia|exact R|intros;apply IH;lia]|exact (proj1 (proj2 G) j ltac:(lia) R)].
 - intros r B. rewrite (from_map _ _ _ _ _ P B).
   pose proof (DutEdge.previous _ _ _ _ P) as V.
   pose proof (CsrPathOldSwitch.select _ _ _ _ (Z.to_nat r) V ltac:(lia)) as X.
   rewrite Z2Nat.id in X by lia. rewrite X.
   destruct (MatchDecodeBus.reset _ _ _ _ V) as (d&H&T).
   change (MatchDecodeBus.powered (env j)=false) in R. rewrite R in T.
   destruct (Retire.reset_path _ _ false H T) as [_ K]. unfold flag,word at 1. rewrite K.
   change (SpecSwitch.slice StateNextBundlePins.reset_map r<>0).
   destruct (Z.eq_dec r 32) as [->|D];[discriminate|]. rewrite SpecTimeline.reset_value by lia. lia.
Qed.
Theorem clean n:CsrPathFreeRetire.clean env s k n.
Proof.
 apply (CsrPathFreeBudget.safe _ _ _ _ _ L).
 intros t m Alloc p Window h I V a. pose proof (proj1 Window) as B.
 pose proof (proj1 (proj1 Alloc)) as T. split.
 - intros q j J R W _ F C. exact (proj1 G q j ltac:(lia) R
     (fun r U=>proj1 (W r ltac:(lia))) F C).
 - intros (j&i&[J _]&P). exact (released j a i ltac:(lia) ltac:(intros;apply maintained;lia) P).
Qed.
End Run.
End CsrPathOldInduct.
