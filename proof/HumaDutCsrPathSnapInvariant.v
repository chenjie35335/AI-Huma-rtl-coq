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
From Huma Require Import HumaDutCsrPathWawProducer HumaDutCsrPathOldInduct.
From Huma Require Import HumaDutCsrPathExtraRetire HumaDutCsrPathExtraTag HumaDutCsrPathWawInduct.
From Huma Require Import HumaDutCsrPathExtraInvariant HumaDutCsrPathSnapSave HumaDutSpecRestore.
Module CsrPathSnapInvariant.
Import CsrPathOldMaintain CsrPathFreeBudget CsrPathFreeFire StateNextWindow StateNextPoolHistory WbRobRetained.
Definition enabled (s:nat->IFF) i t:=flag (fst(s t)) (id (SpecRegister.enable (SpecRegister.row i))).
Definition written env s i j:=exists t,(0<t<j)%nat /\ enabled s i t=true /\
  forall u,(t<=u<j)%nat -> ExDivTrace.rst env u=true.
Lemma last_write env s i j:written env s i j ->
 exists t,(0<t<j)%nat /\ ExDivTrace.rst env t=true /\ enabled s i t=true /\
   forall u,(t<u<j)%nat -> SpecCheckpoint.event env s i u=None.
Proof.
 induction j as [|j IH];intros (t&T&F&E);[lia|].
 destruct (enabled s i j) eqn:X.
 - exists j. split;[lia|]. split;[apply E;lia|]. split;[exact X|intros;lia].
 - assert (A:(t<j)%nat) by (destruct (Nat.eq_dec t j) as [->|];[congruence|lia]).
   destruct (IH ltac:(exists t;split;[lia|];split;[exact F|intros;apply E;lia])) as (p&P&R&Y&V).
   exists p. split;[lia|]. split;[exact R|]. split;[exact Y|].
   intros u U. destruct (Nat.eq_dec u j) as [->|];[|apply V;lia].
   change ((if ExDivTrace.rst env j then if enabled s i j then
    Some (word (fst(s j)) (id (SpecRegister.payload (SpecRegister.row i)))) else None else Some 0)=None).
   rewrite (E j ltac:(lia)),X. reflexivity.
Qed.
Definition guards env s k :=
 (forall q j,(q<j<k)%nat -> ExDivTrace.rst env q=false ->
  (forall r,(q<r<=j)%nat -> ExDivTrace.rst env r=true) ->
  flag (fst(s j)) 89879=true -> total gives s q (S j)<=32 -> funded s q (S j)) /\
 (forall j,(0<j<k)%nat -> ExDivTrace.rst env j=true -> flag (fst(s j)) 89879=false ->
    flag (fst(s j)) 236994=true -> written env s (SpecCheckpoint.number (fst(s j))) j).
Lemma sufficient init env s k:DutTrace.legal init env s k -> guards env s k -> CsrPathExtraInvariant.guards env s k.
Proof.
 induction k as [k IH] using lt_wf_ind. intros L [B R]. split;[exact B|].
 intros j J F X Y r U. pose proof (prefix _ _ _ _ j L ltac:(lia)) as P.
 set (i:=SpecCheckpoint.number (fst(s j))) in *.
 destruct (last_write _ _ _ _ (R j J F X Y)) as (t&T&D&E&V). fold i in E,V.
 assert (I:(i<32)%nat).
 { destruct (Frame.at_edge _ _ _ _ P) as [d H]. pose proof (proj1 (SpecRestore.address _ _ H)) as W.
   change (0<=word (fst(s j)) 236989<32) in W. unfold i,SpecCheckpoint.number;lia. }
 destruct t as [|t];[lia|].
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as Q.
 pose proof (IH (S t) ltac:(lia) Q ltac:(split;[intros u v W;apply B;lia|intros u W;apply R;lia])) as G.
 pose proof (CsrPathWawInduct.sufficient _ _ _ _ Q (CsrPathExtraInvariant.sufficient _ _ _ _ Q G)) as A.
 pose proof (CsrPathOldInduct.maintained _ _ _ _ Q A) as M.
 pose proof (CsrPathOldInduct.fresh _ _ _ _ Q A (S t) ltac:(lia) D ltac:(intros;apply M;lia)) as H.
 set (v:=SpecSwitch.slice (bitSlice (word (fst(s (S t))) (id (SpecRegister.payload (SpecRegister.row i)))) 0 231) r).
 assert (Z:SpecCheckpoint.saved env s j r v).
 { exists (S t). split;[lia|]. split;[exact D|]. split;[exact E|]. split;[exact V|reflexivity]. }
 change (SpecSwitch.restored (fst(s j)) r<>0). rewrite (SpecCheckpoint.restore _ _ _ _ _ _ P Z).
 exact (CsrPathSnapSave.preserved _ _ _ _ _ _ Q I U (M (S t) ltac:(lia)) H E).
Qed.
Theorem retiring init env s j:DutTrace.legal init env s (S j) -> guards env s (S j) ->
 CsrPathExtraTag.retiring (fst(s (S j))).
Proof. intros L G. exact (CsrPathExtraInvariant.retiring _ _ _ _ L (sufficient _ _ _ _ L G)). Qed.
Definition allowed env s k n:=CsrPathExtraInvariant.allowed env s k n \/ guards env s k.
Theorem clean init env s k n:DutTrace.legal init env s k -> allowed env s k n -> CsrPathFreeRetire.clean env s k n.
Proof.
 intros L A. apply (CsrPathExtraInvariant.clean _ _ _ _ _ L).
 destruct A as [A|A];[exact A|right;exact (sufficient _ _ _ _ L A)].
Qed.
End CsrPathSnapInvariant.
