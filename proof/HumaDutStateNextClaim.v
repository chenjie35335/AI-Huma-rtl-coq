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
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutStateNextSource
 HumaDutStateNextGrant HumaDutStateNextOnehot HumaDutStateNextMuxTree HumaDutStateNextMux
 HumaDutStateNextPending.
Module StateNextClaim.
Import StateNextOwner WbRobRetained StateNextInput StateNextGrant.
Definition origin st i a :=
  (elim st i = true /\ a=bypass st i) \/
  (elim st i = false /\ exists h, (h<8)%nat /\ took st h i=true /\
   flag st (id (available (line h)))=true /\ a=StateNextMuxTree.tag st h).
Definition trace (env:nat->State) (s:nat->IFF) k n a t i p :=
  (S (S t)<=k)%nat /\ unallocated s (S (S t)) k n /\
  WbRobEnqueue.targets (fst (s (S t))) n i /\
  StateNextSource.selected env s i t p /\
  origin (fst (s p)) i a.
Theorem claim start env s k n a t :
  DutTrace.legal start env s k -> (n<128)%nat -> a<>0 -> owner s k n a t ->
  exists i p, trace env s k n a t i p.
Proof.
  intros L N Z [u [[[T [A Q]] C] [M [E H]]]].
  destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d X].
  destruct (proj1 (WbRobEnqueue.allocation d _ n u X N) (conj A C)) as [i [U ->]].
  pose proof (proj1 (proj1 U)) as I.
  change (WbRobOwned.rename s t i=a) in E.
  destruct (StateNextSource.source _ _ _ _ i (prefix _ _ _ _ t L ltac:(lia)) I
    ltac:(rewrite E;exact Z)) as [p [S P]].
  exists i,p. refine (conj T (conj Q (conj U (conj S _)))).
  change (fst (packet (fst (s t)) i)=a) in E. rewrite P in E.
  unfold origin. destruct (elim (fst (s p)) i) eqn:B.
  - left. split;[reflexivity|symmetry;exact E].
  - right. split;[reflexivity|]. change (alloc (fst (s p)) i=a) in E.
    destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(pose proof (proj1 S);lia))) as [e Y].
    pose proof (StateNextMux.allocated _ _ Y i I) as F.
    unfold StateNextMux.candidate_value in F. rewrite E in F. now destruct F.
Qed.
Lemma retired_bound s m r a n : retired s m r a n -> (n<128)%nat.
Proof.
  intros (i & _ & _ & _ & <-). unfold RobPhysical.index,RobPort.address.
  pose proof (Z.mod_pos_bound (RobCursor.head (fst (s m))+Z.of_nat i) 128 ltac:(lia)). lia.
Qed.
End StateNextClaim.
