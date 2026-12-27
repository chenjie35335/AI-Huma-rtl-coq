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
 HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace
 HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQOrigin HumaDutNpcNextGates HumaDutNpcNextExpect
 HumaDutNpcNextCarry HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb
 HumaDutSqNextFields HumaDutSqNextEntries HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQFall HumaDutStqFastTypeQSeen HumaDutStqCommit HumaDutNpc
 HumaDutLdEnable HumaDutSqNextGeneration.
From Huma Require Import HumaDutStqFastTypeQOwned.
From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray.



From Huma Require Import HumaDutRobDoneDispatch.
From Huma Require Import HumaDutRobDoneSend.

From Huma Require HumaStoreChecker.

From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.



From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity.
From Huma Require Import HumaDutNpcNextPacket HumaDutNpcDeepLaunch HumaDutNpcDeepRelay
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextDispatch.
Module StqFastTypeQBranch.
(* A classification obligation at the BRU launch, independent of the
   retirement slot and of any wait-bit transition. *)
Definition sound st :=
 forall l,flag st (RobExecute.issued l)=true ->
 (NpcDeepLaunch.opcode st l=0 \/ NpcDeepLaunch.opcode st l=2) ->
 let n:=Z.to_nat (RobIssueData.source st l) in
 StateNextLocal.in_window st n /\
 (NpcNextDispatch.ty st n=1 \/ NpcNextDispatch.ty st n=2 \/ NpcNextDispatch.ty st n=4).
Definition window (s:nat->IFF) a j := forall t,(a<=t /\ S t<j)%nat -> sound (fst (s t)).
Lemma stored start env s j h a b t :
 DutTrace.legal start env s j -> StqFastTypeQOwned.packet env s j h a b -> (a<t<=j)%nat ->
 let n:=RobPhysical.index (fst (s j)) h in (n<128)%nat ->
 NpcNextDispatch.ty (fst (s t)) n=Npc.ty (fst (s j)) h.
Proof.
 intros L [[J [C U]] [F [_ [V [Y _]]]]] T n N. fold n in C,U,F,V.
 pose proof (WbRobRetained.prefix _ _ _ _ t L (proj2 T)) as O.
 assert (R:RobHistory.continuous env s a t n).
 { split;[lia|]. split;[intros m M;apply C;lia|intros m M;apply U;lia]. }
 destruct (StqFastTypeQOrigin.history _ _ _ _ n a O N R F) as [k [_ [X [_ W]]]].
 rewrite V in X. injection X as <-.
 rewrite (SqNextReplay.history _ _ _ _ (n mod 8)%nat (n/8)%nat O ltac:(apply Nat.mod_upper_bound;lia)
    ltac:(apply Nat.div_lt_upper_bound;lia)) in W. cbn [fst] in W. rewrite Y. exact W.
Qed.
Lemma no_hit start env s j h a b t l :
 DutTrace.legal start env s j -> StqFastTypeQOwned.packet env s j h a b -> Npc.ty (fst (s j)) h=6 ->
 (0<a<=t)%nat -> (S t<j)%nat -> sound (fst (s t)) ->
 let n:=RobPhysical.index (fst (s j)) h in (n<128)%nat ->
 NpcNextPort.hit (fst (s (S t))) l (Z.of_nat n)=false.
Proof.
 intros L P K A T R n N.
 destruct (NpcNextPort.hit (fst (s (S t))) l (Z.of_nat n)) eqn:E;[|reflexivity]. exfalso.
 unfold NpcNextPort.hit in E. apply andb_true_iff in E as [I D]. apply Z.eqb_eq in D.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as O.
 destruct (NpcDeepRelay.issue _ _ _ _ _ O I) as [B (_&_&_&_&_&_&_&_&X)].
 specialize (R l (proj2 (NpcDeepLaunch.recent _ _ _ _ _ O I)) B).
 rewrite <-X,D,Nat2Z.id in R. destruct R as [U V].
 destruct (Nat.eq_dec a t) as [->|W].
 - destruct t as [|t];[lia|]. pose proof (DutEdge.previous _ _ _ _ O) as G.
   destruct (RobCapacity.on_trace _ _ _ _ G) as [C M]. destruct (Frame.at_edge _ _ _ _ G) as [d H].
   apply (RobSurvivor.member _ _ N) in U as [x [Q Z0]].
   pose proof (proj1 (proj2 P)) as F. fold n in F.
   rewrite (RobRetention.replaced _ _ N),(RobAllocation.occupied _ _ H _ _ C M N Q Z0) in F. discriminate.
 - unfold n in V. rewrite (stored _ _ _ _ _ _ _ t L P ltac:(lia) N),K in V. lia.
Qed.
Theorem isolated start env s j h a b :
 DutTrace.legal start env s j -> StqFastTypeQOwned.packet env s j h a b -> Npc.ty (fst (s j)) h=6 ->
 (0<a)%nat -> window s a j ->
 let n:=RobPhysical.index (fst (s j)) h in (n<128)%nat -> StqFastTypeQSeen.isolated s a j n.
Proof.
 intros L P K A W n N [|t] T _;[lia|].
 unfold StqFastTypeQFall.branch,n. rewrite (no_hit _ _ _ _ _ _ _ t false L P K ltac:(lia) ltac:(lia) (W t ltac:(lia)) N).
 exact (no_hit _ _ _ _ _ _ _ t true L P K ltac:(lia) ltac:(lia) (W t ltac:(lia)) N).
Qed.
End StqFastTypeQBranch.
