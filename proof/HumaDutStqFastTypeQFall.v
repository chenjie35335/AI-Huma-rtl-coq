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
From Huma Require Import HumaDutNpc.
Module StqFastTypeQFall.
Import NpcNextExpect NpcNextGates.
Definition memory st n := existsb (flag st) (early (WbRobEdge.entry n)).
Definition branch st n := NpcNextPort.hit st false (Z.of_nat n) || NpcNextPort.hit st true (Z.of_nat n).
Definition wait st n := group (RobIndex.phy_pending st n).
Lemma quiet d st n : observed d st -> (n<128)%nat -> memory st n=false -> branch st n=false ->
 NpcNextCarry.silent st (of_row (WbRobEdge.entry n)).
Proof.
 intros H N M B. apply orb_false_iff in B as [F T].
 rewrite <- (firstn_skipn 3 (of_row (WbRobEdge.entry n))). apply Forall_app. split.
 - apply Forall_forall. intros k I. destruct (flag st k) eqn:G;[|reflexivity].
   assert (R:memory st n=true) by (apply existsb_exists;exists k;exact (conj I G)). congruence.
 - destruct (NpcNextTable.lookup _ N) as [r [Y V]].
   pose proof (NpcNextGates.entry _ _ _ _ _ _ _ _ _ _ (proj2 tables)
     (nth_error_nth' WbRobEdge.tails WbRobEdge.dummy N) Y) as E.
   change (late (WbRobEdge.entry n)=branches r) in E.
   fold (late (WbRobEdge.entry n)). rewrite E. exact (bru _ _ _ _ H N V F T).
Qed.
Lemma started start env s j n i :
 DutTrace.legal start env s (S j) -> (n<128)%nat -> (i<8)%nat ->
 let st:=fst (s j) in
 flag st PhysicalGuard.running=true -> WbRobEdge.replaced st n=true ->
 StqFastTypeQLink.choice st n=Some i -> StqFastTypeQOrigin.kind st i=6 ->
 wait (fst (s (S j))) n=true.
Proof.
 intros L N I st R U C K. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (WbRobCapture.outcome _ _ _ _ _ _ L (WbRobEdge.physical _ N)) as X.
 unfold wait,WbRobEdge.replaced in *. rewrite X. fold st. rewrite R,U.
 exact (proj1 (StqFastTypeQWait.allocated d st n i H N I C K)).
Qed.
Lemma step start env s j n :
 DutTrace.legal start env s (S j) -> (n<128)%nat ->
 let st:=fst (s j) in
 flag st PhysicalGuard.running=true -> WbRobEdge.replaced st n=false ->
 wait st n=true -> wait (fst (s (S j))) n=false ->
 branch st n=true \/ memory st n=true.
Proof.
 intros L N st R U C K. destruct (branch st n) eqn:B;[auto|].
 destruct (memory st n) eqn:M;[auto|]. exfalso.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (WbRobCapture.outcome _ _ _ _ _ _ L (WbRobEdge.physical _ N)) as X.
 unfold wait,WbRobEdge.replaced in *. rewrite X in K. fold st in K. rewrite R,U in K.
 rewrite (NpcNextCarry.carry d st H n N C (quiet d st n H N M B)) in K. discriminate.
Qed.
Lemma drop (s:nat->IFF) a j n : (a<=j)%nat -> wait (fst (s a)) n=true -> wait (fst (s j)) n=false ->
 exists k,(a<=k<j)%nat /\ wait (fst (s k)) n=true /\ wait (fst (s (S k))) n=false.
Proof.
 induction j as [|j IH];intros A B C;[replace a with O in B by lia;congruence|].
 destruct (Nat.eq_dec a (S j)) as [->|X];[congruence|].
 destruct (wait (fst (s j)) n) eqn:T.
 - exists j;split;[lia|auto].
 - destruct (IH ltac:(lia) B eq_refl) as [k [K Z0]]. exists k. split;[lia|exact Z0].
Qed.
Theorem event start env s j i h a :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 (h<=i)%nat -> CsrIrq.taken (fst (s j))=false -> Npc.ty (fst (s j)) h=6 ->
 let n:=RobPhysical.index (fst (s j)) h in
 RobHistory.continuous env s a j n -> WbRobEdge.replaced (fst (s a)) n=true ->
 exists k,(a<k<j)%nat /\ wait (fst (s k)) n=true /\ wait (fst (s (S k))) n=false /\
 (branch (fst (s k)) n=true \/ memory (fst (s k)) n=true).
Proof.
 intros L E D T K n C F. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as [I [_ [_ Z0]]].
 destruct (Z0 h D) as [N [Y Z1]]. fold n in N,Y,Z1.
 destruct (StqFastTypeQOrigin.history _ _ _ _ _ _ P N C F) as [b [A [V [_ M]]]].
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (J:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 rewrite (SqNextReplay.history _ _ _ _ _ _ P B J) in M. cbn [fst] in M.
 rewrite (proj1 (SqNextFields.fields d _ H h _ _ B J Y)) in K.
 pose proof (eq_trans (eq_sym M) K) as U.
 destruct C as [G [R Q]].
 assert (R0:forall t,(a<=t<j)%nat -> flag (fst (s t)) PhysicalGuard.running=true).
 { intros t V0. exact (WbRobCommit.running _ _ _ _ (WbRobRetained.prefix _ _ _ _ t P ltac:(lia)) (proj1 (R t V0))). }
 pose proof (started _ _ _ a n b (WbRobRetained.prefix _ _ _ _ (S a) P ltac:(lia)) N (proj1 A) (R0 a ltac:(lia)) F V U) as X.
 assert (D0:wait (fst (s j)) n=false) by (unfold wait;rewrite (Z1 T);reflexivity).
 destruct (drop s (S a) j n ltac:(exact G) X D0) as [k [B0 [X0 Y0]]].
 exists k. split;[lia|]. split;[exact X0|]. split;[exact Y0|].
 exact (step _ _ _ k n (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia)) N (R0 k ltac:(lia)) (Q k B0) X0 Y0).
Qed.
End StqFastTypeQFall.
