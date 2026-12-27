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
From Huma Require Import HumaDutStqFastTypeQEdge HumaDutStqFastTypeQLink HumaDutStqFastTypeLink
 HumaDutWbRobIngress HumaDutWbRobCommit HumaDutStqRead HumaDutSqNextFields HumaDutSqNextEntries
 HumaDutStqFastTypeAmoLife HumaDutRobDoneBank.
Module StqFastTypeQOrigin.
Import StqFastTypeQLink.
Definition kind st i := pick st 5 (MatchDispatch.f21 (WbRobIngress.lane i)).
Lemma history start env s j n a :
 DutTrace.legal start env s j -> (n<128)%nat -> RobHistory.continuous env s a j n ->
 WbRobEdge.replaced (fst (s a)) n=true ->
 let st:=fst (s a) in
 exists b, RobEnqueue.active st b /\ choice st n=Some b /\
 StqFastTypeQEdge.stored (fst (s j)) n = lane st b /\
 fst (SqNextReplay.replay s j (n mod 8) (n/8)) = kind st b.
Proof.
 intros L N [A [C U]] R st.
 assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (I:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 induction j as [|j IH];[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (WbRobCommit.running _ _ _ _ P (proj1 (C j ltac:(lia)))) as G.
 rewrite (StqFastTypeQEdge.capture _ _ _ _ _ L N),G.
 cbn [SqNextReplay.replay]. unfold SqNextUpdate.running. rewrite G, (StqFastTypeLink.allocation _ _ N).
 destruct (Nat.eq_dec a j) as [->|D].
 - rewrite R. destruct (Frame.at_edge _ _ _ _ P) as [d H].
   destruct (fresh_id d _ n H N R) as [b [V [F W]]].
   exists b. split;[exact F|]. split;[exact V|]. split;[exact W|].
   change (SqNextReplay.imported s j (n mod 8) = kind st b).
   assert (Y:SqNextReplay.imported s j (n mod 8) = SqNextDispatch.packet_kind (fst (s j)) (n mod 8)).
   { destruct j;[reflexivity|]. symmetry. exact (SqNextDispatch.earlier _ _ _ _ _ P B). }
   rewrite Y. unfold SqNextDispatch.packet_kind.
   change (SqNextDispatch.bank (n mod 8)) with (MatchPath.route n).
   unfold choice in V. rewrite (WbRobIngress.chosen _ _ n H),V. reflexivity.
 - rewrite (U j ltac:(lia)).
   destruct (IH P ltac:(lia) (fun k K=>C k ltac:(lia)) (fun k K=>U k ltac:(lia))) as [b [F [V [W K]]]].
   exists b. split;[exact F|]. split;[exact V|]. split;[exact W|].
   cbn [fst]. rewrite K. destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ a P ltac:(lia))) as [d H].
   apply Z.mod_small. enough (T:proper 5 (MatchDispatch.f21 (WbRobIngress.lane b))) by exact (proj1 (good_tap d st H 5 _ ltac:(lia) T)).
   destruct F as [J _]. do 8 (destruct b;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.
Lemma row st i : (i<8)%nat -> StqTrace.qid st i = StqWrite.cut (word st (Dest.row i)) 20 6.
Proof. intro I. do 8 (destruct i;[reflexivity|]);lia. Qed.
Definition requirement st := forall b, RobEnqueue.active st b -> kind st b = 6 ->
 SqNextControl.fresh st (lane st b)=true.
Theorem lifetime start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> fst (SqNextReplay.selected s j i)=6 ->
 (forall a, (a<j)%nat -> requirement (fst (s a))) ->
 StqFastTypeAmoLife.lifetime env s j i.
Proof.
 intros L E R K T.
 destruct (RobPhysical.event _ _ _ _ _ L E) as [I [_ [_ P]]].
 destruct (P i ltac:(lia)) as [N [W _]].
 apply (StqFastTypeAmoLife.allocated _ _ _ _ _ L E R). intros a C [F _]. set (n:=RobPhysical.index (fst (s j)) i) in *.
 destruct (history _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) N C F) as [b [B [_ [X Y]]]].
 exists a. split;[pose proof (proj1 C);lia|].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 assert (M:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (J:(n/8<16)%nat) by (fold n in N;apply Nat.div_lt_upper_bound;lia).
 rewrite (row _ _ I),W.
 change (RobPhysical.entry (fst (s j)) n) with (SqNextEntries.entry (fst (s j)) (n mod 8) (n/8)).
 rewrite (SqNextFields.read d _ H _ _ 20 (SqNextEntries.start (n mod 8) (n/8)+27) 6 M J eq_refl).
 unfold StqFastTypeQEdge.stored in X. fold n in X. rewrite X.
 exact (T a (proj1 C) b B (eq_trans (eq_sym Y) K)).
Qed.
End StqFastTypeQOrigin.
