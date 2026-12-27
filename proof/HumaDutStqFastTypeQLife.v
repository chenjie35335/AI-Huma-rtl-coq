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
From Huma Require Import HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQAddress HumaDutStqFastTypeQLink
 HumaDutStqFastTypeNormal HumaDutStqFastTypeAmoLife HumaDutStqFastTypeAmoPermit HumaDutLdEnable
 HumaDutSqNextEntries HumaDutSqNextFields HumaDutStqFastTypeQEdge HumaDutStqFastTypeStore.
Module StqFastTypeQLife.
(* Same-cycle physical allocation at the actual dispatch which populated
   the ROB row. There is no store-queue lifetime or non-reuse premise. *)
Theorem dispatch start env s j i a :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 fst (SqNextReplay.selected s j i)=6 ->
 let n:=RobPhysical.index (fst (s j)) i in
 RobHistory.continuous env s a j n -> WbRobEdge.replaced (fst (s a)) n=true ->
 SqNextControl.fresh (fst (s a)) (StqTrace.qid (fst (s j)) i)=true.
Proof.
 intros L E K n C F.
 destruct (RobPhysical.event _ _ _ _ _ L E) as [I [_ [_ P]]].
 destruct (P i ltac:(lia)) as [N [W _]]. fold n in N,W.
 destruct (StqFastTypeQOrigin.history _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) N C F) as [b [B [_ [X Y]]]].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 assert (M:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (J:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 rewrite (StqFastTypeQOrigin.row _ _ I),W.
 change (RobPhysical.entry (fst (s j)) n) with (SqNextEntries.entry (fst (s j)) (n mod 8) (n/8)).
 rewrite (SqNextFields.read d _ H _ _ 20 (SqNextEntries.start (n mod 8) (n/8)+27) 6 M J eq_refl).
 unfold StqFastTypeQEdge.stored in X. rewrite X.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(pose proof (proj1 C);lia))) as [e G].
 exact (StqFastTypeQAddress.simultaneous _ _ G b B (eq_trans (eq_sym Y) K)).
Qed.
Theorem local_lifetime start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 ~RobHistory.expanded env s j (RobPhysical.index (fst (s j)) i) ->
 fst (SqNextReplay.selected s j i)=6 -> StqFastTypeAmoLife.lifetime env s j i.
Proof.
 intros L E R K. destruct (RobHistory.event _ _ _ _ _ L E i (Nat.le_refl _)) as [[a [C [F _]]]|D];[|contradiction].
 exists a. split;[exact C|]. exists a. split;[pose proof (proj1 C);lia|].
 exact (dispatch _ _ _ _ _ _ L E K C F).
Qed.
Theorem lifetime start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> fst (SqNextReplay.selected s j i)=6 ->
 StqFastTypeAmoLife.lifetime env s j i.
Proof.
 intros L E R K. exact (local_lifetime _ _ _ _ _ L E (RobHistory.valid_redirect _ _ _ _ R) K).
Qed.
Theorem stores start env s j i x :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> fst (SqNextReplay.selected s j i)=6 ->
 StqProtocol.stores (LoadHistory.key x)=true -> SqNextPermit.owned s j i ->
 StqFastTypeAmoPermit.linked env s j (StqTrace.qid (fst (s j)) i) x -> SqNextPermit.contract s j i.
Proof.
 intros L E R K S0 W B. exact (StqFastTypeAmoLife.stores _ _ _ _ _ x (DutEdge.previous _ _ _ _ L)
 (proj1 (RobPhysical.event _ _ _ _ _ L E)) S0 W (lifetime _ _ _ _ _ L E R K) B).
Qed.
Theorem ordinary start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> LdEnable.trap (fst (s j))=false ->
 let x:=MatchReplay.dispatched s j i in
 StqProtocol.stores (LoadHistory.key x)=true -> SqNextPermit.owned s j i ->
 StqFastTypeAmoPermit.linked env s j (StqTrace.qid (fst (s j)) i) x -> SqNextPermit.contract s j i.
Proof.
 intros L E R T x S0 W B. pose proof (proj1 (RobPhysical.event _ _ _ _ _ L E)) as I.
 exact (stores _ _ _ _ _ x L E R (proj1 (StqFastTypeNormal.ordinary _ _ _ _ _ L I E T R) S0) S0 W B).
Qed.
End StqFastTypeQLife.
