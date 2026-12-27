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
From Huma Require Import HumaDutStqFastTypeScFire HumaDutStqFastTypeScReg HumaDutStqStaFields HumaDutSqNextWb
 HumaDutStq HumaDutStqStaMux HumaDutStqStaHistory HumaDutStqStaWitness.
From Huma Require Import HumaDutStqFastTypeAmoHistory HumaDutStqFastTypeAmoCause HumaDutStqFastTypeStore.
Module StqFastTypeAmoPermit.
Import SqNextControl SqNextPermit MemReadyPermit.
Definition sources env (s:nat->IFF) j q :=
 forall k, (k<j)%nat ->
 (forall t, (k<=t<j)%nat -> SqNextWb.live (fst (s t)) q=true) ->
 forall p, StqStaReplay.winner env s k q=Some p -> StqFastTypeAmoHistory.ordinary env s k p.
Definition ordinary env s j q := StqFastTypeOpen.lifetime s j q /\ sources env s j q.
Definition cancelled st q := commit st q && Stq.flush st.
Lemma control start env s j q :
 DutTrace.legal start env s j -> 0<=q<64 -> ordinary env s j q ->
 sc (controls s j q)=false /\ passed (controls s j q)=false /\
 (suppressed (controls s j q)=true <-> fired cancelled s j q).
Proof.
 intros L Q. induction j as [|j IH];intros [[a [A [F U]]] S0];[lia|].
 cbn [controls]. unfold next.
 destruct (Nat.eq_dec a j) as [->|N].
 - rewrite F. split;[reflexivity|]. split;[reflexivity|]. split;[discriminate|].
   intros [t [T [_ K]]]. specialize (K j ltac:(lia)). unfold SqNextWb.live in K.
   rewrite F,andb_false_r in K. discriminate.
 - pose proof (U j ltac:(lia)) as W.
   pose proof (proj1 (negb_true_iff _) (proj2 (proj1 (andb_true_iff _ _) W))) as Z.
   pose proof (DutEdge.previous _ _ _ _ L) as P.
   assert (O:ordinary env s j q).
   { split.
     - exists a. split;[lia|]. split;[exact F|intros t T;apply U;lia].
     - intros k K V. apply S0;[lia|]. intros t T. destruct (Nat.eq_dec t j) as [->|D];[exact W|apply V;lia]. }
   destruct (IH P O) as [B [D G]].
   assert (R:resolve (fst (s j)) q=false).
   { destruct (resolve _ _) eqn:T;[|reflexivity]. pose proof (StqFastTypeScFire.selected _ _ _ _ _ P Q T). congruence. }
   assert (SC:sc (controls s (S j) q)=false).
   { destruct (StqStaReplay.winner env s j q) as [p|] eqn:V.
     - exact (StqFastTypeAmoHistory.plain _ _ _ _ _ _ L Q ltac:(lia) Z V
         (S0 j ltac:(lia) (fun t T=>U t ltac:(lia)) p V)).
     - cbn [controls]. unfold next. rewrite Z. cbn [step sc].
       destruct (Frame.at_edge _ _ _ _ P) as [d H].
       unfold station. rewrite (proj1 (StqStaMux.execute _ _ H _ Q)).
       unfold StqStaMux.active. rewrite (StqStaHistory.route _ _ _ _ q P),V. exact B. }
   split;[exact SC|]. rewrite Z. cbn [step passed suppressed]. rewrite R. split;[exact D|].
   unfold block_commit. rewrite B,andb_false_l,orb_false_r,orb_true_iff,G.
   fold (cancelled (fst (s j)) q).
   rewrite <- !seen_iff. cbn [seen]. rewrite W,andb_true_l,orb_comm,orb_true_iff. reflexivity.
Qed.
Definition contract env s j i :=
 let q:=StqTrace.qid (fst (s j)) i in
 owned s j i /\ ordinary env s j q /\ ~fired cancelled s j q.
Theorem reduction start env s j i :
 DutTrace.legal start env s j -> (i<8)%nat ->
 let q:=StqTrace.qid (fst (s j)) i in ordinary env s j q ->
 (SqNextPermit.contract s j i <-> owned s j i /\ ~fired cancelled s j q).
Proof.
 intros L I q O. destruct (control _ _ _ _ q L (proj1 (StqTrace.on_trace _ _ _ _ _ L I)) O) as [A [_ B]].
 split.
 - intros [W [Z _]]. split;[exact W|]. intro N. apply B in N. discriminate (eq_trans (eq_sym N) Z).
 - intros [W N]. split;[exact W|]. split;[|left;exact A].
   apply not_true_iff_false. exact (fun U=>N (proj1 B U)).
Qed.
Theorem permit start env s j i :
 DutTrace.legal start env s j -> (i<8)%nat ->
 contract env s j i -> SqNextPermit.contract s j i.
Proof.
 intros L I (W & O & N). exact (proj2 (reduction _ _ _ _ _ L I O) (conj W N)).
Qed.

Definition origin env (s:nat->IFF) j q t i :=
 exists k p, (k<j)%nat /\
  (forall r, (k<=r<j)%nat -> SqNextWb.live (fst (s r)) q=true) /\
  StqStaReplay.winner env s k q=Some p /\
  StqFastTypeAmoHistory.uses env s k p t i.
Definition linked env s j q x :=
 forall t i,(i<8)%nat -> origin env s j q t i ->
 StqFastTypeAmoCause.opcode s t i = x mod 128.
Theorem instructions env s j q x :
 StqProtocol.stores (LoadHistory.key x)=true -> linked env s j q x -> sources env s j q.
Proof.
 intros W B k K V p P t i I U. rewrite (B t i I), (StqFastTypeStore.store_opcode _ W);[discriminate|].
 exists k,p. exact (conj K (conj V (conj P U))).
Qed.
End StqFastTypeAmoPermit.
