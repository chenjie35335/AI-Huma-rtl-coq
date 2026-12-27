From Coq Require Import ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaDutTrace HumaDutFrame HumaDutStore HumaDutBus HumaDutLoadCore
 HumaDutSlots HumaDutPriority HumaDutEdge HumaDutCsrIrq HumaDutLdEnable HumaDutFrontRetired
 HumaDutFrontTranslation HumaDutCsrPathExact HumaDutStqFastTypeQNoA HumaDutPipelineControl
 HumaDutPipelineBranch HumaDutPipelineJump HumaDutPipelineLink HumaDutMatchReplay HumaDutLoadHistory
 HumaDutNpcDeepRob HumaDutNpcDeepRecord HumaDutNpcDeepDecision HumaDutNpcDeepRelay HumaDutNpcDeepRaw
 HumaDutNpcDeepJalRecOperands HumaDutNpcDeepQueue HumaDutMatchRobPath HumaDutPclenSharedNext
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutRobDoneProgress HumaDutSeqCompare HumaDutNpcDeepLdIssue HumaDutNpcDeepLdFinish HumaDutNpcDeepLdDefer
 HumaDutChecker HumaDutCsrEvent HumaDutStqWrite HumaDutGuard HumaDutNpcDeepVector.
From coqutil.Z Require Import BitOps.
Import Frame Bus LoadLogic.
Local Open Scope Z_scope.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaNativeSweep HumaDutDecl.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
From Huma Require Import HumaDutOrdinaryEntry HumaDutIrqExact.
From Huma Require Import HumaDutNpcDeepLdIntact HumaDutNpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLdIqLifetime HumaDutNpcDeepLdIqGuard HumaDutNpcDeepLdIqCard HumaDutNpcDeepLdIqPicker HumaDutStqFastTypeQPlain HumaDutWbRobRetained HumaDutPipelineAge HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqRelease HumaDutPipelinePending HumaDutPipelineJoint HumaDutNpcDeepLdIqReturn HumaDutNpcDeepLdIqFree HumaDutNpcDeepLdIqFit.
From Huma Require Import HumaDutPipelineLinkReturn.
Module PipelineFlow.
Definition inputs (s:nat->IFF) j i x :=
 let st:=fst(s(S j)) in
 forall k l, NpcDeepRecord.source s j (fst(s j)) i (S k) l ->
 flag (fst(s k)) (RobExecute.issued l)=true ->
 RobIssueData.source (fst(s k)) l=RobProgress.address (fst(s j)) (Z.of_nat i) ->
 let a:=NpcDeepRelay.x (fst(s k)) l in let b:=NpcDeepRelay.y (fst(s k)) l in
 (x mod 128=99 -> NpcDeepDecision.test (LoadHistory.funct3 x) a b=
   NpcDeepDecision.test (LoadHistory.funct3 x) (SeqCompare.a st) (SeqCompare.b st)) /\
 (x mod 128=103 -> a=SeqCompare.a st).
Definition current (s:nat->IFF) j :=
 forall t,(0<t<j)%nat -> forall n u, NpcDeepLdIqRelease.overlap s t n u ->
   PipelineAge.valid s t n u.
Lemma isolated init env s j :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 current s j -> NpcDeepLdIqUnique.isolated s j.
Proof.
 intros L N A. apply (NpcDeepLdIqActiveAge.reduce _ _ _ _ L N), NpcDeepLdIqRelease.reduce.
 apply (NpcDeepLdIqRelease.long _ _ _ _ L). intros t T n u O.
 exact (PipelineAge.long init env s t n u (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))
   (proj1 (proj2 O)) (A _ T _ _ O)).
Qed.
Lemma joint init env s j :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 PipelineJoint.local s j -> NpcDeepLdIqUnique.isolated s j.
Proof.
 intros L N A. apply (NpcDeepLdIqActiveAge.reduce _ _ _ _ L N), NpcDeepLdIqRelease.reduce.
 exact (proj2 (NpcDeepLdIqReturn.maintained _ _ _ _ L N (PipelineJoint.sufficient _ _ _ _ L N A))).
Qed.
Theorem automatic init env s j :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 NpcDeepLdDefer.local s j.
Proof.
 intros D Q. apply (NpcDeepLdArrival.reduce _ _ _ _ D), (NpcDeepLdIntact.reduce _ _ _ _ D),
   (NpcDeepLdIqUnique.reduce _ _ _ _ D), (NpcDeepLdIqLifetime.reduce _ _ _ _ D),
   (NpcDeepLdIqGuard.reduce _ _ _ _ D), (NpcDeepLdIqCard.reduce _ _ _ _ D),
   (NpcDeepLdIqFit.reduce _ _ _ _ D), (NpcDeepLdIqFree.reduce _ _ _ _ D),
   (NpcDeepLdIqPicker.reduce _ _ _ _ D), (joint _ _ _ _ D Q).
 exact (proj1 (PipelinePending.combined _ _ _ _ D Q)).
Qed.
Definition route (env:nat->State) (s:nat->IFF) j i :=
 let old:=fst(s j) in let st:=fst(s(S j)) in let x:=MatchReplay.dispatched s j i in
 StqFastTypeQNoA.rv32im s j /\ OrdinaryEntry.clear old st /\
 PipelineBranch.supported x /\ (x mod 128<>111 -> inputs s j i x).
Definition report env s j i :=
 route env s j i /\
 FrontTranslation.memory env s j /\ CsrPathExact.required env s j i.
Section Control.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env (S j)).
Let x:=MatchReplay.dispatched s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Lemma entry : OrdinaryEntry.clear old st ->
 LdEnable.trap old=false /\ CsrIrq.arbitration old st.
Proof.
 intros C. destruct (OrdinaryEntry.quiet _ _ _ _ L E (proj1 C) (proj1 (proj2 C))) as [T _].
 split;[exact T|]. split.
 - exact (proj2 (IrqExact.presence_iff _ _ _ _ i L E) (proj1 (proj2 C))).
 - intros _. apply orb_false_iff in T as [_ V]. fold old in V.
   unfold flag. rewrite V,(proj2 (proj2 C)). reflexivity.
Qed.
Lemma control : route env s j i -> PipelineControl.route env s j i.
Proof.
 intros (N&C0&[K V]&P). destruct (entry C0) as [T A]. pose proof (proj1 C0) as F.
 pose proof (DutEdge.previous _ _ _ _ L) as D.
 refine (conj N (conj T (conj A (conj F (conj _ (conj K _)))))).
 - pose proof (StqFastTypeQNoA.plain _ _ _ _ D N) as Q.
   left;right;left. apply (NpcDeepLdIssue.reduce _ _ _ _ D Q).
   exact (NpcDeepLdFinish.reduce _ _ _ _ D Q
      (NpcDeepLdDefer.reduce _ _ _ _ D (automatic _ _ _ _ D Q))).
 - intro J. split;[exact V|]. intros k l B G Z.
   destruct (P J k l B G Z) as [R I0].
   destruct (PipelineBranch.classify _ _ _ _ L E N T K) as [Ty C].
   destruct (NpcDeepRob.decoded _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E C)
    as (_&Y&_&_&_&U).
   unfold NpcDeepJalRecOperands.route. cbv zeta.
   fold i in Ty. rewrite <- Y,Ty.
   unfold NpcDeepQueue.decoded in U. rewrite <- (MatchRobPath.exact_word _ _ _ _ i D) in U.
   fold x in K,J,R,I0,U |- *. destruct K as [H|[H|H]];[|rewrite H;exact (I0 H)|contradiction].
   assert (B0:StqWrite.cut (NpcDeepRob.packet s j i) 97 3=LoadHistory.funct3 x) by exact (U H).
   rewrite H. split;[rewrite B0;exact (R H)|].
   intro. pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ D N)) as Active.
   destruct (FrontTranslation.known _ _ _ _ L (FrontRetired.initialized _ _ _ _ i D Active)) as [p W].
   unfold PclenSharedNext.fallback. fold i in W. rewrite W. exact I.
Qed.
Theorem next : route env s j i -> PhysicalEvent.passes st 24.
Proof. intro R. exact (PipelineControl.next _ _ _ _ L E (control R)). Qed.
Lemma link : route env s j i ->
 PipelineControl.link env s j i.
Proof.
 intros R H. left. destruct R as (N&C0&[K V]&_). destruct (entry C0) as [T A].
 assert (J:PipelineJump.legal x).
 { fold x in H,K,V. destruct K as [Y|[Y|Y]];[contradiction| |now left].
   right. split;[exact Y|]. apply (proj2 V). rewrite Y. reflexivity. }
 refine (PipelineLink.result _ _ _ _ L E N T J _).
 intro Z. exact (PipelineLinkReturn.producer _ _ _ _ L E N T A J Z).
Qed.
Theorem priority n : route env s j i -> (17<=n<=24 \/ 62<=n<=70)%nat ->
 PhysicalEvent.passes st n.
Proof.
 intros R B. refine (PipelineControl.main _ _ _ _ L E (control R) n B _).
 intro U. exact (link R).
Qed.
Theorem checker : report env s j i -> PhysicalChecker.checked st.
Proof.
 intros (R&X&C). exact (PipelineControl.checker _ _ _ _ L E (control R) (link R) X C).
Qed.
Theorem jal : StqFastTypeQNoA.rv32im s j -> OrdinaryEntry.clear old st ->
 x mod 128=111 -> route env s j i.
Proof.
 intros N C J. refine (conj N (conj C (conj _ (fun B=>False_rect _ (B J))))).
 split;[right;right;exact J|]. fold x. rewrite J. split;discriminate.
Qed.
Theorem jal_priority : StqFastTypeQNoA.rv32im s j -> OrdinaryEntry.clear old st ->
 x mod 128=111 -> forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof. intros N C J n. exact (priority n (jal N C J)). Qed.
End Control.
End PipelineFlow.
