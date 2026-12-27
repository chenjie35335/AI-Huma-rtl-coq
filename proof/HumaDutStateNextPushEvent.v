From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
From Huma Require Import HumaDutResetEval HumaDutResetRows HumaDutInitialBoot HumaDutEdge HumaDutExDivTrace HumaDutLoadCore.
From Huma Require Import HumaDutStateNextSeedRows HumaDutStateNextArray HumaDutStateNextWindow
 HumaDutStateNextDepth HumaDutStateNextReuse HumaDutResetPropagate HumaDutPack
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutEdgeRetire.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutStateNextSeed.
From Huma Require Import HumaDutStateNextPool HumaDutSelect HumaDutStqWrite.
From Huma Require Import HumaDutExLoadAgCheck HumaDutStq.
From Huma Require Import HumaDutStateNextPush HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPushGate HumaDutStateNextPriority HumaDutStateNextCondition
 HumaDutStateNextStep LatestVisibleWrite HumaDutStateNextPoolHistory.
From Huma Require Import HumaDutStateNextPushEnable HumaDutRobDoneBase HumaDutRobDoneTally
 HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutStateNextPushIndex.
From Huma Require Import HumaDutReadZero HumaDutStateNextMap HumaDutDest.
From Huma Require Import HumaDutStateNextPushTree HumaDutStateNextPushEnable.
From Huma Require Import HumaDutStateNextPushSelect HumaDutStateNextMerge HumaDutWbBase.
From Huma Require Import HumaDutStateNextPushPayload HumaDutStateNextPushSpan HumaDutStateNextPushRank
 HumaDutStateNextPoolStep.
Module StateNextPushEvent.
Import Frame NativeStore Bus LoadLogic StateNextPush StateNextPushIndex StateNextPushRank
 StateNextPool StateNextPushGate StateNextPushPayload StateNextStep.
Definition action st i a v :=
 (i<8)%nat /\ frees st i=true /\ position st i=a /\ released st i=v.
Lemma singleton st i h a v w:0<=a<128 -> action st i a v -> action st h a w -> i=h /\ v=w.
Proof.
 intros A [I [P [X T]]] [J [Q [Y U]]].
 pose proof (StateNextPushSpan.unique _ _ _ _ A I J P Q X Y) as E. subst h. now split;[|congruence].
Qed.
Lemma route d st a i: observed d st -> 0<=a<128 -> (i<8)%nat ->
 (pulse st a i=true <-> frees st i=true /\ position st i=a).
Proof.
 intros H A I. unfold pulse,frees. rewrite andb_true_iff,Z.eqb_eq,(StateNextPushSpan.pointer _ _ _ H I). reflexivity.
Qed.
Lemma selected d st a i:observed d st -> 0<=a<128 ->
 (winner st a=Some i <-> (i<8)%nat /\ frees st i=true /\ position st i=a).
Proof.
 intros H A. unfold winner. split.
 - intro W. apply find_some in W as [Y X]. assert (I:(i<8)%nat) by (cbn [newest In] in Y;intuition lia).
   exact (conj I (proj1 (route _ _ _ _ H A I) X)).
 - intros [I [X Y]]. destruct (find _ _) as [h|] eqn:E.
   + apply find_some in E as [B Z]. assert (J:(h<8)%nat) by (cbn [newest In] in B;intuition lia).
     destruct (proj1 (route _ _ _ _ H A J) Z) as [V W].
     now rewrite (StateNextPushSpan.unique _ _ _ _ A J I V X W Y).
   + pose proof (find_none _ _ E i ltac:(cbn [newest In];intuition lia)) as Z.
     rewrite (proj2 (route _ _ _ _ H A I) (conj X Y)) in Z. discriminate.
Qed.
Lemma enable_iff d st a v:observed d st -> 0<=a<128 ->
 (flag st (enable a)=true /\ word st (update a)=v <-> exists i,action st i a v).
Proof.
 intros H A. rewrite (StateNextPushEnable.selected _ _ _ H A).
 fold (winner st a). split.
 - intros [R E]. destruct (winner st a) as [i|] eqn:W;[|discriminate].
   destruct (proj1 (selected _ _ _ _ H A) W) as [I [X Y]].
   rewrite (StateNextPushPayload.selected _ _ a H A _ W) in E.
   exists i. exact (conj I (conj X (conj Y E))).
 - intros (i & I & X & Y & V). pose proof (proj2 (selected _ _ _ _ H A) (conj I (conj X Y))) as W.
   rewrite W. split;[reflexivity|]. now rewrite (StateNextPushPayload.selected _ _ a H A _ W).
Qed.
Theorem write_iff start env s k a v : DutTrace.legal start env s k -> 0<=a<128 ->
 (StateNextPoolHistory.write_back env s a v k <->
  ExDivTrace.rst env k=true /\ exists i, action (fst (s k)) i a v).
Proof.
 intros L A. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold StateNextPoolHistory.write_back. now rewrite (enable_iff _ _ _ _ H A).
Qed.
Theorem on_trace start env s j i : DutTrace.legal start env s (S j) ->
 ExDivTrace.rst env j=true -> (i<8)%nat -> frees (fst (s j)) i=true ->
 StateNextArray.data (fst (s (S j))) (position (fst (s j)) i)=released (fst (s j)) i.
Proof.
 intros L R I X. pose (st:=fst (s j)). pose (a:=position st i).
 assert (A:0<=a<128) by (apply Z.mod_pos_bound;lia).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (proj2 (enable_iff _ _ _ (released st i) H A) (ex_intro _ i (conj I (conj X (conj eq_refl eq_refl))))) as [B C].
 fold st a. rewrite (StateNextPoolStep.on_trace _ _ _ _ _ L A),R. unfold StateNextPoolStep.slot_value.
 rewrite B. exact C.
Qed.
End StateNextPushEvent.
