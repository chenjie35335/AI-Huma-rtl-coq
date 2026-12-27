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
From Huma Require Import HumaDutStateNextPushRank HumaDutStateNextPoolStep HumaDutStateNextPushEnable.
Module StateNextPushSpan.
Import Frame NativeStore Bus LoadLogic StateNextPush StateNextPushIndex StateNextPushRank.
Definition distance st a:=(a-word st 256300) mod 128.
Lemma at_rank st a i:(i<8)%nat -> 0<=a<128 ->
 (position st i=a <-> distance st a=rank st i).
Proof.
 intros I A. unfold position,distance.
 pose proof (RobTally.range (frees st) i) as X. fold (rank st i) in X.
 pose proof (Z.div_mod (word st 256300+rank st i) 128 ltac:(lia)).
 pose proof (Z.div_mod (a-word st 256300) 128 ltac:(lia)).
 pose proof (Z.mod_pos_bound (word st 256300+rank st i) 128 ltac:(lia)).
 pose proof (Z.mod_pos_bound (a-word st 256300) 128 ltac:(lia)). lia.
Qed.
Lemma unique st a i h:0<=a<128 -> (i<8)%nat -> (h<8)%nat ->
 frees st i=true -> frees st h=true -> position st i=a -> position st h=a -> i=h.
Proof.
 intros A I J X Y W V. apply (proj1 (at_rank _ _ _ I A)) in W. apply (proj1 (at_rank _ _ _ J A)) in V.
 unfold rank in *. destruct (Nat.lt_trichotomy i h) as [B|[B|B]].
 - pose proof (RobEnqueue.ordered _ _ _ B X);lia.
 - exact B.
 - pose proof (RobEnqueue.ordered _ _ _ B Y);lia.
Qed.
Lemma pointer d st i : observed d st -> (i<8)%nat -> word st (addr i)=position st i.
Proof.
 intros H I. pose proof (pointer_value _ _ H i ltac:(lia)) as V.
 unfold StateNextPushIndex.pointer in V. now rewrite (proj2 (Nat.eqb_neq i 8) ltac:(lia)) in V.
Qed.
Theorem enabled d st a : observed d st -> 0<=a<128 ->
 (flag st (StateNextPool.enable a)=true <-> distance st a<rank st 8).
Proof.
 intros H A. rewrite (StateNextPushEnable.enabled _ _ _ H A).
 split.
 - intros (i & I & X & P). rewrite (pointer _ _ _ H I) in P.
   rewrite (proj1 (at_rank _ _ _ I A) P). exact (RobEnqueue.ordered (frees st) i 8 I X).
 - intro D. destruct (RobEnqueue.onto (frees st) 8 (distance st a)
      (conj (proj1 (Z.mod_pos_bound _ 128 ltac:(lia))) D)) as (i & I & X & P).
   exists i. split;[exact I|]. split;[exact X|]. rewrite (pointer _ _ _ H I).
   exact (proj2 (at_rank _ _ _ I A) (eq_sym P)).
Qed.
Theorem tail start env s j : DutTrace.legal start env s (S j) ->
 word (fst (s (S j))) 256300=if ExDivTrace.rst env j then position (fst (s j)) 8 else 95.
Proof.
 intro L. destruct (ExDivTrace.timing _ _ _ _ L) as [d [H [U [_ R]]]].
 unfold ExDivTrace.st in *.
 assert (Row:row_at cells 384 1194=Some (assignment 278779 7
   (VExprCond (node 2) (node 218443) (RV.lit 7 95)))) by (vm_compute;reflexivity).
 assert (Loc:located 384 1194 278779 7) by (unfold located;rewrite Row;split;reflexivity).
 destruct (typed _ _ H 383 776 218443 7 ltac:(vm_compute;auto)) as [Y [v [V F]]].
 pose proof (RobHead.g _ _ H _ _ _ _ _ _ (ExDivTrace.rst env j) v Row ltac:(lia) R ltac:(lia) V (eq_trans Y F)) as W.
 rewrite (proj1 (typed _ _ H _ _ _ _ Loc)) in W.
 rewrite (RobCursor.capture d _ _ 256300 7 278779 863 218 _ _ H U ltac:(vm_compute;reflexivity) Loc ltac:(lia)).
 rewrite <-(pointer_value _ _ H 8 ltac:(lia)).
 change (word (fst (s j)) 278779=if ExDivTrace.rst env j then word (fst (s j)) 218443 else 95).
 unfold word. rewrite F,W. reflexivity.
Qed.
Theorem untouched start env s j a : DutTrace.legal start env s (S j) ->
 ExDivTrace.rst env j=true -> 0<=a<128 ->
 rank (fst (s j)) 8<=distance (fst (s j)) a ->
 StateNextArray.data (fst (s (S j))) a=StateNextArray.data (fst (s j)) a.
Proof.
 intros L R A D. rewrite (StateNextPoolStep.on_trace _ _ _ _ _ L A),R.
 unfold StateNextPoolStep.slot_value. destruct (flag _ _) eqn:E;[|reflexivity].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (proj1 (enabled _ _ _ H A) E). lia.
Qed.
End StateNextPushSpan.
