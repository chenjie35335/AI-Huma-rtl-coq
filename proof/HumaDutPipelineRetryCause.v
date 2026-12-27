From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutPipelineWriteBits HumaDutPipelineWriteValid
 HumaDutPipelineWriteAgain.
Import PipelineWriteBits PipelineWriteValid.
From Huma Require Import HumaDutPipelineRetryPins.
From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryPins PipelineRetryEntry.
From Huma Require Import HumaDutPipelineWriteHistory HumaDutPipelineWriteCache HumaDutRobFlags.
Import PipelineWriteHistory.
Module PipelineRetryCause.
Definition selected_response st i:=flag st (id (PipelineWriteCache.hit i)).
Definition prefetch:=p 271515 874 263.
Definition collision i:=nth (i-14)%nat [p 184886 106 237;p 184952 106 238;p 185018 106 239;p 185086 106 240] (p 0 0 0).
Definition path i:=let r:=PipelineWriteAgain.wires i in
 id (blocked (lane i))=id (fst (PipelineWriteCache.pair i)) /\
 proper 1 (t (PipelineWriteCache.slot i) 32 31) /\
 drives (PipelineWriteAgain.inv r) 1 (VExprUniOp VUniNot (tap_expr 1 (t (PipelineWriteCache.slot i) 32 31))) /\
 drives (PipelineWriteAgain.free r) 1 (VExprUniOp VUniNot (tap_expr 1 (line7 oldV i))) /\
 drives (collision i) 1 (la (tap_expr 1 (line7 retryV i)) (op (PipelineWriteAgain.retry r))) /\
 drives (PipelineWriteAgain.last r) 1 (VExprUniOp VUniNot (op (collision i))) /\
 proper 1 (PipelineWriteCache.slice1 prefetch i) /\
 drives (PipelineWriteAgain.raw r) 1 (VExprUniOp VUniNot (tap_expr 1 (PipelineWriteCache.slice1 prefetch i))).
Lemma check i:(14<=i<18)%nat -> path i.
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 vm_compute;repeat constructor;discriminate.
Qed.
Section View.
Variables d st:State.
Hypothesis H:observed d st.
Lemma invert k e b: drives k 1 (VExprUniOp VUniNot e) -> ev d st e=value 1 (Z.b2z b) ->
 PhysicalGuard.read d st (id k) (negb b).
Proof.
 intros R G. apply (Frame.compute _ _ H _ _ _ _ _ _ R).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in G. rewrite G. destruct b;reflexivity.
Qed.
Lemma occupancy i q:(14<=i<18)%nat -> stored st i q -> pending st i=true.
Proof.
 intros I [[W _]|[R [B [P _]]]];unfold pending;[rewrite W;reflexivity|].
 destruct (check _ I) as (_&X&Y&Z0&_).
 destruct (PipelineWriteAgain.verify _ I) as (_&A&_&C&_&E&F&G&T&_).
 pose proof (logical _ _ H _ _ _ _ _ E (tap7 _ _ _ _ H I F) (tap7 _ _ _ _ H I G)) as L.
 pose proof (logical _ _ H _ _ _ _ _ C L (invert _ _ _ Y (RobFlags.bit_at _ _ H _ X))) as D.
 pose proof (logical _ _ H _ _ _ _ _ A D (invert _ _ _ Z0 (tap7 _ _ _ _ H I T))) as V.
 unfold issue. rewrite (ReadRoute.bit_value _ _ _ _ V).
 change (pick st 1 (t (PipelineWriteCache.slot i) 32 31)=0) in P.
 unfold rewind,busy in *. rewrite R,B,P. unfold waiting. destruct (nthBit st (id oldV) i);reflexivity.
Qed.
Lemma unblocked i:(14<=i<18)%nat -> word st (id PipelineWriteCache.held)=0 ->
 flag st (id (blocked (lane i)))=selected_response st i.
Proof.
 intros I U. destruct (PipelineWriteCache.check _ I) as (_&_&_&_&D&E&G&_).
 rewrite (proj1 (check i I)).
 pose proof (RobFlags.bit_at _ _ H _ G) as W.
 assert (J:pick st 1 (PipelineWriteCache.slice1 PipelineWriteCache.held i)=0).
 { change (bitSlice (word st (id PipelineWriteCache.held)) (Z.of_nat i-14) (Z.of_nat i-14+1)=0).
   rewrite U,bitSlice_alt by lia. unfold bitSlice'.
   rewrite Z.div_0_l,Z.mod_0_l by (apply Z.pow_nonzero;lia). reflexivity. }
 rewrite J in W.
 pose proof (tap_bit _ _ H _ _ _ E) as V.
 apply (ReadRoute.bit_value d st). apply (Frame.compute _ _ H _ _ _ _ _ _ D).
 unfold ev,RV.resize,RV.cast,op,node in *. cbn [evalExpr] in *. rewrite V,W.
 unfold selected_response. destruct (flag st (id (PipelineWriteCache.hit i)));reflexivity.
Qed.
Lemma response i:(14<=i<18)%nat -> selected_response st i=true ->
 busy st i=true /\ issue st i=false /\ (pick st 1 (PipelineWriteCache.slice1 prefetch i)=?1)=false.
Proof.
 intros I Y. destruct (check _ I) as (_&_&_&_&L&V&X&Z0).
 destruct (PipelineWriteAgain.verify _ I) as (_&A&_&_&_&_&F&G&_&K&M&N&_).
 pose proof (logical _ _ H _ _ _ _ _ L (tap7 _ _ _ _ H I G)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ A))) as R.
 pose proof (logical _ _ H _ _ _ _ _ N (tap7 _ _ _ _ H I F)
   (invert _ _ _ Z0 (RobFlags.bit_at _ _ H _ X))) as T.
 unfold selected_response in Y. rewrite (ReadRoute.bit_value _ _ _ _
   (logical _ _ H _ _ _ _ _ K T (ArbKill.invert _ _ H _ _ _ _ _ V R))) in Y.
 rewrite !andb_true_iff,!negb_true_iff in Y. destruct Y as [[B P] D].
 split;[exact B|]. split;[|exact P]. destruct (issue st i) eqn:U;[|reflexivity].
 destruct (PipelineWriteAgain.replay _ _ _ H I U) as [_ Q].
 unfold rewind in Q. unfold issue in U. rewrite Q,U in D. discriminate.
Qed.
End View.
End PipelineRetryCause.
