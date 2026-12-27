From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutCapture HumaDutExLoadBits HumaDutMatchDecodeBus.

From Huma Require Import HumaDutWbRobRetained.
Import WbRobRetained.

From Huma Require Import HumaDutPipelineFillView.
Import PipelineFillView.

Import ArbBus ExLoadBits.
From Huma Require Import HumaDutPipelineFillMshr.
Import PipelineFillMshr.
From Huma Require Import HumaDutPipelineFillBits.
Import PipelineFillBits.
From Huma Require Import HumaDutPipelineFillAccept.
Import PipelineFillAccept.
From Huma Require Import HumaDutPipelineFillControl.
Import PipelineFillControl.
From Huma Require Import HumaDutPipelineFillStep.
Import PipelineFillStep.
From Huma Require Import HumaDutPipelineFillQueue HumaDutPipelineFillSpan.
Import PipelineFillSpan.
Module PipelineFillRun.
Lemma powered init env s j:DutTrace.legal init env s (S j) ->
 flag (fst(s(S j))) 185496=true -> MatchDecodeBus.powered (env j)=true.
Proof.
 intros L X.
 destruct (MatchDecodeBus.powered (env j)) eqn:Y;[reflexivity|].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (route _ _ H) as [P _]. rewrite P in X. apply orb_true_iff in X as [X|X].
 - apply (proj1 (proj1 (transition _ _ _ _ L))) in X as [R _]. rewrite Y in R. discriminate R.
 - destruct (acquired _ _ H X) as [i [I A]].
   destruct (selected _ _ H _ I A) as (_&Z0&_).
   destruct design as (_&_&_&_&_&_&_&_&_&_&_&T&_&_&F).
   destruct gates as (_&_&_&S0&_).
   destruct (DutEdge.at_edge _ _ _ _ L) as [e [B U]].
   pose proof (Capture.capture _ _ _ B U _ _ _ F) as E.
   change (word (fst(s(S j))) (id table)=word (fst(s j)) (id validff)) in E.
   destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [g [G R]].
   rewrite (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ G R T ltac:(lia) (evaluate _ _ _ G S0)),Y in E.
   unfold marked,test in Z0. rewrite E,Z.bits_0 in Z0. discriminate Z0.
Qed.
Theorem continuous init env s j k:DutTrace.legal init env s j ->
 (forall t,(k<=t<=j)%nat -> held (fst(s t))) ->
 forall t,(k<t<=j)%nat ->
 word (fst(s t)) 185709=word (fst(s k)) 185709 /\ stalled_at (fst(s t)).
Proof.
 intros L H. apply (PipelineFillSpan.continuous _ _ _ _ _ L). split;[exact H|].
 intros t T. exact (powered _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia)) (proj1 (H (S t) ltac:(lia)))).
Qed.
Corollary seven init env s k:DutTrace.legal init env s (k+6)%nat ->
 (forall t,(k<=t<=k+6)%nat -> held (fst(s t))) ->
 forall n,(1<=n<=6)%nat -> word (fst(s(k+n)%nat)) 185709=word (fst(s k)) 185709 /\ stalled_at (fst(s(k+n)%nat)).
Proof. intros L R n I. exact (continuous _ _ _ _ _ L R (k+n)%nat ltac:(lia)). Qed.
Theorem unblocked init env s j:DutTrace.legal init env s (S j) ->
 held (fst(s j)) -> PipelineFillQueue.response (fst(s(S j)))=true ->
 ~held (fst(s(S j))).
Proof.
 intros L A R B. exact (proj2 (release _ _ _ _ L (powered _ _ _ _ L (proj1 B)) A R) B).
Qed.
End PipelineFillRun.
