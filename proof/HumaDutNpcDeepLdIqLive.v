From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutCsrIrq HumaDutReadRoute.
From Huma Require Import HumaDutNpcDeepLdIqReady HumaDutReclaim.
From Huma Require Import HumaDutNpcDeepLdIqStay HumaDutNpcDeepLdIqPop HumaDutNpcDeepLdIqGrant
 HumaDutNpcDeepLdIqCurrent.
Import Bus LoadLogic ReadZero NpcDeepLdIqReady NpcDeepLdIqStay.

From Huma Require Import HumaDutRobDoneGrant HumaDutCsrIrq HumaDutReadRoute.
Module NpcDeepLdIqLive.
Import NpcDeepLdIqGrant.
Lemma unblocked d st l : observed d st -> (l<4)%nat -> flag st (id (NpcDeepLdIqPop.key l))=true ->
 flag st 32689=true.
Proof.
 intros H L0 G.
 destruct (cert l L0) as (O & P & R & V & A & I & B & _).
 set (p:=lane l) in *.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ R (tap_bit _ _ H _ _ _ (width_of _ _ _ O)) (tap_bit _ _ H _ _ _ P)) as Y.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ A Y (tap_bit _ _ H _ _ _ V)) as D.
 destruct (good_tap d st H 1 _ ltac:(lia) I) as [L E].
 destruct (bool1 _ L) as [v Q]. rewrite Q in E.
 assert (B0:PhysicalGuard.read d st (id (b p))
   (flag st (id (nz p)) && flag st 32689 && flag st (id (avail p)) && v)).
 { apply (compute _ _ H _ _ _ _ _ _ B). unfold ev,la,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in E. rewrite E. unfold op,node. cbn [evalExpr]. unfold PhysicalGuard.read in D. rewrite D. cbn [ReadZero.id].
   destruct (flag st (id (nz p)) && flag st 32689 && flag st (id (avail p))),v;reflexivity. }
 change (flag st (id (b p))=true) in G.
 rewrite (ReadRoute.bit_value _ _ _ _ B0),!andb_true_iff in G. tauto.
Qed.
Lemma ordinary d st l : observed d st -> (l<4)%nat -> flag st (id (NpcDeepLdIqPop.key l))=true ->
 flag st 89879=false /\ flag st 236994=false.
Proof.
 intros H L0 X. pose proof (unblocked _ _ _ H L0 X) as E.
 pose proof (CsrIrq.lor _ _ H 94051 288 73 89879 236994 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto))) as T.
 pose proof (RobGrant.logical_not _ _ H 32689 295 78 94051 _ ltac:(vm_compute;reflexivity) T) as U.
 rewrite (ReadRoute.bit_value _ _ _ _ U),negb_true_iff,orb_false_iff in E.
 exact E.
Qed.

Lemma some_lane st i:pop st i=true ->
 (forall d,observed d st -> exists l,(l<4)%nat /\ Z.testbit (NpcDeepLdIqPop.term st l) (Z.of_nat i)=true).
Proof.
 intros T d H. unfold pop in T. rewrite (NpcDeepLdIqPop.path _ _ H),!Z.lor_spec,!orb_true_iff in T.
 destruct T as [[[A|A]|A]|A];[exists 3%nat|exists 2%nat|exists 1%nat|exists 0%nat];split;auto;lia.
Qed.
Lemma popped d st i: observed d st -> (i<64)%nat -> pop st i=true ->
 live st i=true /\ flag st 89879=false /\ flag st 236994=false.
Proof.
 intros H I T. destruct (some_lane _ _ T _ H) as (l&L0&Z0).
 unfold NpcDeepLdIqPop.term in Z0. rewrite Z.land_spec,andb_true_iff in Z0. destruct Z0 as [X Y].
 split.
 - apply (NpcDeepLdIqCurrent.current _ _ l i H L0 I).
   rewrite <-Reclaim.extract in X by lia. exact (proj1 (Z.eqb_eq _ _) X).
 - apply (ordinary d st l H L0). destruct (flag _ _) eqn:K;[reflexivity|]. rewrite Z.bits_0 in Y. discriminate.
Qed.
End NpcDeepLdIqLive.
