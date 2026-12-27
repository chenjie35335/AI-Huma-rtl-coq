From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutReadRoute.
Import PrfEdge.

From Huma Require Import HumaDutExAluEnable HumaDutExMulDispatch.
From Huma Require Import HumaDutStqWrite HumaDutCsrIrq.
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutStqFastTypeQBWakeBroadcast HumaDutStqFastTypeQBHeldRegister
 HumaDutStqFastTypeQBHeldEnable HumaDutStqDataMerge HumaDutStqDataForward.
From Huma Require Import HumaDutStqFastTypeQBWakePipe HumaDutStqFastTypeQBWakePlans.
From Huma Require Import HumaDutStqFastTypeQBWakeWitness.
Module StqFastTypeQBWakePortAlu.
Import ExMulDispatch StqFastTypeQBHeldRegister ExAluEnable StqFastTypeQBWakeBroadcast
 StqFastTypeQBWakePlans.
Lemma received d st l :
 observed d st -> (l<6)%nat -> flag st (id (matchbit l))=true ->
 flag st (id (src l))=true /\ StqWrite.cut (word st (id (uop_ l))) 126 1=1.
Proof.
 intros H I V. destruct (spec _ I) as (_&_&X&Y&P&C&B&_).
 destruct (good_tap _ _ H 1 _ ltac:(lia) P) as [W E].
 destruct (bool1 _ W) as [b Q]. rewrite Q in E.
 pose proof (StqFastTypeQBWakeBroadcast.masked H false _ _ _ _ _ C (tap_bit _ _ H _ _ _ X) E) as F.
 rewrite (ReadRoute.bit_value _ _ _ _ F),andb_true_iff in V.
 destruct V as [R ->]. exact (conj R Q).
Qed.
Lemma launched d st l :
 observed d st -> (l<6)%nat -> flag st (id (ack l))=true ->
 flag st (id (src l))=true /\ StqWrite.cut (word st (id (uop_ l))) 126 1=1.
Proof.
 intros H I A. destruct (spec _ I) as (_&_&X&Y&P&C&B&_).
 destruct (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ B (width_of _ _ _ C) Y A) as [V _].
 exact (received _ _ _ H I V).
Qed.
Lemma route_range l : (l<6)%nat -> (16<=route l<27)%nat.
Proof. intro I. destruct l as [|[|[|[|[|[|l]]]]]];cbn [route nth];lia. Qed.
Lemma sent_port d st after l :
 PrfEdge.timing st after -> observed d after -> (l<6)%nat ->
 flag st (id (ack l))=true -> flag st (id (fire (port l)))=true ->
 StqFastTypeQBHeldEnable.permitted after (port l) ->
 StqFastTypeQBWakeWitness.hit_port after (pick st 7 (tag (lane (8+l)))).
Proof.
 intros T H I A F G.
 destruct (spec _ I) as (_&B&_&_&_&_&_&U&V&Y&Z&W&C&D).
 destruct (circuit _ I) as (P&X&S0&_&_&_&_&K).
 pose proof T as (e&_&J&_).
 destruct (launched _ _ _ J I A) as [_ Den].
 pose proof (StqFastTypeQBWakePipe.sampled _ _ _ _ _ _ _ _ T X S0 V K F) as E.
 rewrite Den in E.
 pose proof (latched _ _ _ _ _ _ T X S0 _ _ _ _ U) as Q. rewrite F in Q.
 pose proof (StqFastTypeQBHeldEnable.enabled _ _ _ H P (StqFastTypeQBWakePipe.alive _ _ _ T P F) G) as O.
 destruct P as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&R).
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Z (tap_bit _ _ H _ _ _ (width_of _ _ _ R))
    (tap_bit _ _ H _ _ _ Y)) as Hit.
 assert (N:flag after (id (target l))=true) by (unfold flag,target;rewrite E;reflexivity).
 rewrite O,N in Hit.
 exists (route l). split;[exact (route_range _ I)|].
 unfold StqDataMerge.hit. rewrite B,W,C.
 change (flag after (id (hitbit l)) && (word after (id (dest (path l))) =? StqWrite.cut (word st (id (uop_ l))) 158 7)=true).
 rewrite (ReadRoute.bit_value _ _ _ _ Hit),Q,Z.eqb_refl. reflexivity.
Qed.
Lemma sent d st after l :
 PrfEdge.timing st after -> observed d after -> (l<6)%nat ->
 flag st (id (ack l))=true -> flag st (id (fire (port l)))=true ->
 StqFastTypeQBHeldEnable.permitted after (port l) ->
 StqDataForward.fast after (pick st 7 (tag (lane (8+l))))=true.
Proof.
 intros H0 H1 H2 H3 H4 H5. apply StqFastTypeQBWakeWitness.fast.
 exact (sent_port _ _ _ _ H0 H1 H2 H3 H4 H5).
Qed.
End StqFastTypeQBWakePortAlu.
