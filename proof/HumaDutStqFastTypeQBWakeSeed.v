From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutStqFastTypeQBHeldWaiting.
Import StqFastTypeQBHeldWaiting.

From Huma Require Import HumaDutStqFastTypeQBHeldTime.

Import StqFastTypeQBHeldTime.
From Huma Require Import HumaDutStqFastTypeQBDTag.

From Huma Require Import HumaDutStqFastTypeQBWakeStart HumaDutStqFastTypeQBWakePulse2
 HumaDutStqFastTypeQBWakeDemand HumaDutReadZero HumaDutFrame.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQBWakeVector.
From Huma Require Import HumaDutStqFastTypeQBWakeAnswer HumaDutStqFastTypeQBDTag HumaDutPc.
From Huma Require Import HumaDutNpcDeepLdIqBusyWindow.
Module StqFastTypeQBWakeSeed.
Import StqFastTypeQBWakeStart WbRobRetained StqFastTypeQBWakeDemand.
Theorem port init env s t a b q k v :
 DutTrace.legal init env s t -> covers env s t -> (0<a<=q /\ q<k<t)%nat ->
 (b<8)%nat -> StqFastTypeQBDTag.tag s a b=v -> v<>0 -> ready env s a t ->
 NpcDeepLdIqBusyWindow.answer s q v k -> StqFastTypeQBWakeStart.response s a b v q k.
Proof.
 intros L C T B V NZ R Q n O D X.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ a L ltac:(lia))) as [d H].
 destruct (pins _ B) as (_&_&E&_&_&K&_).
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ K)) as W. rewrite E in W.
 change (0<=StqFastTypeQBDTag.tag s a b<128) in W. rewrite V in W.
 assert (N:0<v<128) by lia.
 refine (NpcDeepLdIqBusyWindow.response init env s t a q k v L (proj1 C) T N R Q n O _ X).
 destruct D as [[-> [F [A [Y|Y]]]]|[Y Z]].
 - left;auto.
 - right. split;[|intros;lia]. rewrite <-V.
   assert (J:StqFastTypeQBWakePulse2.pin b=ReadZero.id (pulse (entry b))) by
     (do 8 (destruct b;[reflexivity|]);lia).
   rewrite <-J in Y. exact (StqFastTypeQBWakePulse2.source _ _ _ H B Y).
 - right. split;[|exact Z]. destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ q L ltac:(lia))) as [e M].
   exact (StqFastTypeQBWakeVector.source _ _ _ M N Y).
Qed.
Theorem source init env s t a b q k v :
 DutTrace.legal init env s t -> covers env s t -> (0<a<=q /\ q<k<t)%nat ->
 (b<8)%nat -> StqFastTypeQBDTag.tag s a b=v -> v<>0 -> ready env s a t ->
 StqFastTypeQBWakeAnswer.request s q v k -> StqFastTypeQBWakeStart.response s a b v q k.
Proof.
 intros L C T B V NZ R Q.
 exact (port init env s t a b q k v L C T B V NZ R (or_introl Q)).
Qed.
End StqFastTypeQBWakeSeed.
