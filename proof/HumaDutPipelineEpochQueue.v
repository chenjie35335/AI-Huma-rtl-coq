From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExLoadResponse.
From Huma Require Import HumaDutPipelineWriteBits HumaDutPipelineWriteValid
 HumaDutPipelineWriteAgain HumaDutPipelineWriteInput HumaDutPipelineWriteHold.
Import PipelineWriteBits PipelineWriteValid.

From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryEntry.
From Huma Require Import HumaDutPipelineRetryRoute.

From Huma Require Import HumaDutPipelineRetryLatch HumaDutPipelineWriteReq HumaDutMatchDecodeBus
 HumaDutCapture HumaDutReadRoute HumaDutGuard.
Module PipelineEpochQueue.
From Huma Require Import HumaDutBus.
Import Bus PipelineWriteHold.
Lemma rise_set d st i:observed d st -> (14<=i<18)%nat -> fresh st i=true ->
 pending st i=true -> start st i=true \/ waiting st i=true.
Proof.
 intros H I F Q. apply orb_true_iff in Q as [Q|Q];[now right|left].
 destruct wiring as (_&_&_&_&V&_&M&_).
 destruct (verified _ I) as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&P).
 destruct PipelineWriteValid.layout as (_&_&B&_&G&T&_).
 pose proof (proj1 (PipelineWriteAgain.verify i I)) as E.
 unfold start,nthBit.
 rewrite (PipelineWriteBits.drive _ _ _ _ (node 177999) true _ _ H (ArbBus.evaluate _ _ _ H B)
  (PhysicalPc.get _ _ H _ _ _ _ T) G),Z.land_spec,(out _ _ _ _ _ H I B eq_refl E).
 pose proof (PipelineRetryLatch.flipped _ _ _ _ _ _ H I V eq_refl P M) as R. unfold nthBit in R. apply andb_true_iff. split;[exact Q|]. refine (eq_trans R _).
 destruct (PipelineRetryRoute.selection _ _ H _ I) as [_ [D _]]. rewrite D.
 unfold PipelineRetryRoute.new_,PipelineRetryRoute.open_. rewrite F.
 reflexivity.
Qed.
Lemma set d st i:observed d st -> routed d st -> PhysicalGuard.read d st 2 true ->
 (14<=i<18)%nat -> fresh st i=true -> pending st i=true ->
 flag st (id (outer (wires i)))=true.
Proof.
 intros H R T I F Q. destruct (verify _ I) as (_&A&B&C&D&E&G&M&N&Z&J&K&_).
 destruct (PipelineRetryRoute.selection _ _ H _ I) as [V _].
 unfold PipelineRetryRoute.old,PipelineRetryRoute.open_ in V. rewrite F in V.
 change (flag st (id (PipelineWriteReq.parked (PipelineWriteReq.row i)))=false) in V.
 unfold test in A,B,C. unfold dummy in D,G,M.
 rewrite (PipelineWriteInput.yes _ _ H R _ _ _ _ _ A D (width_of _ _ _ E) T).
 unfold flag. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) E
   (tap_bit _ _ H _ _ _ Z) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ G))),V.
 change (flag st (id (third (wires i)))=true).
 rewrite (PipelineWriteInput.yes _ _ H R _ _ _ _ _ B G (width_of _ _ _ M) T),
   (PipelineWriteInput.no _ _ H R _ _ _ _ _ _ C M (width_of _ _ _ N) Z V).
 pose proof (rise_set _ _ _ H I F Q) as X.
 apply (ReadRoute.bit_value d st). apply (compute _ _ H _ _ _ _ _ _ N).
 pose proof (tap7 _ _ _ _ H I J) as U. pose proof (tap7 _ _ _ _ H I K) as Y.
 unfold ev,RV.resize,RV.cast in *. cbn [evalExpr] in *. rewrite U,Y.
 unfold start,waiting in X. destruct (nthBit st (id rise) i);[reflexivity|].
 destruct X as [D0|D0];[discriminate|rewrite D0;reflexivity].
Qed.
Theorem collision init env s j i:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 MatchDecodeBus.powered (env j)=true -> fresh (fst(s j)) i=true -> pending (fst(s j)) i=true ->
 waiting (fst(s(S j))) i=true.
Proof.
 intros L I X F Q. destruct PipelineWriteValid.layout as (_&V&_&_&_&_&_&_&_&N&C).
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [a [J R]].
 pose proof (Capture.capture _ _ _ H U _ _ _ C) as W.
 change (word (fst(s(S j))) (id oldV)=word (fst(s j)) 327399) in W.
 pose proof (ArbBus.driven _ _ PipelineWriteValid.pending 327399 817 32 _ J R V ltac:(vm_compute;auto) N) as Y.
 unfold waiting,nthBit. rewrite W,Y,X,(out _ _ _ _ _ H I V eq_refl (proj1 (verify _ I))).
 destruct (PipelineWriteInput.current _ _ _ _ (DutEdge.previous _ _ _ _ L) X) as (e&O&A&B).
 exact (set _ _ _ O A B I F Q).
Qed.
End PipelineEpochQueue.
