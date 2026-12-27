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

From Huma Require Import HumaDutExMulCapture HumaDutExLoadBits HumaDutExLoadResponse.
From Huma Require Import HumaDutPipelineWriteBits HumaDutPipelineWriteValid
 HumaDutPipelineWriteAgain HumaDutPipelineWriteFeedback HumaDutPipelineWriteInput
 HumaDutPipelineWriteHold.
Import PipelineWriteBits PipelineWriteValid ExMulCapture.
From Huma Require Import HumaDutPipelineRetryPins.
From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryPins PipelineWriteFeedback PipelineRetryEntry.
From Huma Require Import HumaDutPipelineRetryRoute.
Module PipelineRetryLatch.
Lemma flipped d st i b l a:observed d st -> (14<=i<18)%nat ->
 ArbBus.valid b -> ArbBus.width b=7 ->
 ArbBus.field b (Z.of_nat i-14) 1=Some (Some (direct a 1)) ->
 drives l 7 (ExLoadBits.invert (RV.resize 7 (ArbBus.expr b))) ->
 nthBit st (id l) i=negb (flag st (id a)).
Proof.
 intros H I B W E D. pose proof (ArbBus.evaluate _ _ _ H B) as X. rewrite W in X.
 unfold nthBit. rewrite <- (out _ _ _ _ _ H I B W E).
 exact (ExLoadBits.drive d st H _ 7 _ _ ltac:(lia) D (ExLoadBits.inverted d st _ _ _
  (ExLoadBits.sized d st 7 _ _ ltac:(lia) (ExLoadBits.from_good _ _ _ _ _ X))) (Z.of_nat i-14) ltac:(lia)).
Qed.
Lemma conflict init env s j i: DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 issue (fst(s(S j))) i=true ->
 flag (fst(s j)) (id (request (wires i)))=true /\ flag (fst(s j)) (id (grant (lane i)))=false.
Proof.
 intros L I F. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (PipelineWriteAgain.replay _ _ _ H I F)) as R.
 destruct wiring as (_&_&_&V&_&M&_&G&D&C).
 destruct (clocked _ _ _ _ _ _ _ (p 178571 817 560) L I C D (width_of _ _ _ G) R) as (_&_&U).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [f X].
 destruct (verified _ I) as (_&_&_&_&_&_&_&_&_&_&_&_&_&P&_).
 pose proof (proj1 PipelineWriteValid.layout) as B.
 pose proof (proj1 (PipelineWriteFeedback.verify i I)) as E.
 unfold nthBit in U.
 rewrite (PipelineWriteBits.drive _ _ _ _ (node 178570) true _ _ X (ArbBus.evaluate _ _ _ X B)
  (PhysicalPc.get _ _ X _ _ _ _ (width_of _ _ _ M)) G),Z.land_spec,
  (out _ _ _ _ _ X I B eq_refl E) in U.
 apply andb_prop in U as [Y Z0]. split;[exact Y|].
 pose proof (flipped _ _ _ _ _ _ X I V eq_refl P M) as Q.
 unfold nthBit in Q. rewrite Q in Z0. apply negb_true_iff in Z0. exact Z0.
Qed.
Lemma unused d st i:observed d st -> (14<=i<18)%nat -> start st i=true ->
 issue st i=true /\ flag st (id (useNew (wires i)))=false.
Proof.
 intros H I S. destruct wiring as (_&_&_&_&V&_&M&_).
 destruct (verified _ I) as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&P).
 destruct PipelineWriteValid.layout as (_&_&B&_&G&T&_).
 pose proof (proj1 (PipelineWriteAgain.verify i I)) as E.
 unfold start,nthBit in S.
 rewrite (PipelineWriteBits.drive _ _ _ _ (node 177999) true _ _ H (ArbBus.evaluate _ _ _ H B)
  (PhysicalPc.get _ _ H _ _ _ _ T) G),Z.land_spec,(out _ _ _ _ _ H I B eq_refl E) in S.
 apply andb_prop in S as [Y Z0]. split;[exact Y|].
 pose proof (flipped _ _ _ _ _ _ H I V eq_refl P M) as Q.
 unfold nthBit in Q. change (nthBit st (id (p 177999 812 692)) i=true) in Z0. unfold nthBit in Z0. rewrite Q in Z0. apply negb_true_iff in Z0. exact Z0.
Qed.
Lemma ready init env s j i:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 no_block (fst(s j)) i -> fresh (fst(s j)) i=false -> waiting (fst(s(S j))) i=false.
Proof.
 intros L I B F. destruct (waiting (fst(s(S j))) i) eqn:W;[|reflexivity].
 destruct (PipelineWriteHold.verify _ I) as (P&A&_&_&D&E&G&_&_&T&_).
 destruct (PipelineWriteInput.queued _ _ _ _ _ _ L I P W) as (_&J&U).
 destruct (PipelineWriteInput.current _ _ _ _ (DutEdge.previous _ _ _ _ L) J) as (d&H&R&X).
 pose proof (PipelineWriteHold.step _ _ _ H R X I U) as Y.
 unfold PipelineWriteHold.test in A. unfold PipelineWriteHold.dummy in D.
 rewrite (PipelineWriteInput.yes _ _ H R _ _ _ _ _ A D (width_of _ _ _ E) X) in U.
 unfold flag in U. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) E
   (tap_bit _ _ H _ _ _ T) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ G))) in U.
 destruct (PipelineRetryRoute.selection _ _ H _ I) as (M&N&_).
 unfold PipelineRetryRoute.new_,PipelineRetryRoute.old,PipelineRetryRoute.open_ in M,N.
 unfold no_block in B. rewrite B,F in M,N. cbn [andb negb] in M,N.
 rewrite M in U. destruct Y as [Y|Y].
 - destruct (unused _ _ _ H I Y) as [C Z0]. rewrite N,C in Z0. destruct (waiting (fst(s j)) i);[discriminate U|discriminate Z0].
 - rewrite Y in U. discriminate.
Qed.
End PipelineRetryLatch.
