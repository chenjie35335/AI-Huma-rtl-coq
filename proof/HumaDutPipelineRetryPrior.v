From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutExLoadResponse
 HumaDutMatchDecodeBus.
From Huma Require Import HumaDutPipelineWriteBits HumaDutPipelineWriteReq HumaDutPipelineWriteValid
 HumaDutPipelineWriteFeedback HumaDutPipelineWriteInput HumaDutPipelineWriteHold.
Import PipelineWriteBits PipelineWriteReq PipelineWriteValid ExMulCapture.
From Huma Require Import HumaDutPipelineRetryPins.
From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryPins PipelineWriteFeedback PipelineRetryEntry.
From Huma Require Import HumaDutPipelineRetryLatch HumaDutPipelineRetryRoute
 HumaDutPipelineWriteCache HumaDutReclaim HumaDutStatusBits.
Import PipelineRetryLatch.
From Huma Require Import HumaDutPipelineRetryCause.
Module PipelineRetryPrior.
Import PipelineRetryCause.
Lemma filtered init env s j i:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 MatchDecodeBus.powered (env j)=true ->
 pick (fst(s(S j))) 1 (PipelineWriteCache.slice1 prefetch i)=pick (fst(s j)) 1 (pf i).
Proof.
 intros L I P. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (PipelineWriteInput.current _ _ _ _ (DutEdge.previous _ _ _ _ L) P) as [a [J [_ X]]].
 pose (w:=p 327404 818 735). pose (v:=p 177994 818 430).
 assert (C:Capture.ff 4 (direct prefetch 4) (direct w 4)) by (vm_compute;repeat constructor;discriminate).
 assert (D:drives w 4 (VExprCond (node 2) (op v) (op prefetch)) /\ atwidth v 4 /\ atwidth prefetch 4)
   by (vm_compute;repeat constructor;discriminate).
 destruct D as [D [A B]].
 change (bitSlice (word (fst(s(S j))) (id prefetch)) (Z.of_nat i-14) (Z.of_nat i-14+1)=pick (fst(s j)) 1 (pf i)).
 rewrite (Capture.capture _ _ _ H U _ _ _ C:word (fst(s(S j))) (id prefetch)=word (fst(s j)) (id w)).
 rewrite (ExLoadResponse.conditional _ _ J _ 4 _ _ _ true _ _ ltac:(lia) D X
    (PhysicalPc.get _ _ J _ _ _ _ A) (PhysicalPc.get _ _ J _ _ _ _ B)). reflexivity.
Qed.
Lemma active init env s j i:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 selected_response (fst(s(S j))) i=true -> flag (fst(s j)) (id (request (wires i)))=true.
Proof.
 intros L I S0. destruct (Frame.at_edge _ _ _ _ L) as [g X].
 destruct (response _ _ X _ I S0) as (G&_&PF).
 destruct PipelineWriteValid.layout as (V&_&_&B&_&_&M&N&C&_).
 destruct (clocked _ _ _ _ i _ _ (ReadZero.L 178569 818 722) L I C N (width_of _ _ _ M) G) as [_ [P T]].
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose proof (proj1 (PipelineWriteFeedback.verify _ I)) as F.
 unfold nthBit in T. rewrite (PipelineWriteBits.drive d _ (ReadZero.L 178569 818 722) _ _ false _ _ H (ArbBus.evaluate _ _ _ H V)
  (ArbBus.evaluate _ _ _ H B) M),Z.lor_spec,(out _ _ _ _ _ H I V eq_refl F) in T.
 destruct (orb_prop _ _ T) as [Y|Y];[exact Y|].
 change (Z.testbit (parts 0 (word (fst(s j)) 177994) 3 4) (Z.of_nat i-14)=true) in Y.
 rewrite StatusBits.part_bit in Y by lia.
 rewrite (proj2 (Z.ltb_lt (Z.of_nat i-14) 4) ltac:(lia)) in Y.
 rewrite <-Reclaim.extract in Y by lia. change (pick (fst(s j)) 1 (pf i)=?1=true) in Y.
 rewrite (filtered _ _ _ _ _ L I P),Y in PF. discriminate PF.
Qed.
Theorem blocked_by_new init env s j i:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 pending (fst(s(S j))) i=true -> fresh (fst(s j)) i=false -> no_block (fst(s(S j))) i.
Proof.
 intros L I A B. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold no_block. rewrite (unblocked _ _ H _ I (PipelineWriteCache.empty _ _ _ _ L)).
 destruct (selected_response (fst(s(S j))) i) eqn:V;[|reflexivity].
 destruct (response _ _ H _ I V) as (_&D&_).
 unfold pending in A. rewrite D,orb_false_r in A.
 pose proof (active _ _ _ _ _ L I V) as R.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [g X].
 destruct (PipelineRetryRoute.selection _ _ X _ I) as (_&_&_&P).
 rewrite P in R. unfold PipelineRetryRoute.new_,PipelineRetryRoute.old,PipelineRetryRoute.open_ in R.
 destruct (flag (fst(s j)) (id (blocked (lane i)))) eqn:Q.
 - rewrite B in R. discriminate R.
 - rewrite (ready _ _ _ _ _ L I Q B) in A. discriminate A.
Qed.
Theorem absent init env s j i:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 fresh (fst(s j)) i=false -> pending (fst(s j)) i=false -> pending (fst(s(S j))) i=false.
Proof.
 intros L I ND W. destruct (pending (fst(s(S j))) i) eqn:E;[|reflexivity].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 unfold pending in E. apply orb_true_iff in E as [Y|Y].
 - destruct (PipelineWriteInput.queued _ _ _ _ _ _ L I (proj1 (PipelineWriteHold.verify _ I)) Y) as (_&J&U).
   destruct (PipelineWriteInput.current _ _ _ _ (DutEdge.previous _ _ _ _ L) J) as (e&V&R&X).
   unfold pending in W. apply orb_false_iff in W as [B C].
   destruct (PipelineWriteHold.step _ _ _ V R X I U) as [Z0|Z0];[pose proof (proj1 (unused _ _ _ H I Z0));congruence|congruence].
 - pose proof (proj2 (PipelineRetryRoute.empty _ _ H i I W)) as G.
   pose proof (proj1 (conflict _ _ _ _ _ L I Y)) as V. congruence.
Qed.
End PipelineRetryPrior.
