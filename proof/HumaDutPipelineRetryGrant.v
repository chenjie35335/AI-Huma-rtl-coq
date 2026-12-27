From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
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

From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutCapture HumaDutMatchDecodeBus.
From Huma Require Import HumaDutPipelineWriteBits HumaDutPipelineWriteValid
 HumaDutPipelineWriteFeedback.
Import PipelineWriteBits PipelineWriteValid.
From Huma Require Import HumaDutPipelineRetryPins.
From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryPins PipelineWriteFeedback PipelineRetryEntry.
From Huma Require Import HumaDutPipelineRetryLatch.
Import PipelineRetryLatch.
Module PipelineRetryGrant.
Theorem exact_rewind init env s j i:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 rewind (fst(s(S j))) i=(MatchDecodeBus.powered (env j) &&
 flag (fst(s j)) (id (request (wires i))) && negb (flag (fst(s j)) (id (grant (lane i))))).
Proof.
 intros L I. destruct wiring as (_&_&_&V&_&M&_&G&D&C).
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [a [X R]].
 pose proof (width_of _ _ _ G) as Z0.
 destruct (PhysicalPc.get _ _ X _ _ _ _ Z0) as [Z1 Z2].
 pose proof (Capture.capture _ _ _ H U _ _ _ C) as W.
 change (word (fst(s(S j))) (id retryV)=word (fst(s j)) (id (p 327402 817 646))) in W.
 unfold rewind,nthBit. rewrite W,(ExLoadMux.write _ _ X _ _ _ (width_of _ _ _ D)
   (masked_value _ _ X _ _ _ _ _ D ltac:(lia) Z1 R Z2)).
 destruct (MatchDecodeBus.powered (env j));[|rewrite Z.bits_0;reflexivity].
 destruct (verified _ I) as (_&_&_&_&_&_&_&_&_&_&_&_&_&P&_).
 pose proof (proj1 PipelineWriteValid.layout) as B.
 pose proof (proj1 (PipelineWriteFeedback.verify i I)) as E.
 rewrite (PipelineWriteBits.drive _ _ _ _ (node 178570) true _ _ X (ArbBus.evaluate _ _ _ X B)
  (PhysicalPc.get _ _ X _ _ _ _ (width_of _ _ _ M)) G),Z.land_spec,(out _ _ _ _ _ X I B eq_refl E).
 pose proof (flipped _ _ _ _ _ _ X I V eq_refl P M) as Q.
 unfold nthBit in Q. rewrite Q. reflexivity.
Qed.
Theorem returned init env s j i: DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 flag (fst(s j)) (id (request (wires i)))=true -> MatchDecodeBus.powered (env j)=true ->
 rewind (fst(s(S j))) i=false -> flag (fst(s j)) (id (grant (lane i)))=true.
Proof.
 intros L I B V. rewrite (exact_rewind _ _ _ _ _ L I),B,V. exact (proj1 (negb_false_iff _)).
Qed.
End PipelineRetryGrant.
