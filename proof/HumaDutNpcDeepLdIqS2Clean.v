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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExLoadResponse.

From Huma Require Import HumaDutPipelineWritePort.
Import PipelineWritePort.

From Huma Require Import HumaDutTrace HumaDutPipelineWriteCache HumaDutPipelineWriteDcl
 HumaDutPipelineWriteAgain.
Import HumaNative.
From Huma Require Import HumaDutPipelineWriteValid HumaDutNpcDeepLdIqS2Retry.
Module NpcDeepLdIqS2Clean.
Import PipelineWriteCache PipelineWriteValid NpcDeepLdIqS2Retry.
Lemma confirmed d st i:observed d st -> (14<=i<18)%nat ->
 word st (id (snd (PipelineWriteDcl.access i)))=0 -> word st (id (actual (path i)))=0.
Proof.
 intros H I. assert (B:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct B as [->|[->|[->| ->]]];try exact (fun x=>x).
 assert (T:atwidth switch 1 /\ atwidth (actual (path 17)) 2 /\
  drives (snd (PipelineWriteDcl.access 17)) 2 (VExprCond (op switch) (RV.lit 2 1) (op (actual (path 17)))))
 by (vm_compute;repeat constructor;discriminate).
 destruct T as (A&B&C).
 rewrite (ExLoadResponse.conditional _ _ H _ 2 _ _ _ _ 1 _ ltac:(lia) C (tap_bit _ _ H _ _ _ A)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ B)).
 destruct (flag _ _);[discriminate|auto].
Qed.
Lemma rewind_low d st i:observed d st -> (14<=i<18)%nat ->
 flag st (id (hit i))=true -> word st (id (snd (PipelineWriteDcl.access i)))=0 -> rewind st i=false.
Proof.
 intros H I A C. pose proof (confirmed _ _ _ H I C) as K.
 destruct (rewind _ _) eqn:R;[pose proof (conflict _ _ _ H I A R);congruence|reflexivity].
Qed.
Theorem clean init env s j i q:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 PipelineWriteDcl.returned (fst(s(S j))) q i ->
 busy (fst(s(S j))) i=true /\ rewind (fst(s(S j))) i=false /\ start (fst(s(S j))) i=false.
Proof.
 intros L I W. destruct (PipelineWritePort.previous _ _ _ _ _ _ L I W) as [A _].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (rewind_low _ _ _ H I A (proj1 (proj2 (proj2 W)))) as R.
 split;[exact (PipelineWriteAgain.active _ _ _ H I A)|]. split;[exact R|].
 destruct (start _ _) eqn:B;[pose proof (proj2 (PipelineWriteAgain.repark _ _ _ H I B));congruence|reflexivity].
Qed.
End NpcDeepLdIqS2Clean.
