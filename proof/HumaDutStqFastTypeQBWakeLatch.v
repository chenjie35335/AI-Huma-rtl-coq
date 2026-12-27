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
From Huma Require Import HumaDutReadZero HumaDutEdge.
Import Bus ReadZero.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchPipe HumaDutMatchExtract.

From Huma Require Import HumaDutStqFastTypeFlow.

From Huma Require Import HumaDutNpcDeepFlow HumaDutStqFastTypeAlu.
From Huma Require Import HumaDutStqFastTypeQBWakeFlow HumaDutStqFastTypeQBWakeRaw HumaDutNpcDeepBundle.
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
Module StqFastTypeQBWakeLatch.
Import MatchExtract MatchPipe MatchDecodeBus StqFastTypeQBWakeFlow.
Definition kind:=NpcDeepFlow.Kind.
Definition safe k b:=k=6 -> b=1.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 safe (slice st (single (NpcDeepFlow.raw kind i)) 5) (slice st (single (raw Src i)) 1).
Proof.
 intros H I. change (safe (slice st (single (NpcDeepFlow.raw kind i)) (NpcDeepFlow.length kind))
   (cut (word st (id (pin i))) 0 1)).
 rewrite (NpcDeepBundle.raw_field _ _ _ _ H I).
 change (safe (word st (StqFastTypeFlow.raw i)) (cut (word st (id (pin i))) 0 1)).
 rewrite <- (proj2 (StqFastTypeAlu.ids _ I)). intro K.
 rewrite (StqFastTypeQBWakeRaw.enabled _ _ _ H I K). reflexivity.
Qed.
Lemma zero : safe 0 0. Proof. intro C;discriminate C. Qed.
Lemma decoded start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst (s (S j)) in safe (NpcDeepFlow.db kind st i) (db Src st i).
Proof.
 intros L I. cbv zeta. pipeline_stage j L k Prev take_decode.
   rewrite (NpcDeepFlow.latchD _ _ _ _ _ kind L I),(latchD _ _ _ _ _ Src L I).
 pipeline_cases Prev j Hold zero.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (raw_ok _ _ _ H I).
 - exact (Hold eq_refl).
Qed.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 safe (NpcDeepFlow.wb kind (fst (s j)) i) (wb Src (fst (s j)) i).
Proof.
 intros L I. pipeline_stage j L k Prev take_rename.
   rewrite (NpcDeepFlow.dispatch _ _ _ _ _ kind L I),(dispatch _ _ _ _ _ Src L I).
 pipeline_cases Prev j Hold zero.
 - exact (decoded _ _ _ _ _ L I).
 - specialize (Hold eq_refl).
   rewrite (NpcDeepFlow.latchR _ _ _ _ _ kind L I),(latchR _ _ _ _ _ Src L I).
   exact Hold.
Qed.
Theorem registered start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 safe (NpcDeepFlow.rb kind (fst (s (S j))) i) (rb Src (fst (s (S j))) i).
Proof.
 intros L I. rewrite (NpcDeepFlow.latchR _ _ _ _ _ kind L I),(latchR _ _ _ _ _ Src L I).
 exact (sent _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I).
Qed.
End StqFastTypeQBWakeLatch.
