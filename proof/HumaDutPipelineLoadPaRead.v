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

From Huma Require Import HumaDutPc.
Import Bus.

From Huma Require Import HumaDutExLoadArray.
From Huma Require Import HumaDutExLoadMeta HumaDutPipelineLoadPaSource HumaDutPipelineL1Slots HumaDutPc.
From Huma Require Import HumaDutPipelineLoadPaReplay.
Module PipelineLoadPaRead.
Import PipelineLoadPaReplay.
Lemma address d st q u:observed d st -> routed d st -> 0<=q<64 -> (4<=u<8)%nat ->
 q=word st (PipelineL1Slots.packet u) ->
 PipelineLoadPaSource.value st u=word st (ExLoadArray.base q+21) mod 2^32.
Proof.
 intros H R B U P. destruct (pins _ U) as [Y [A [D E]]].
 pose proof (proj2 (PhysicalPc.get d st H _ _ _ _ A)) as V. rewrite D,<-P in V.
 pose proof (ExLoadMeta.access d st H _ _ Y R B ltac:(rewrite D;exact V)) as M.
 unfold PipelineLoadPaSource.value. rewrite (proj2 (Nat.ltb_ge u 4) ltac:(lia)),<-E,M.
 pose proof (ExLoadArray.fields _ B) as X. unfold ExLoadArray.layout in X. rewrite !andb_true_iff in X.
 apply (ExLoadArray.field_value st q 103 21 32 32 B ltac:(tauto) ltac:(lia) ltac:(lia)).
Qed.
End PipelineLoadPaRead.
