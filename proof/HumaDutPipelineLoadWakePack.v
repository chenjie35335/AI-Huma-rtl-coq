From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutStore HumaDutBus HumaDutReadZero HumaDutSelect
 HumaDutPc HumaDutPipelineFillPending HumaDutCsrPathIqLimitProd.
Module PipelineLoadWakePack.
Import NativeStore Bus ReadZero CsrPathIqLimitProd.
Definition payload (p:nat->link):=
 join 43 39 (join 4 2 (join 2 1 (op (p 2%nat)) (op (p 3%nat))) (join 2 1 (op (p 4%nat)) (RV.lit 1 0)))
 (join 39 35 (join 4 1 (op (p 5%nat)) (RV.lit 1 0)) (join 35 33 (op (p 6%nat)) (op (p 7%nat)))).
Lemma pack d st (H:observed d st) (p:nat->link):
 atwidth (p 2%nat) 1 -> atwidth (p 3%nat) 1 -> atwidth (p 4%nat) 1 ->
 atwidth (p 5%nat) 3 -> atwidth (p 6%nat) 2 -> atwidth (p 7%nat) 33 ->
 Z.testbit (word st (id (p 3%nat))) 0=Z.testbit (word st (id (p 7%nat))) 32 ->
 exists x,Select.good d st 43 (payload p) x /\ Z.testbit x 41=Z.testbit x 32.
Proof.
 intros A B C D E F T.
 assert (Z0:Select.good d st 1 (RV.lit 1 0) 0) by (split;[lia|reflexivity]).
 pose proof (PipelineFillPending.cat d st (op (p 2%nat)) (op (p 3%nat)) 1 1 _ _ ltac:(lia) ltac:(lia)
   (PhysicalPc.get _ _ H _ _ _ _ A) (PhysicalPc.get _ _ H _ _ _ _ B)) as U.
 pose proof (PipelineFillPending.cat d st (op (p 4%nat)) _ 1 1 _ _ ltac:(lia) ltac:(lia)
   (PhysicalPc.get _ _ H _ _ _ _ C) Z0) as V.
 pose proof (PipelineFillPending.cat d st (op (p 5%nat)) _ 3 1 _ _ ltac:(lia) ltac:(lia)
   (PhysicalPc.get _ _ H _ _ _ _ D) Z0) as W.
 pose proof (PipelineFillPending.cat d st (op (p 6%nat)) (op (p 7%nat)) 2 33 _ _ ltac:(lia) ltac:(lia)
   (PhysicalPc.get _ _ H _ _ _ _ E) (PhysicalPc.get _ _ H _ _ _ _ F)) as X.
 pose proof (PipelineFillPending.cat d st _ _ 2 2 _ _ ltac:(lia) ltac:(lia) U V) as Y.
 pose proof (PipelineFillPending.cat d st _ _ 4 35 _ _ ltac:(lia) ltac:(lia) W X) as K.
 eexists. split;[exact (PipelineFillPending.cat d st _ _ 4 39 _ _ ltac:(lia) ltac:(lia) Y K)|].
 rewrite (above _ _ _ _ 41), (above _ _ _ _ (41-39)), (below _ _ _ _ (41-39-2)),
    ! (below _ _ _ _ 32) by lia. exact T.
Qed.
End PipelineLoadWakePack.
