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

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutPipelineL1Bus HumaDutNpcDeepLdIqLsuStage.

From Huma Require Import HumaDutPipelineL1Slots.

From Huma Require Import HumaDutPipelineL1Rank.
From Huma Require Import HumaDutPipelineLoadPaMode HumaDutNpcDeepLdIqLsuTlMux.
From Huma Require Import HumaDutRobFlags HumaDutReadRoute.
From Huma Require Import HumaDutNpcDeepStaTlbLdArray HumaDutNpcDeepStaTlbPins HumaDutNpcDeepLdIqLsuSticky HumaDutNpcDeepLdIqLsuPairs.
Module NpcDeepStaTlbLdGate.
Import NpcDeepLdIqLsuStage NpcDeepStaTlbLdArray.
Definition success i:=nth (i-14)%nat [L 95947 791 187; L 95965 791 521; L 95984 791 847; L 96003 794 807] (L 0 0 0).
Definition sent st i:=flag st (id (NpcDeepStaTlbPins.valid (lane i)))=true.
Definition gates i:=let r:=line1 i in
 drives (success i) 1 (la (op (need r)) (op (hit r))) /\
 drives (NpcDeepStaTlbPins.valid (lane i)) 1 (VExprBinOp VBinLOr (op (success i)) (op (fault r))).
Lemma check i:(14<=i<18)%nat -> gates i.
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 vm_compute;repeat constructor.
Qed.
Lemma target d st i:observed d st -> (14<=i<18)%nat -> sent st i ->
 NpcDeepLdIqLsuTlMux.target st (row st i) i=true.
Proof.
 intros H I V. destruct (check _ I) as [A B].
 destruct (NpcDeepLdIqLsuStage.verified i I) as (_&_&_&_&P&Q&_&X&Y&_&N&F&_).
 pose proof (logical _ _ H _ _ _ _ _ N (RobFlags.bit_at _ _ H _ P) (RobFlags.bit_at _ _ H _ Q)) as M.
 pose proof (ReadRoute.bit_value _ _ _ _ M) as W.
 pose proof (logical _ _ H _ _ _ _ _ A M (tap_bit _ _ H _ _ _ X)) as G.
 pose proof (logical _ _ H _ _ _ _ _ F M (tap_bit _ _ H _ _ _ Y)) as D.
 pose proof (ReadRoute.bit_value _ _ _ _ (NpcDeepLdIqLsuSticky.logical_or _ _ _ _ _ _ _ H B G D)) as T.
 unfold sent in V. rewrite T in V.
 unfold NpcDeepLdIqLsuTlMux.target,NpcDeepLdIqLsuPairs.index,row. rewrite Z.eqb_refl,W,andb_true_r.
 apply orb_true_iff in V as [V|V];exact (proj1 (andb_prop _ _ V)).
Qed.
End NpcDeepStaTlbLdGate.
