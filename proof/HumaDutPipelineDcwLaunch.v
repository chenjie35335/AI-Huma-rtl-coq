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
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExLoadResponse.

From Huma Require Import HumaDutNpcDeepLdIqLsuValid HumaDutRobFlags.
From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutPipelineWriteReq.
From Huma Require Import HumaDutPipelineDcwPins HumaDutGuard HumaDutStore.
Module PipelineDcwLaunch.
Import PipelineDcwPins NpcDeepLdIqLsuValid NpcDeepLdIqLsuStage PipelineWriteReq.
Section View.
Variables d st:State.
Hypothesis H:observed d st.
Lemma invert k e b : drives k 1 (VExprUniOp VUniNot e) ->
 ev d st e=NativeStore.value 1 (Z.b2z b) -> PhysicalGuard.read d st (id k) (negb b).
Proof.
 intros R G. apply (compute _ _ H _ _ _ _ _ _ R).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in G.
 rewrite G. destruct b;reflexivity.
Qed.
Theorem sent i:(14<=i<18)%nat -> flag st (id (send (row i)))=true ->
 let p:=pins i in flag st (id (enabled (line i)))=true /\ flag st (id (io p))=false /\
 flag st (id (cam p))=false /\ flag st (id (blk p))=false /\ word st (id (loc (line1 i)))=0.
Proof.
 intros I S p. unfold p. destruct (wires i I) as (W&IO&CA&BU&P&K&D0&MI&D1&CF&D2&RE&L&_).
 destruct (PipelineWriteReq.checked _ I) as (_&_&_&_&_&_&_&_&_&U&E&_).
 destruct (verified i I) as (_&_&_&_&V&A&_&H0&_&_&_&_&D&F&G).
 pose proof (RobFlags.bit_at _ _ H _ A) as Y.
 pose proof (logical _ _ H _ _ _ _ _ D0 (RobFlags.bit_at _ _ H _ V) (tap_bit _ _ H _ _ _ (width_of _ _ _ W))) as R0.
 pose proof (logical _ _ H _ _ _ _ _ D1 R0 (invert _ _ _ MI (tap_bit _ _ H _ _ _ IO))) as R1.
 pose proof (logical _ _ H _ _ _ _ _ D2 R1 (invert _ _ _ CF (tap_bit _ _ H _ _ _ CA))) as R2.
 pose proof (RobFlags.bit_at _ _ H _ BU) as B.
 pose proof (logical _ _ H _ _ _ _ _ L R2 (invert _ _ _ RE B)) as R3.
 pose proof (logical _ _ H _ _ _ _ _ U (tap_bit _ _ H _ _ _ E) R3) as R4.
 rewrite (ReadRoute.bit_value _ _ _ _ R4),!andb_true_iff,!negb_true_iff in S.
 destruct S as [T [[[[_ A0] A1] A2] A3]].
 split;[exact T|]. split;[exact A1|]. split;[exact A2|]. split.
 - pose proof (logical _ _ H _ _ _ _ _ K (tap_bit _ _ H _ _ _ P) B) as Z0.
   rewrite (ReadRoute.bit_value _ _ _ _ Z0),A3. apply andb_false_r.
 - pose proof (ExLoadResponse.conditional _ _ H _ 2 _ _ _ _ 0 _ ltac:(lia) F (tap_bit _ _ H _ _ _ H0)
    ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D))) as F0.
   pose proof (ExLoadResponse.conditional _ _ H _ 2 _ _ _ _ _ 0 ltac:(lia) G Y
    (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ F)) ltac:(split;[lia|reflexivity])) as G0.
   pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ 1 ltac:(lia) W Y
    (PhysicalPc.get _ _ H _ _ _ _ H0) ltac:(split;[lia|reflexivity])) as X.
   unfold flag in A0. rewrite X in A0. rewrite G0,F0.
   destruct (pick st 1 (ask (line1 i))=?1);[unfold flag;rewrite A0|];reflexivity.
Qed.
End View.
End PipelineDcwLaunch.
