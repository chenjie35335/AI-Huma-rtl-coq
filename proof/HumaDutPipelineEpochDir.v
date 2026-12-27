From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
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

From Huma Require Import HumaDutPipelineWriteIndex HumaDutStqFastTypeQBHeldFeedback HumaDutRobFlags.
From Huma Require Import HumaDutPipelineWriteL3 HumaDutPipelineWriteRows.
From Huma Require Import HumaDutPipelineWriteLaunch.

From Huma Require Import HumaDutPipelineWriteDcl HumaDutPipelineWriteMux HumaDutNpcDeepLdIqLsuHasData HumaDutStq.
Import PipelineWriteL3 PipelineWriteDcl.
Module PipelineEpochDir.
Definition rs_dir st i:=flag st (id (n (path i))).
Definition wbd_l2 st i:=flag st (NpcDeepLdIqLsuHasData.selected i).
Lemma inv i:(14<=i<18)%nat ->
 drives (l (path i)) 1 (VExprUniOp VUniNot (op (sel i))).
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;vm_compute;reflexivity.
Qed.
Lemma enable a0 st q i:observed a0 st -> (14<=i<18)%nat -> returned st q i ->
 flag st (id (k (path i)))=true /\ flag st (id (r (path i)))=true /\ flag st (id (e (path i)))=true.
Proof.
 intros H I (V&W&R&Eq&Z).
 destruct (PipelineWriteDcl.verify i I) as (A&B&C&D&G&T).
 assert (X:PhysicalGuard.read a0 st (id (fst (access i))) (negb (pick st 1 (top i)=?1))).
 { apply (compute _ _ H _ _ _ _ _ _ D).
   pose proof (RobFlags.bit_at _ _ H _ B) as Y. unfold ev,RV.resize,RV.cast in *. cbn [evalExpr] in *.
   rewrite Y. destruct (pick st 1 (top i)=?1);reflexivity. }
 split.
 - rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ G
     (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ (width_of _ _ _ D)))),
     (ReadRoute.bit_value _ _ _ _ X),W,V. reflexivity.
 - split.
   + destruct (PhysicalPc.get _ _ H _ _ _ _ C) as [_ E].
     assert (K:PhysicalGuard.read a0 st (id (r (path i))) true).
     { apply (compute _ _ H _ _ _ _ _ _ T).
       unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in E. rewrite E,R. reflexivity. }
     exact (ReadRoute.bit_value _ _ _ _ K).
   + change (flag st (id (PipelineWriteRows.route true i))=true).
     rewrite (PipelineWriteMux.decode _ _ true i H I). subst q. exact Z.
Qed.
Theorem active d st q i:observed d st -> (14<=i<18)%nat -> returned st q i ->
 rs_dir st i=negb (wbd_l2 st i).
Proof.
 intros H I V. destruct (enable _ _ _ _ H I V) as (X&Y&Z).
 destruct (PipelineWriteL3.verify _ I) as (_&_&_&_&_&_&F&G&L&A&R&J&B&K).
 unfold rs_dir,wbd_l2. rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ G
   (tap_bit _ _ H _ _ _ (width_of _ _ _ A)) (tap_bit _ _ H _ _ _ L))),
   (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ A
   (tap_bit _ _ H _ _ _ (width_of _ _ _ J)) (tap_bit _ _ H _ _ _ R))),
   (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ J
   (tap_bit _ _ H _ _ _ K) (tap_bit _ _ H _ _ _ B))),X,Y,Z.
 exact (ReadRoute.bit_value _ _ _ _ (Stq.neg _ _ H
   (let b:=l (path i) in Stq.Pin (id b) (ReadZero.page b) (idx b)) _ _ (inv i I)
   (tap_bit _ _ H _ _ _ F))).
Qed.
End PipelineEpochDir.
