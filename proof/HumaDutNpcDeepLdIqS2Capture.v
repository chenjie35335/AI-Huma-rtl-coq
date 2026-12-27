From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.

From Huma Require Import HumaDutPipelineWritePort.
Import PipelineWritePort.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.
From Huma Require Import HumaDutTrace HumaDutEdge HumaDutCapture HumaDutRobFlags
 HumaDutPipelineWriteCache.
Import HumaNative.

From Huma Require Import HumaDutPipelineWriteOwn.
Import PipelineWriteCache.

From Huma Require Import HumaDutNpcDeepLdIqS2Address.
Module NpcDeepLdIqS2Capture.
Import NpcDeepLdIqS2Address PipelineWriteOwn.
Lemma requested init env s j i q:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> packet (word (fst(s(S j))) (id (slot i))) q ->
 queued (fst(s(S j))) i=request (fst(s j)) i /\ packet (word (fst(s j)) (id (next (row i)))) q.
Proof.
 intros L I X. destruct (checked _ I) as (C&D&P&N&_).
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose proof (Capture.capture _ _ _ H U _ _ _ C) as E.
 change (word (fst(s(S j))) (id (slot i))=word (fst(s j)) (id (data (row i)))) in E.
 pose proof (RobFlags.bit_at _ _ H _ P) as W.
 rewrite E,(ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ 2147483648 _ ltac:(lia) D W
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ N))) in X.
 destruct (pick (fst(s j)) 1 (pf i)=?1) eqn:F.
 { exfalso. destruct X as [T _]. vm_compute in T;discriminate. }
 split;[|exact X].
 destruct (verified _ I) as (_&_&_&_&_&M&T&_&_&A&_).
 transitivity (word (fst(s j)) (id (nextA (wires i)))).
 - exact (Capture.capture _ _ _ H U _ _ _ A).
 - assert (Q:atwidth refill 26) by (vm_compute;repeat constructor;discriminate).
   pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ Q)) as V.
   assert (Y: Select.good d (fst(s j)) 32 (join 32 6 (op refill) (RV.lit 6 0))
     (parts (word (fst(s j)) (id refill)) 0 26 6)).
   { split;[exact (ArbBus.range _ _ 26 6 ltac:(lia) ltac:(lia))|].
     exact (join_value d _ 26 6 (op refill) (RV.lit 6 0) _ 0 ltac:(lia) ltac:(lia) V eq_refl). }
   rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) T W Y
     (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ M))). reflexivity.
Qed.
Lemma owned d st i q:observed d st -> (14<=i<18)%nat -> packet (word st (id (next (row i)))) q ->
 flag st (id (gate (row i)))=true -> request st i=word st (id (pa (wires i))).
Proof.
 intros H I X G. rewrite (request_data _ _ _ H I),G.
 assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;try reflexivity.
 assert (T:atwidth owner 1 /\ atwidth tag 4 /\ atwidth (L 177401 809 568) 32 /\
   drives (incoming (wires 17)) 32 (VExprCond (op owner) (node 177401) (op (pa (wires 17)))) /\
   drives (L 177405 809 566) 32 (VExprCond (op owner) prefix (ArbBus.expr (pla 17))))
 by (vm_compute;repeat constructor;discriminate).
 destruct T as (C&D&E&A&K).
 destruct (checked _ I) as (_&_&_&B&R&_&_&_&F&_&_&_&V).
 pose proof (tap_bit _ _ H _ _ _ C) as Y.
 rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) A Y
   (PhysicalPc.get _ _ H _ _ _ _ E) (PhysicalPc.get _ _ H _ _ _ _ (proj1 (verified _ I)))).
 rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) B (tap_bit _ _ H _ _ _ (width_of _ _ _ F))
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ K)) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ R))),G in X.
 destruct (PhysicalPc.get _ _ H _ _ _ _ D) as [J Z].
 assert (P: Select.good d st 32 prefix (parts 134217728 (word st (id tag)) 28 4)).
 { split;[exact (ArbBus.range _ _ 28 4 ltac:(lia) ltac:(lia))|].
   exact (join_value d st 28 4 (RV.lit 28 134217728) (op tag) 134217728 (word st (id tag)) ltac:(lia) ltac:(lia) eq_refl Z). }
 rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) K Y P (ArbBus.evaluate _ _ _ H V)) in X.
 destruct (flag st (id owner));[|reflexivity]. destruct X as [X _]. rewrite (forced _ J) in X. discriminate X.
Qed.
End NpcDeepLdIqS2Capture.
