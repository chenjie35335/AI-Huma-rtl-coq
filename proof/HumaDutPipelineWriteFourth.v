From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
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

From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.
From Huma Require Import HumaDutCapture.
From Huma Require Import HumaDutRobFlags.

From Huma Require Import HumaDutPipelineWriteCache HumaDutPipelineWritePort.
Import PipelineWriteCache PipelineWritePort.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.

From Huma Require Import HumaDutPipelineWriteOwn.
Module PipelineWriteFourth.
Import PipelineWriteOwn.
Lemma packet_owner d st:
 observed d st -> flag st 177400=true ->
 bitSlice (word st 177405) 31 32=1.
Proof.
 intros H U. destruct (checked 17%nat ltac:(lia)) as (_&_&_&_&_&_&_&_&_&_&_&_&V).
 pose proof (ArbBus.evaluate _ _ _ H V) as W.
 assert (T:atwidth owner 1 /\ atwidth tag 4 /\
   drives (L 177403 809 565) 1 (VExprCond (op owner) (RV.lit 1 1) (op (send (row 17)))) /\
   drives (L 177405 809 566) 32 (VExprCond (op owner) prefix (ArbBus.expr (pla 17))))
 by (vm_compute;repeat constructor;discriminate).
 destruct T as (C&D&G&K).
 pose proof (tap_bit _ _ H _ _ _ C) as Y.
 destruct (PhysicalPc.get _ _ H _ _ _ _ D) as [J Z].
 assert (P: Select.good d st 32 prefix (parts 134217728 (word st (id tag)) 28 4)).
 { split;[exact (ArbBus.range _ _ 28 4 ltac:(lia) ltac:(lia))|].
   exact (join_value d st 28 4 (RV.lit 28 134217728) (op tag) 134217728 (word st (id tag)) ltac:(lia) ltac:(lia) eq_refl Z). }
 pose proof (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) K Y P W) as X.
 change (flag st (id owner)=true) in U. rewrite U in X.
 change (word st 177405=parts 134217728 (word st (id tag)) 28 4) in X.
 rewrite X. exact (forced _ J).
Qed.
Lemma actual init env s j i q:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 packet (word (fst(s(S j))) (id (slot i))) q ->
 flag (fst(s j)) (id (gate (row i)))=true -> i=17%nat -> flag (fst(s j)) 177400=false.
Proof.
 intros L I P T ->. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (checked _ I) as (FF&X&Y&B&C&D&E&G&F&_).
 pose proof (Capture.capture _ _ _ H U _ _ _ FF) as Q.
 change (word (fst(s(S j))) (id (slot 17))=word (fst(s j)) (id (data (row 17)))) in Q.
 rewrite Q,(ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ 2147483648 _ ltac:(lia) X
   (RobFlags.bit_at _ _ H _ Y) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ B))) in P.
 destruct (pick (fst(s j)) 1 (pf 17)=?1).
 { exfalso. assert (D0:~packet 2147483648 q) by (intros [Z _];vm_compute in Z;discriminate). exact (D0 P). }
 assert (A:atwidth (ReadZero.L 177405 809 566) 32) by (vm_compute;repeat constructor;discriminate).
 rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) B
   (tap_bit _ _ H _ _ _ (width_of _ _ _ F)) (PhysicalPc.get _ _ H _ _ _ _ A)
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ C))),T in P.
 destruct (flag (fst(s j)) 177400) eqn:O;[|reflexivity].
 pose proof (proj1 P) as R. change (bitSlice (word (fst(s j)) 177405) 31 32=0) in R.
 rewrite (packet_owner _ _ H O) in R. discriminate R.
Qed.
End PipelineWriteFourth.
