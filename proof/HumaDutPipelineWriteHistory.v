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
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutPc.
Import Bus ReadZero.

From Huma Require Import HumaDutExLoadResponse.
From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutPipelineWriteDcl.

From Huma Require Import HumaDutPipelineWritePort.
Import PipelineWritePort.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.
From Huma Require Import HumaDutPipelineWriteBits.
Import PipelineWriteBits.
From Huma Require Import HumaDutPipelineWriteValid.
Import PipelineWriteValid.
From Huma Require Import HumaDutPipelineWriteAgain.
From Huma Require Import HumaDutPipelineWriteInput HumaDutPipelineWriteFeedback HumaDutPipelineWriteHold.
Import PipelineWriteFeedback.
Module PipelineWriteHistory.
Definition stored st i q:=delayed st i q \/ rejected st i q.
Lemma saved_prior init env s j i q:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> delayed (fst(s(S j))) i q ->
 (0<j)%nat /\ stored (fst(s j)) i q.
Proof.
 intros L I [C P].
 destruct (PipelineWriteHold.verify _ I) as (F&_&_&_&_&_&_&_&_&_&A&_&B&G).
 destruct (PipelineWriteInput.queued _ _ _ _ _ _ L I F C) as [J [X W]].
 split;[exact J|]. destruct (PipelineWriteInput.current _ _ _ _ (DutEdge.previous _ _ _ _ L) X) as [e [O [R T]]].
 pose proof (PipelineWriteHold.step _ _ _ O R T I W) as V.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose proof (Capture.capture _ _ _ H U _ _ _ G) as M.
 change (word (fst(s(S j))) (id (saved i))=word (fst(s j)) (id (PipelineWriteHold.save (PipelineWriteHold.wires i)))) in M.
 destruct (checked _ I) as (_&_&_&_&_&_&D&E&_).
 rewrite M,(ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) B
  (tap7 _ _ _ _ H I A) (PhysicalPc.get _ _ H _ _ _ _ E) (PhysicalPc.get _ _ H _ _ _ _ D)) in P.
 unfold start in V. destruct (nthBit (fst(s j)) (id rise) i) eqn:Z.
 - right. destruct (PipelineWriteAgain.repark _ _ _ H I Z) as [Y K].
   exact (conj K (conj Y P)).
 - left. destruct V as [V|V];[discriminate V|exact (conj V P)].
Qed.
Definition trail (s:nat->IFF) i q k j:=
 (1<k<=j)%nat /\ launch (fst(s (Nat.pred k))) (fst(s k)) i q /\ (forall t,(k<=t<j)%nat -> stored (fst(s t)) i q).
Lemma back init env s j i q:
 DutTrace.legal init env s j -> (14<=i<18)%nat -> (0<j)%nat ->
 current (fst(s j)) i q \/ delayed (fst(s j)) i q ->
 exists k,trail s i q k j.
Proof.
 induction j as [|j IH];[lia|].
 intros L I T C.
 assert (P: (0<j)%nat /\ (launch (fst(s j)) (fst(s(S j))) i q \/ stored (fst(s j)) i q)).
 { destruct C as [X|Y].
   - exact (prior _ _ _ _ _ _ L I X).
   - destruct (saved_prior _ _ _ _ _ _ L I Y) as [A B]. exact (conj A (or_intror B)). }
 destruct P as [J [A|B]].
 - exists (S j). split;[lia|]. split;[exact A|intros;lia].
 - assert (K:current (fst(s j)) i q \/ delayed (fst(s j)) i q)
    by (destruct B as [A|[_ A]];auto).
   destruct (IH (DutEdge.previous _ _ _ _ L) I J K) as (k&N&Q&W).
   exists k. split;[lia|]. split;[exact Q|].
   intros t Z. destruct (Nat.eq_dec t j) as [->|E];[exact B|apply W;lia].
Qed.
Theorem origin init env s j i q:
 DutTrace.legal init env s j -> (14<=i<18)%nat -> (0<j)%nat ->
 PipelineWriteDcl.returned (fst(s j)) q i -> exists k,trail s i q k j.
Proof.
 intros L I J X. apply (back _ _ _ _ _ _ L I J). left.
 destruct j as [|j];[lia|].
 destruct (PipelineWritePort.previous _ _ _ _ _ _ L I X) as [A B].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 exact (conj (PipelineWriteAgain.active _ _ _ H I A) B).
Qed.
End PipelineWriteHistory.
