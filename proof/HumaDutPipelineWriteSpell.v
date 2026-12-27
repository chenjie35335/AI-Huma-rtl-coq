From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExLoadResponse.
From Huma Require Import HumaDutCapture.
From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutPipelineWriteCache.
Import PipelineWriteCache.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.
From Huma Require Import HumaDutPipelineWriteBits.
Import PipelineWriteBits.
From Huma Require Import HumaDutPipelineWriteValid.
Import PipelineWriteValid.
From Huma Require Import HumaDutPipelineWriteAgain.
From Huma Require Import HumaDutPipelineWriteInput HumaDutPipelineWriteFeedback HumaDutPipelineWriteHold.
Import PipelineWriteFeedback.
From Huma Require Import HumaDutPipelineWritePower.

From Huma Require Import HumaDutPipelineWriteSilent.
From Huma Require Import HumaDutPipelineWriteHandoff.
Import PipelineWriteHandoff.
Module PipelineWriteSpell.
Lemma saved_prior init env s j i q:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> delayed (fst(s(S j))) i q ->
 (0<j)%nat /\ MatchDecodeBus.powered (env j)=true /\ kept (fst(s j)) i q.
Proof.
 intros L I [C P].
 destruct (PipelineWriteHold.verify _ I) as (F&_&_&_&_&_&_&_&_&_&A&_&B&G).
 destruct (PipelineWriteInput.queued _ _ _ _ _ _ L I F C) as [J [X W]].
 split;[exact J|]. split;[exact X|]. destruct (PipelineWriteInput.current _ _ _ _ (DutEdge.previous _ _ _ _ L) X) as [e [O [R T]]].
 pose proof (PipelineWriteHold.step _ _ _ O R T I W) as V.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose proof (Capture.capture _ _ _ H U _ _ _ G) as M.
 change (word (fst(s(S j))) (id (saved i))=word (fst(s j)) (id (PipelineWriteHold.save (PipelineWriteHold.wires i)))) in M.
 destruct (checked _ I) as (_&_&_&_&_&_&D&E&_).
 rewrite M,(ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) B
  (tap7 _ _ _ _ H I A) (PhysicalPc.get _ _ H _ _ _ _ E) (PhysicalPc.get _ _ H _ _ _ _ D)) in P.
 unfold start in V. destruct (nthBit (fst(s j)) (id rise) i) eqn:Z.
 - right. destruct (PipelineWriteAgain.repark _ _ _ H I Z) as [Y K].
   split;[exact (conj Y P)|].
   exact (proj2 (PipelineWriteSilent.rejected _ _ _ H I
     (PipelineWriteValid.exposed _ _ _ _ H I (proj1 (PipelineWriteAgain.verify _ I)) Z))).
 - left. destruct V as [V|V];[discriminate V|exact (conj V P)].
Qed.
Definition born (env:nat->State) (s:nat->IFF) i q k:=(1<k)%nat /\ MatchDecodeBus.powered (env (Nat.pred k))=true /\
 fresh (fst(s(Nat.pred k))) (fst(s k)) i q.
Definition blocked (env:nat->State) (s:nat->IFF) i q k p:=born env s i q k /\
 flag (fst(s k)) (id (hit i))=false /\ (k<p)%nat /\
 (forall t,(k<=t<p)%nat -> kept (fst(s t)) i q /\ MatchDecodeBus.powered (env (Nat.pred t))=true).
Lemma backward init env s j i q:
 DutTrace.legal init env s j -> (14<=i<18)%nat -> (0<j)%nat ->
 kept (fst(s j)) i q -> exists k,blocked env s i q k (S j).
Proof.
 induction j as [|j IH];[lia|]. intros L I J C.
 assert (A:(0<j)%nat /\ MatchDecodeBus.powered (env j)=true /\
  ((fresh (fst(s j)) (fst(s(S j))) i q /\ flag (fst(s(S j))) (id (hit i))=false) \/ kept (fst(s j)) i q)).
 { destruct C as [C|[X Y]].
   - destruct (saved_prior _ _ _ _ _ _ L I C) as (T&V&F). exact (conj T (conj V (or_intror F))).
   - destruct (source _ _ _ _ _ _ L I X) as [T F].
     split;[exact T|]. split;[exact (PipelineWritePower.slot _ _ _ _ _ L I (proj1 X))|].
     destruct F as [F|[_ F]];[left;exact (conj F Y)|right;exact F]. }
 destruct A as [T [P [[E G]|F]]].
 - exists (S j). split;[split;[lia|exact (conj P E)]|]. split;[exact G|]. split;[lia|].
   intros t U. replace t with (S j) by lia. exact (conj C P).
 - destruct (IH (DutEdge.previous _ _ _ _ L) I T F) as (k&B&D&R&W).
   exists k. split;[exact B|]. split;[exact D|]. split;[lia|].
   intros t U. destruct (Nat.eq_dec t (S j)) as [->|N];[exact (conj C P)|apply W;lia].
Qed.
Lemma cell init env s j i q:
 DutTrace.legal init env s j -> (14<=i<18)%nat -> (0<j)%nat ->
 current (fst(s j)) i q ->
 born env s i q j \/ (waiting (fst(s j)) i=false /\ exists k,blocked env s i q k j).
Proof.
 destruct j as [|j];[lia|]. intros L I J C.
 destruct (source _ _ _ _ _ _ L I C) as [T [B|[V F]]].
 - left. split;[lia|]. exact (conj (PipelineWritePower.slot _ _ _ _ _ L I (proj1 C)) B).
 - right. exact (conj V (backward _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I T F)).
Qed.
End PipelineWriteSpell.
