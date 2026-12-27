From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutPipelineWriteValid.
Import PipelineWriteValid.

From Huma Require Import HumaDutPipelineWriteFourth.

From Huma Require Import HumaDutPipelineRetryEntry.

From Huma Require Import HumaDutPipelineRetryEntry.

From Huma Require Import HumaDutPipelineRetryWho HumaDutPipelineRetryDescent
 HumaDutPipelineRetryBank HumaDutPipelineRetryLower HumaDutPipelineRetryLatch
 HumaDutPipelineWriteValid HumaDutPipelineRetryPins.
Import PipelineRetryEntry.

Module PipelineWriteStep.
Definition held (s:nat->IFF) u j:=forall b i,(u<=b<=j)%nat -> (14<=i<18)%nat ->
 fresh (fst(s b)) i=true -> i=17%nat /\ flag (fst(s b)) 177400=true.
Definition stall (s:nat->IFF) j i:=
 PipelineRetryWho.hazard (fst(s j)) (fst(s(S j))) i \/
 (i=17%nat /\ (flag (fst(s j)) 177400=true \/ flag (fst(s(Nat.pred j))) 177400=true)).
Lemma edge init env s j u i:DutTrace.legal init env s (S j) -> (u<j)%nat ->
 (14<=i<18)%nat -> held s u j -> pending (fst(s(S j))) i=true ->
 exists l,(14<=l<=i)%nat /\ pending (fst(s j)) l=true /\ ((l<i)%nat \/ stall s j i).
Proof.
 intros L J I H W. destruct (fresh (fst(s j)) i) eqn:F.
 { destruct (H j i ltac:(lia) I F) as [E T].
   destruct (waiting (fst(s(S j))) i) eqn:V.
   - exists i. split;[lia|]. split;[exact (PipelineRetryWho.pending_before _ _ _ _ _ L I V)|].
     right;right. exact (conj E (or_introl T)).
   - unfold pending in W. rewrite V in W. cbn [orb] in W.
     destruct (Frame.at_edge _ _ _ _ L) as [d D].
     destruct (PipelineRetryWho.packet _ _ _ D I W) as [q Q].
     rewrite (PipelineWriteFourth.actual _ _ _ _ _ _ L I Q F E) in T. discriminate. }
 destruct (waiting (fst(s(S j))) i) eqn:V.
 { destruct j as [|j];[lia|].
   destruct (PipelineRetryDescent.waiting_due _ _ _ _ _ L I F V) as [[B X] _].
   destruct (H j i ltac:(lia) I B) as [D E].
   exists i. split;[lia|]. exact (conj X (or_intror (or_intror (conj D (or_intror E))))). }
 unfold pending in W. rewrite V in W. cbn [orb] in W.
 destruct (PipelineRetryLatch.conflict _ _ _ _ _ L I W) as [R G].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d D].
 destruct (PipelineRetryLower.cause _ _ D _ I F R G) as [X [Y|[n [M [A [_ [_ B]]]]]]].
 - exists i. split;[lia|]. split;[exact (PipelineRetryLower.actual _ _ D _ I X)|].
   right;left. exact (conj (conj X (conj Y W)) (PipelineRetryBank.matching _ _ D i I Y)).
 - exists (PipelineRetryPins.other i n). split;[lia|]. split;[exact (PipelineRetryLower.actual _ _ D (PipelineRetryPins.other i n) ltac:(lia) B)|left;lia].
Qed.
Definition stalled s u j i b:=(u<b<j)%nat /\ exists l,(14<=l<=i)%nat /\ stall s b l.
Theorem count init env s u j i:DutTrace.legal init env s j -> (u<j)%nat ->
 (14<=i<18)%nat -> (forall b,(u<b<j)%nat -> held s u b) -> pending (fst(s j)) i=true ->
 exists xs,NoDup xs /\ (j+13<=u+i+List.length xs)%nat /\
 (forall b,In b xs -> stalled s u j i b).
Proof.
 revert i. induction j as [|j IH];[lia|]. intros i L T I H X.
 destruct (Nat.eq_dec u j) as [E|E].
 { exists []. split;[constructor|]. split;[cbn;lia|intros b A;contradiction]. }
 destruct (edge _ _ _ _ u i L ltac:(lia) I (H j ltac:(lia)) X) as (l&O&P&A).
 destruct (IH l (DutEdge.previous _ _ _ _ L) ltac:(lia) ltac:(lia)
   ltac:(intros;apply H;lia) P) as (xs&D&R&V).
 assert (W:forall b,In b xs -> stalled s u (S j) i b).
 { intros b B. destruct (V b B) as (G&n&U&C). split;[lia|]. exists n. split;[lia|exact C]. }
 destruct A as [A|A].
 - exists xs. split;[exact D|]. split;[lia|exact W].
 - exists (j::xs). split.
   + constructor;[intro B;pose proof (proj1 (V _ B));lia|exact D].
   + split;[cbn [List.length];lia|]. intros b [<-|B];[|exact (W b B)].
     split;[lia|]. exists i;split;[lia|exact A].
Qed.
End PipelineWriteStep.
