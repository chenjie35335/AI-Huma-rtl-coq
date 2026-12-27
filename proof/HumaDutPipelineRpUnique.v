From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutRetire.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutRobFlags.

From Huma Require Import HumaDutPipelineRpPins HumaDutPipelineRpFlops HumaDutPipelineRpNext
 HumaDutPipelineL1Unique HumaDutNpcDeepLifeWait HumaDutNpcDeepLdIqRpSelect HumaDutLdOwnerRead.
Module PipelineRpUnique.
Import PipelineRpPins PipelineRpFlops PipelineRpNext.
Definition admits i:=nth i [(L 95850 504 492);(L 95854 512 96);(L 95858 521 637);(L 95862 528 127)] (L 0 0 0).
Definition permits i:=nth i [(L 95819 57 161);(L 95825 57 162);(L 95832 57 163);(L 95838 57 164)] (L 0 0 0).
Definition fired i:=nth i [(L 95852 508 464);(L 95856 518 143);(L 95860 524 538);(L 95864 535 471)] (L 0 0 0).
Definition valid i:=atwidth (admits i) 1 /\ atwidth (permits i) 1 /\
 drives (consumed i) 1 (la (tap_expr 1 (t (resident_id O) 4 (Z.of_nat i))) (op (admits i))) /\
 drives (fired i) 1 (la (op (consumed i)) (op (permits i))) /\ id (fired i)=95852+4*Z.of_nat i.
Lemma cert i:(i<4)%nat -> valid i.
Proof. intro I. do 4 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma replay d st i:observed d st -> (i<4)%nat -> PipelineL1Unique.replay st i ->
 resident st i /\ flag st (id (consumed i))=true /\ flag st (id (permits i))=true.
Proof.
 intros H I. destruct (cert _ I) as (A&B&C&D&E). destruct (PipelineRpNext.cert _ I) as [T _].
 pose proof (logical _ _ H _ _ _ _ _ C (RobFlags.bit_at _ _ H _ T) (tap_bit _ _ H _ _ _ A)) as U.
 pose proof (logical _ _ H _ _ _ _ _ D (tap_bit _ _ H _ _ _ (width_of _ _ _ C)) (tap_bit _ _ H _ _ _ B)) as V.
 unfold PipelineL1Unique.replay. rewrite <-E,(ReadRoute.bit_value _ _ _ _ V),andb_true_iff.
 intros [X Y]. split;[|auto]. rewrite (ReadRoute.bit_value _ _ _ _ U),andb_true_iff,Z.eqb_eq in X. exact (proj1 X).
Qed.
Definition separate st := forall i l,(i<4)%nat -> (l<4)%nat ->
 resident st i -> resident st l -> posn st i=posn st l -> i=l.
Definition waiting st:=forall i,(i<4)%nat -> resident st i -> flag st (id (consumed i))=false ->
 flag st (id (empty i))=false -> word st (LdOwnerRead.ff (posn st i) 24)<>5.
Lemma step init env s k:DutTrace.legal init env s (S k) -> waiting (fst(s k)) ->
 separate (fst(s k)) -> separate (fst(s(S k))).
Proof.
 intros L Y D i l I J A B Eq.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (source _ _ _ _ i L I A) as [(U&V&W&Z)|(a&U&V&W&Z)];
 destruct (source _ _ _ _ l L J B) as [(R&X&G&T)|(b&R&X&G&T)];rewrite Z,T in Eq.
 - exact (D i l I J U R Eq).
 - exfalso. apply (Y i I U V W). rewrite Eq. exact (proj2 (NpcDeepLdIqRpSelect.ready _ _ H b R G)).
 - exfalso. apply (Y l J R X G). rewrite <- Eq. exact (proj2 (NpcDeepLdIqRpSelect.ready _ _ H a U W)).
 - pose proof (NpcDeepLdIqRpSelect.distinct _ _ H a b U R W G Eq) as E. subst b.
   exact (PipelineRpPins.unique _ _ _ _ V X).
Qed.
Theorem distinct init env s k:DutTrace.legal init env s k -> (0<k)%nat ->
 (forall j,(0<j<k)%nat -> waiting (fst(s j))) -> PipelineL1Unique.distinct (fst(s k)).
Proof.
 intros L K W.
 assert (A:separate (fst(s k))).
 { induction k as [|[|k] IH];[lia| |].
   - intros i l I J B. pose proof (proj1 (edge _ _ _ _ i L I B)) as T.
     pose proof (NpcDeepLifeWait.power _ _ _ _ (DutEdge.previous _ _ _ _ L) T) as P.
     destruct L as (a1&a2&a3&a4&_&_&_&_&_&Z&_). discriminate (Retire.unique _ _ _ _ _ P Z).
   - apply (step _ _ _ _ L (W (S k) ltac:(lia))). apply IH;[exact (DutEdge.previous _ _ _ _ L)|lia|intros;apply W;lia]. }
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 intros i l I J Ne X Y Eq. exact (Ne (A i l I J (proj1 (replay _ _ _ H I X)) (proj1 (replay _ _ _ H J Y)) Eq)).
Qed.
End PipelineRpUnique.
