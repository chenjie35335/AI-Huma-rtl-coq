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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutArbBus HumaDutExLoadMux.

From Huma Require Import HumaDutRobFlags.
From Huma Require Import HumaDutRobDoneGrant HumaDutReclaim.

From Huma Require Import HumaDutPipelineRpPins HumaDutPipelineRpMux HumaDutPipelineRpFlops
 HumaDutMatchDecodeBus.
Module PipelineRpNext.
Import PipelineRpPins PipelineRpFlops.
Definition carry i:=let t0:=t (resident_id O) 4 (Z.of_nat i) in
 proper 1 t0 /\ atwidth (empty i) 1 /\ atwidth (consumed i) 1 /\
 drives (alive i) 1 (not5 (op (empty i))) /\
 drives (keep_slot i) 1 (not5 (op (consumed i))) /\
 drives (freezer i) 1 (la (tap_expr 1 t0) (op (keep_slot i))) /\
 drives (kept i) 1 (la (op (freezer i)) (op (alive i))).
Lemma cert i:(i<4)%nat -> carry i.
Proof. intro I. do 4 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma carried d st i: observed d st -> (i<4)%nat -> keep st i=true ->
 resident st i /\ flag st (id (consumed i))=false /\ flag st (id (empty i))=false.
Proof.
 intros H I. destruct (cert i I) as (T&A&B&C&D&F&G).
 pose proof (RobGrant.logical_not _ _ H _ _ _ _ _ C (tap_bit _ _ H _ _ _ A)) as Y.
 pose proof (RobGrant.logical_not _ _ H _ _ _ _ _ D (tap_bit _ _ H _ _ _ B)) as X.
 pose proof (logical _ _ H _ _ _ _ _ F (RobFlags.bit_at _ _ H _ T) X) as W.
 unfold keep. rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ G W Y)).
 rewrite !andb_true_iff,!negb_true_iff,Z.eqb_eq. unfold resident.
 intros [[V U] Z]. exact (conj V (conj U Z)).
Qed.
Lemma piece d st f i:observed d st -> (i<4)%nat -> ArbBus.valid (four f) ->
 Z.testbit (ArbBus.val st (four f)) (Z.of_nat i)=flag st (id (f i)).
Proof.
 intros H I B. rewrite <-Reclaim.extract by lia.
 assert (Y:ArbBus.field (four f) (Z.of_nat i) 1=Some (Some (ExLoadMux.direct (f i) 1)))
   by (do 4 (destruct i;[reflexivity|]);lia).
 pose proof (ArbBus.slice d st (four f) (Z.of_nat i) 1 _ H B ltac:(lia) ltac:(lia) ltac:(change (Z.of_nat i+1<=4);lia) Y) as E.
 change ((StqWrite.cut (ArbBus.val st (four f)) (Z.of_nat i) 1=?1)=flag st (id (f i))).
 rewrite E. reflexivity.
Qed.
Lemma edge init env s k i:DutTrace.legal init env s (S k) -> (i<4)%nat -> resident (fst(s(S k))) i ->
 MatchDecodeBus.powered (env k)=true /\ (keep (fst(s k)) i=true \/ take (fst(s k)) i=true).
Proof.
 intros L I T. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct vi as (_&_&_&A&B). unfold resident,StqWrite.cut in T. apply Z.eqb_eq in T.
 rewrite Reclaim.extract, (next _ _ _ _ L) in T by lia.
 destruct (MatchDecodeBus.powered _) eqn:R;[split;[reflexivity|]|rewrite Z.bits_0 in T;discriminate].
 rewrite Z.mod_pow2_bits_low,Z.lor_spec, (piece _ _ _ i H I A),(piece _ _ _ i H I B) in T by lia.
 exact (proj1 (orb_true_iff _ _) T).
Qed.
Lemma source init env s k i:DutTrace.legal init env s (S k) -> (i<4)%nat -> resident (fst(s(S k))) i ->
 let st:=fst(s k) in let a:=posn (fst(s(S k))) i in
 (resident st i /\ flag st (id (consumed i))=false /\ flag st (id (empty i))=false /\ a=posn st i) \/
 (exists j,(j<4)%nat /\ slot st i j /\ accept st j /\ a=addr st j).
Proof.
 intros L I T st a. unfold a. rewrite (address _ _ _ _ _ L I). fold st.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (take st i) eqn:Y.
 - right. exact (PipelineRpMux.decision _ _ i H I Y).
 - destruct (proj2 (edge _ _ _ _ _ L I T)) as [Z|Z];[|fold st in Z;congruence].
   destruct (carried _ _ _ H I Z) as [U [V W]]. left;auto.
Qed.
End PipelineRpNext.
