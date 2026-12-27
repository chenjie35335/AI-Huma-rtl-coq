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

Import Bus ReadZero.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutPipelineRpPins HumaDutPipelineRpMux HumaDutPipelineRpFlops
 HumaDutMatchDecodeBus.
From Huma Require Import HumaDutPipelineRpNext HumaDutPipelineRpUnique HumaDutNpcDeepLdIqRpSelect.
Module PipelineRpCollision.
Import PipelineRpPins PipelineRpFlops PipelineRpNext PipelineRpUnique.
Definition collision st :=
 exists i l,(i<4 /\ l<4)%nat /\ keep st i=true /\ take st l=true /\
 posn st i=word st (id (next_addr l)).
Section Replay.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let st:=fst(s k).
Let aft:=fst(s(S k)).
Hypothesis L:DutTrace.legal init env s (S k).
Lemma live i:(i<4)%nat -> (resident aft i <->
 MatchDecodeBus.powered (env k)=true /\ (keep st i=true \/ take st i=true)).
Proof.
 intro I. split;[exact (edge _ _ _ _ _ L I)|].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct vi as (_&_&_&A&B). intros [P X]. unfold resident,StqWrite.cut,aft. apply Z.eqb_eq.
 rewrite Reclaim.extract,(next _ _ _ _ L),P by lia.
 rewrite Z.mod_pow2_bits_low,Z.lor_spec,(piece _ _ _ i H I A),(piece _ _ _ i H I B) by lia.
 apply orb_true_iff. exact X.
Qed.
Lemma free i : (i<4)%nat -> take st i=true -> keep st i=false.
Proof.
 intros I T. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (PipelineRpMux.decision _ _ i H I T) as (a&_&[A _]&_).
 exact (proj1 (negb_true_iff _) A).
Qed.
Theorem step : separate st ->
 (separate aft <-> (MatchDecodeBus.powered (env k)=true -> ~collision st)).
Proof.
 intro S0. split.
 - intros D P (i&l&[I J]&K&T&A).
   pose proof (free _ J T) as B.
   assert (N:take st i=false) by (destruct (take st i) eqn:E;[rewrite (free _ I E) in K;discriminate|reflexivity]).
   assert (E:i=l).
   { refine (D i l I J (proj2 (live _ I) (conj P (or_introl K))) (proj2 (live _ J) (conj P (or_intror T))) _).
     unfold aft. rewrite (address _ _ _ _ _ L I),(address _ _ _ _ _ L J). fold st. now rewrite N,T. }
   subst l. congruence.
 - intros C i l I J A B Eq.
   destruct (proj1 (live i I) A) as [P X]. destruct (proj1 (live l J) B) as [_ Y].
   unfold aft in Eq. rewrite (address _ _ _ _ _ L I),(address _ _ _ _ _ L J) in Eq. cbv zeta in Eq. fold st in Eq.
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   destruct (take st i) eqn:T,(take st l) eqn:U.
   + destruct (PipelineRpMux.decision _ _ i H I T) as (a&V&W&F&E).
     destruct (PipelineRpMux.decision _ _ l H J U) as (b&R&M&G&Z).
     assert (a=b) by (apply (NpcDeepLdIqRpSelect.distinct _ _ H a b V R F G);exact (eq_trans (eq_sym E) (eq_trans Eq Z))).
     subst b. exact (PipelineRpPins.unique _ _ _ _ W M).
   + exfalso. apply (C P). exists l,i. intuition congruence.
   + exfalso. apply (C P). exists i,l. intuition congruence.
   + apply (S0 i l I J);[exact (proj1 (carried _ _ i H I ltac:(intuition discriminate)))|exact (proj1 (carried _ _ l H J ltac:(intuition discriminate)))|exact Eq].
Qed.
End Replay.
End PipelineRpCollision.
