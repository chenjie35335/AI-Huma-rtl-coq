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

From Huma Require Import HumaDutMatchPipeEdge.

From Huma Require Import HumaDutStqFastTypeQBTime .

From Huma Require Import HumaDutStqFastTypeQBValid.
From Huma Require Import HumaDutStqFastTypeQBAlive HumaDutStqFastTypeQBFireRoute.
From Huma Require Import HumaDutStqFastTypeQBPipeDecode.

From Huma Require Import HumaDutStqFastTypeQBLaneOrder HumaDutStqFastTypeQBOrigin.
From Huma Require Import HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQBTagReplay HumaDutStqFastTypeQBCode
 HumaDutStqFastTypeQBDerived HumaDutStqFastTypeQBSlots HumaDutStqFastTypeQBSelection.
Module CsrPathIqOnce.
Import StqFastTypeQBOrigin StqFastTypeQBFireRoute StqFastTypeQBValid MatchPipeEdge
 StqFastTypeQBLaneOrder.
Lemma oldest env s t u r v:
 (t<=u)%nat -> decode_time env s t=Some r -> decode_time env s u=Some v -> (r<=v)%nat.
Proof.
 intro H. induction H as [|u H IH];intros A B.
 - rewrite A in B. inversion B. lia.
 - destruct (Nat.lt_ge_cases v u).
   + exact (IH A (proj2 (decoded_before _ _ _ _ B H0))).
   + pose proof (StqFastTypeQBTime.decode_bound _ _ _ _ A). lia.
Qed.
Lemma once init env s t u b r :
 DutTrace.legal init env s u -> (t<u)%nat -> (b<8)%nat ->
 decode_time env s t=Some r -> decode_time env s u=Some r ->
 sent (fst(s t)) b=true -> valid (fst(s u)) b=true -> False.
Proof.
 induction u as [|u IH];intros L J I A B X V;[lia|].
 pose proof (StqFastTypeQBTime.decode_bound _ _ _ _ A) as R.
 destruct (decoded_before _ _ _ _ B ltac:(lia)) as [D W].
 destruct (StqFastTypeQBAlive.prior _ _ _ _ _ L I V) as (P&F&M&_).
 rewrite (StqFastTypeQBPipeDecode.advance _ _ _ _ _ L I P F M),D,andb_true_iff in V.
 destruct (Nat.eq_dec t u) as [->|N].
 - rewrite X in V. discriminate (proj2 V).
 - exact (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) I A W X (proj1 V)).
Qed.
Lemma unique init env s q r b t u i k :
 DutTrace.legal init env s q -> (0<t /\ t<=u /\ u<q)%nat -> (i<8)%nat -> 0<k<32 ->
 StqFastTypeQBDerived.resolved s q r b k -> decode_time env s t=Some r ->
 sent (fst(s t)) b=true -> sent (fst(s u)) i=true ->
 StqFastTypeQBTagReplay.dec (fst(s u)) i=k -> t=u /\ b=i.
Proof.
 intros L J I K (_&_&D&O) A T X E.
 destruct u as [|u];[lia|]. pose proof (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia)) as Lu.
 assert (V:valid (fst(s(S u))) i=true)
   by exact (proj1 (proj1 (andb_true_iff _ _) (proj1 (proj1 (andb_true_iff _ _) X)))).
 destruct (decode_source _ _ _ _ _ Lu I V) as (v&B&U&_).
 rewrite (proj1 (StqFastTypeQBTagReplay.pipeline _ _ _ _ _ Lu I)),B in E.
 pose proof (WbRobRetained.prefix _ _ _ _ v L ltac:(lia)) as Lv.
 destruct (Frame.at_edge _ _ _ _ Lv) as [d H].
 pose proof (proj2 (StqFastTypeQBCode.identifies H i k I K) E) as Tag.
 assert (v=r).
 { pose proof (oldest env s t (S u) r v ltac:(lia) A B) as Z.
   destruct (Nat.eq_dec v r);[assumption|]. exfalso.
   pose proof (StqFastTypeQBSelection.free_tag H i k I ltac:(lia) Tag) as Y.
   destruct v;[lia|]. pose proof (StqFastTypeQBSlots.exclusive _ _ _ _ k Lv ltac:(lia) Y) as Ex.
   rewrite (O (S v) ltac:(lia)) in Ex. discriminate. }
 subst v. apply (proj1 (D i I)) in Tag. subst i.
 destruct (Nat.eq_dec t (S u)) as [Z|Z];[auto|].
 exact (False_rect _ (once init env s t (S u) b r Lu ltac:(lia) I A B T V)).
Qed.
End CsrPathIqOnce.
