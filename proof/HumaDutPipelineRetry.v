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

From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryEntry.
From Huma Require Import HumaDutPipelineRetryRoute HumaDutPipelineRetryLatch.
From Stdlib Require Import Sorting.Sorted.
From Huma Require Import HumaDutWbRobRetained. Import WbRobRetained.
Module PipelineRetry.
Import PipelineRetryLatch.
Definition pending:=PipelineRetryEntry.pending.
Theorem first_clears init env s j i:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 flag (fst(s j)) 185496=false -> no_block (fst(s j)) i -> fresh (fst(s j)) i=false ->
 pending (fst(s j)) i=true -> (forall t,(14<=t<i)%nat -> pending (fst(s j)) t=false) ->
 pending (fst(s(S j))) i=false.
Proof.
 intros L I NF NB ND W P. unfold pending,PipelineRetryEntry.pending.
 rewrite (ready _ _ _ _ _ L I NB ND). cbn [orb].
 destruct (issue (fst(s(S j))) i) eqn:E;[|reflexivity].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (PipelineRetryRoute.granted _ _ H i I NF NB ND (conj W P)) as G.
 pose proof (proj2 (conflict _ _ _ _ _ L I E)) as V. congruence.
Qed.
Theorem absent init env s j i:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 no_block (fst(s j)) i -> fresh (fst(s j)) i=false ->
 pending (fst(s j)) i=false -> pending (fst(s(S j))) i=false.
Proof.
 intros L I NB ND W. unfold pending,PipelineRetryEntry.pending.
 rewrite (ready _ _ _ _ _ L I NB ND). cbn [orb].
 destruct (issue (fst(s(S j))) i) eqn:E;[|reflexivity].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (proj2 (PipelineRetryRoute.empty _ _ H i I W)) as G.
 pose proof (proj1 (conflict _ _ _ _ _ L I E)) as V. congruence.
Qed.
Definition quiet st:=flag st 185496=false /\
 forall i,(14<=i<18)%nat -> no_block st i /\ fresh st i=false.
Definition count st:=List.length (filter (pending st) (seq 14 4)).
Lemma decrease xs (f g:nat->bool):
 (forall i,In i xs -> f i=false -> g i=false) ->
 (forall i,In i xs -> f i=true -> (forall t,In t xs -> (t<i)%nat -> f t=false) -> g i=false) ->
 StronglySorted Nat.lt xs ->
 (List.length (filter g xs)<=List.length (filter f xs))%nat /\
 (filter f xs<>[] -> (List.length (filter g xs)<List.length (filter f xs))%nat).
Proof.
 intros A B D. induction D as [|i xs D IH H];[simpl;intuition|].
 pose proof (proj1 (Forall_forall _ _) H) as O.
 specialize (IH (fun u U=>A u (or_intror U))).
 destruct (f i) eqn:T.
 - assert (C:g i=false).
   { apply B;[left;reflexivity|exact T|]. intros t [E|E] P;[lia|specialize (O t E);lia]. }
   cbn [filter]. rewrite T,C. cbn [List.length].
   assert (R:forall ys,(forall t,In t ys -> f t=false -> g t=false) ->
     (List.length (filter g ys)<=List.length (filter f ys))%nat).
   { intros ys. induction ys as [|t ys J];intros Z0;[simpl;lia|].
     specialize (J (fun v V=>Z0 v (or_intror V))). cbn [filter].
     destruct (f t) eqn:W;[destruct (g t)|rewrite (Z0 _ (or_introl eq_refl) W)];cbn [List.length];lia. }
   specialize (R xs (fun t U=>A t (or_intror U))). lia.
 - cbn [filter]. rewrite T,(A _ (or_introl eq_refl) T). apply IH.
   intros u U W V. apply B;[right;exact U|exact W|]. intros t [E|E] P;[subst;assumption|exact (V _ E P)].
Qed.
Theorem drains init env s j:DutTrace.legal init env s (S j) -> quiet (fst(s j)) ->
 (0<count (fst(s j)))%nat -> (count (fst(s(S j)))<count (fst(s j)))%nat.
Proof.
 intros L [F Q] C.
 destruct (decrease (seq 14 4) (pending (fst(s j))) (pending (fst(s(S j))))) as [_ T].
 - intros i V. assert (I:(14<=i<18)%nat) by (apply in_seq in V;lia).
   exact (absent _ _ _ _ _ L I (proj1 (Q _ I)) (proj2 (Q _ I))).
 - intros i V A B. assert (I:(14<=i<18)%nat) by (apply in_seq in V;lia).
   exact (first_clears _ _ _ _ _ L I F (proj1 (Q _ I)) (proj2 (Q _ I)) A
     (fun t U=>B t ltac:(apply in_seq;lia) ltac:(lia))).
 - cbn;repeat constructor.
 - apply T. intro Z0. unfold count in C. rewrite Z0 in C. simpl in C. lia.
Qed.
Theorem cleared init env s j:DutTrace.legal init env s (j+4)%nat ->
 (forall p,(j<=p<j+4)%nat -> quiet (fst(s p))) ->
 forall i,(14<=i<18)%nat -> pending (fst(s(j+4)%nat)) i=false.
Proof.
 intros L Q i I. enough (T:forall t,(t<=4)%nat -> forall l,(14<=l<14+t)%nat ->
   pending (fst(s(j+t)%nat)) l=false) by (apply T;lia).
 intro t. induction t as [|t IH];[lia|]. intros B l A. rewrite Nat.add_succ_r.
 destruct (Q (j+t)%nat ltac:(lia)) as [NF P]. destruct (P l ltac:(lia)) as [NB ND].
 pose proof (prefix _ _ _ _ (S (j+t)) L ltac:(lia)) as R.
 destruct (pending (fst(s(j+t)%nat)) l) eqn:E.
 - exact (first_clears _ _ _ _ l R ltac:(lia) NF NB ND E (fun x X=>IH ltac:(lia) x ltac:(lia))).
 - exact (absent _ _ _ _ l R ltac:(lia) NB ND E).
Qed.
End PipelineRetry.
