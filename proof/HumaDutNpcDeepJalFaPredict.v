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
From Huma Require Import HumaDutPtabCount HumaDutMatchFront.
From Huma Require Import HumaDutPtabPipeline HumaDutPtabIssue HumaDutPtabCredit
 HumaDutMatchDecodeBus HumaDutWbRobRetained.
Import MatchFront.
From Huma Require Import HumaDutFaCount HumaDutFaFlow HumaDutFrontBalance.
Import FaCount MatchDecodeBus.
From Huma Require Import HumaDutNpcDeepJalFaOrigin.

From Huma Require Import HumaDutNpcDeepJalFaOrder.

From Huma Require Import HumaDutNpcDeepJalFaLife.
Module NpcDeepJalFaPredict.
Import PtabCredit.
Theorem kept init env s a t:
 DutTrace.legal init env s a -> (0<a)%nat -> take (cycle s a)=true -> NpcDeepJalFaOrigin.source s a=Some t ->
 (0<t<a)%nat /\ r0 (cycle s (S t))=true /\ PtabCount.clear (cycle s (S t))=false /\
 drop (cycle s (S t))=false /\ flag (cycle s (S t)) 172921=true.
Proof.
 intros L A T X.
 destruct (NpcDeepJalFaLife.survives _ _ _ _ _ L A T X) as (Q&G&E&F&C&D).
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [e Y].
 assert (M:PtabCount.clear (cycle s (S t))=false).
 { destruct (Nat.eq_dec (S t) a) as [->|N];[exact C|exact (proj2 (F (S t) ltac:(lia)))]. }
 assert (R:r0 (cycle s (S t))=true).
 { unfold cycle. rewrite (proj1 (PtabPipeline.capture _ _ _ _ P)),E.
   rewrite (FaFlow.issue e (cycle s t) Y) in G. exact G. }
 pose proof (proj1 (FrontBalance.maintained _ _ _ _ P)) as U.
 change (Z.b2z (r0 (cycle s (S t)))<=size (cycle s (S t))) in U. rewrite R in U.
 assert (N:(size (cycle s (S t))=?0)=false) by (apply Z.eqb_neq;cbn [Z.b2z] in U;lia).
 split;[exact Q|]. split;[exact R|]. split;[exact M|]. split;[exact D|].
 rewrite (FaFlow.dropped d (cycle s (S t)) H),R,M,N in D.
 rewrite (proj2 (PtabIssue.pins d (cycle s (S t)) H)),R,M.
 destruct (flag (cycle s (S t)) 168218);[discriminate|reflexivity].
Qed.
Theorem arrives init env s v a t:
 DutTrace.legal init env s v -> NpcDeepJalFaOrder.link s v a t ->
 (S(S t)<=v)%nat ->
 PtabCount.push (cycle s (S(S t)))=(powered (env (S t)) && negb (PtabCount.clear (cycle s (S(S t))))).
Proof.
 intros L [[A B] [T X]] V.
 pose proof (WbRobRetained.prefix _ _ _ _ (S(S t)) L V) as P.
 destruct (kept _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L B) A T X) as (_&_&_&_&K).
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 rewrite (proj1 (PtabIssue.pins d (cycle s (S(S t))) H)). unfold cycle in K|-*.
 rewrite (proj2 (PtabPipeline.capture _ _ _ _ P)),K,andb_true_r. reflexivity.
Qed.
Theorem pushed init env s a t:
 DutTrace.legal init env s a -> (0<a)%nat -> take (cycle s a)=true -> NpcDeepJalFaOrigin.source s a=Some t ->
 (S(S t)<=a)%nat -> PtabCount.push (cycle s (S(S t)))=true.
Proof.
 intros L A T X V.
 destruct (NpcDeepJalFaLife.survives _ _ _ _ _ L A T X) as (Q&G&E&F&C&D).
 rewrite (arrives _ _ _ _ a t L (conj (conj A (Nat.le_refl a)) (conj T X)) V).
 rewrite (proj1 (F (S t) ltac:(lia))). destruct (Nat.eq_dec (S(S t)) a) as [->|N].
 - rewrite C. reflexivity.
 - rewrite (proj2 (F (S(S t)) ltac:(lia))). reflexivity.
Qed.
End NpcDeepJalFaPredict.
