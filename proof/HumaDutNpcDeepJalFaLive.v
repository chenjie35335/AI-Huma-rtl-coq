From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutPtabCount HumaDutMatchFront.
From Huma Require Import HumaDutMatchDecodeBus HumaDutWbRobRetained.
Import MatchFront.
From Huma Require Import HumaDutFaCount.
Import FaCount MatchDecodeBus.
From Huma Require Import HumaDutNpcDeepJalFaOrigin HumaDutPipelineOrder.

From Huma Require Import HumaDutNpcDeepJalFaOrder.

From Huma Require Import HumaDutCacheOrder.
From Huma Require Import HumaDutNpcDeepJalFaLife HumaDutNpcDeepJalFaPredict.

From Huma Require Import HumaDutNpcDeepJalFaCacheLive.
Module NpcDeepJalFaLive.
Import PipelineOrder.
Definition link s v:=chain (CacheOrder.request_path s v) (NpcDeepJalFaOrder.link s v).
Theorem ordered init env s v:DutTrace.legal init env s v -> PipelineOrder.ordered (link s v).
Proof. intro L. exact (compose _ _ (CacheOrder.requests _ _ _ _ L) (NpcDeepJalFaOrder.ordered _ _ _ _ L)). Qed.
Theorem span init env s v a t:DutTrace.legal init env s v -> link s v a t ->
 (0<t /\ S(S t)<=a<=v)%nat /\ FaCount.push (cycle s t)=true /\
 (forall m,(t<=m<a)%nat -> powered (env m)=true /\ PtabCount.clear (cycle s (S m))=false).
Proof.
 intros L (f&R&[[F V] [T X]]).
 destruct (NpcDeepJalFaCacheLive.window _ _ _ _ _ _ L R) as (B&_&I&C).
 destruct (NpcDeepJalFaLife.survives _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ f L V) F T X)
   as (Q&G&E&K&Y&_).
 split;[lia|]. split;[exact G|]. intros m M. split.
 - destruct (Nat.eq_dec m t) as [->|N];[exact E|].
   destruct (Nat.lt_ge_cases m f);[exact (proj1 (K m ltac:(lia)))|exact (proj1 (I m ltac:(lia)))].
 - destruct (Nat.eq_dec (S m) a) as [->|N];[exact C|].
   destruct (Nat.lt_ge_cases (S m) f);[exact (proj2 (K (S m) ltac:(lia)))|exact (proj2 (I (S m) ltac:(lia)))].
Qed.
Theorem pushed init env s v a t:DutTrace.legal init env s v -> link s v a t ->
 PtabCount.push (cycle s (S(S t)))=true.
Proof.
 intros L P. destruct (span _ _ _ _ _ _ L P) as (Q&_&I).
 destruct P as (f&R&F).
 rewrite (NpcDeepJalFaPredict.arrives _ _ _ _ _ _ L F ltac:(lia)).
 destruct (I (S t) ltac:(lia)) as [Y D]. rewrite Y,D. reflexivity.
Qed.
Theorem exists_source init env s v a f:DutTrace.legal init env s v -> CacheOrder.request_path s v a f ->
 exists t,link s v a t /\ NpcDeepJalFaOrigin.source s f=Some t /\ PtabCount.push (cycle s (S(S t)))=true.
Proof.
 intros L R. destruct (NpcDeepJalFaCacheLive.window _ _ _ _ _ _ L R) as (B&T&_).
 destruct (NpcDeepJalFaOrder.producer _ _ _ _ (WbRobRetained.prefix _ _ _ _ f L ltac:(lia)) ltac:(lia) T) as (t&Q&G&X).
 assert (P:link s v a t) by (exists f;split;[exact R|];split;[lia|auto]).
 exists t. exact (conj P (conj X (pushed _ _ _ _ _ _ L P))).
Qed.
End NpcDeepJalFaLive.
