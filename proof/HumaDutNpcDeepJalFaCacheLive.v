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

From Huma Require Import HumaDutPtabCount HumaDutMatchFront.
From Huma Require Import HumaDutMatchPipeEdge HumaDutWbRobRetained.
Import MatchFront.
From Huma Require Import HumaDutFaCount.
Import FaCount.

From Huma Require Import HumaDutCacheOrder HumaDutCacheCount HumaDutCacheReply
 HumaDutNpcDeepJalFaCache HumaDutIqCount.
From Huma Require Import HumaDutNpcDeepJalFaIqLive.
Import NpcDeepJalFaCache NpcDeepJalFaIqLive.
Module NpcDeepJalFaCacheLive.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Let st:=cycle s.
Lemma pending j f: DutTrace.legal init env s j -> CacheCount.pending (st j)=true ->
 last s j=Some f -> (0<f<j)%nat /\ survives env s f j.
Proof.
 induction j as [|j IH];intros L P O;[discriminate|].
 destruct (CacheCount.retained _ _ _ _ L P) as (R&C&_&F).
 assert (J:(0<j)%nat) by (destruct j;[rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in R;discriminate|lia]).
 cbn [last] in O. destruct (take (cycle s j)) eqn:T.
 - injection O as <-. split;[lia|]. intros m M. assert (m=j) by lia. subst m. exact (conj R C).
 - destruct F as [X|[_ X]];[change (take (cycle s j)=true) in X;congruence|].
   destruct (IH (DutEdge.previous _ _ _ _ L) X O) as [A B].
   split;[lia|]. intros m M. destruct (Nat.eq_dec m j) as [->|N];[exact (conj R C)|apply B;lia].
Qed.
Theorem continuous r f : DutTrace.legal init env s r -> (0<r)%nat -> IqCount.push (st r)=true ->
 request s r=Some f -> (0<f<=r)%nat /\ take (st f)=true /\ survives env s f r.
Proof.
 intros L R Q O. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (delivered _ _ _ _ L R (proj1 (CacheReply.response d (st r) H Q))) as (u&A&X&T&_).
 assert (u=f) by congruence. subst u. split;[exact A|]. split;[exact T|].
 unfold request in O. destruct (CacheCount.pending (cycle s r)) eqn:V.
 - exact (proj2 (pending _ _ L V O)).
 - injection O as <-. intros m M. lia.
Qed.
Theorem window v a f:DutTrace.legal init env s v -> CacheOrder.request_path s v a f ->
 (0<f<a /\ a<=v)%nat /\ take (st f)=true /\ survives env s f a /\ PtabCount.clear (st a)=false.
Proof.
 intros L (r&[A [p (K&T&O&_)] ]&[R [Q F]]).
 change (request s r=Some f) in F.
 destruct (live _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L A) K T O) as [B [I C]].
 destruct (continuous r f (WbRobRetained.prefix _ _ _ _ r L (proj2 R)) (proj1 R) Q F) as (M&U&D).
 split;[lia|]. split;[exact U|]. split;[|exact C].
 intros m N. destruct (Nat.lt_ge_cases m r);[apply D;lia|apply I;lia].
Qed.
End Trace.
End NpcDeepJalFaCacheLive.
