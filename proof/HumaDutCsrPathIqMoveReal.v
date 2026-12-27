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

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathIqRatCount HumaDutCsrPathIqRatFlow HumaDutCsrPathIqSampled
 HumaDutStqFastTypeQBDVersion HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited HumaDutExDivTrace
 HumaDutCsrPathIqByVersion HumaDutCsrPathOldMove HumaDutMoveShape HumaDutMoveFlow
 HumaDutCsrPathLimitArrival HumaDutReclaim HumaDutPrf HumaDutRobFlags.
From Huma Require Import HumaDutCsrPathIqLimitOrigin HumaDutCsrPathFreeClaim HumaDutCsrPathRefEdge.
From Huma Require Import HumaDutCsrPathIqMoveDisjoint HumaDutCsrPathIqLimitProtect
 HumaDutCsrPathRefGap HumaDutStateNextPoolHistory HumaDutStateNextPushEvent.
Module CsrPathIqMoveReal.
Import CsrPathIqRatFlow CsrPathIqRatCount CsrPathIqLimitProtect CsrPathRefGap StateNextPoolHistory.
Definition no_new st v a b:=forall i,(a<=i<b)%nat -> CsrPathFreeClaim.alloc st i=true -> Prf.preg st i<>v.
Definition unique env (s:nat->IFF) q j i v a:=
 (forall u,(q<u<j)%nat -> no_new (fst(s u)) v O 8) /\ no_new (fst(s j)) v O i /\
 (write_back env s a v q -> forall h,StateNextPushEvent.action (fst(s q)) h a v -> no_new (fst(s q)) v (S h) 8).
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Hypothesis L:DutTrace.legal init env s (S k).
Hypothesis N:StqFastTypeQPlain.no_atomic s (S k).
Hypothesis P:StqFastTypeQBUnited.pending env s (S k).
Hypothesis R:ExDivTrace.rst env (S k)=true.
Let st:=fst(s(S k)).
Lemma source i:(i<8)%nat -> Reclaim.enabled st i=true -> RobFlags.on st i 87=true ->
 exists r,0<r<32 /\ Prf.preg st i=read s (S k) i r.
Proof.
 intros I E Y. destruct (CsrPathLimitArrival.retired _ _ _ _ _ L I E Y) as (t&m&p&D&A&Z&_).
 pose proof (proj1 (CsrPathIqSampled.sampled _ _ _ _ _ _ _ _ L D)) as W.
 pose proof (CsrPathIqSampled.position _ _ _ _ _ L I E) as T.
 pose proof (proj1 (proj1 (proj2 (proj1 D)))) as M.
 pose proof (proj1 (proj1 (proj1 D))) as Time.
 pose proof (proj1 (proj1 (proj2 D))) as B.
 destruct p as [|p];[lia|]. pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(lia)) as V.
 pose proof (CsrPathOldMove.decoded _ _ _ _ _ V M) as G.
 destruct (Frame.at_edge _ _ _ _ V) as [d O].
 pose proof (proj1 (MoveShape.forced _ _ O _ M A)) as Nz.
 set (r:=MoveFlow.db (fst(s(S p))) m) in *.
 exists r. split;[lia|]. unfold st. rewrite Z,(CsrPathIqLimitOrigin.aligned _ _ _ _ L N P R i _ _ r T W I ltac:(lia)).
 destruct (CsrPathIqByVersion.lookup _ _ _ _ _ V M) as [Addr X]. fold r in X,Addr.
 rewrite X. symmetry. apply StqFastTypeQBDVersion.prior.
 intros j J. rewrite <-Addr. exact (CsrPathIqMoveDisjoint.prior _ _ O _ _ M A J).
Qed.
Hypothesis C:exact_at s (S k).
Hypothesis A:accurate s (S k).
Lemma inactive v i:0<v<128 -> (i<8)%nat -> CsrPathRefEdge.refs st v i=0 ->
 (CsrPathFreeClaim.alloc st i=true -> Prf.preg st i<>v) -> untouched st v i.
Proof.
 intros V I Z B E. pose proof (eq_trans (eq_sym (C i ltac:(lia) v V)) Z) as Q.
 assert (F:forall r,0<r<33 -> read s (S k) i r<>v).
 { intros r U X. pose proof (proj2 (positive (read s (S k) i) v 32) r ltac:(lia) X). lia. }
 split.
 - destruct (RobFlags.on st i 87) eqn:Y.
   + destruct (source _ I E Y) as (r&T&D). intro X. exfalso. apply (F r ltac:(lia)). congruence.
   + intro X. exfalso. exact (B ltac:(unfold CsrPathFreeClaim.alloc;rewrite E,Y;reflexivity) X).
 - destruct (A _ I E) as [T D]. intro X. exfalso. exact (F _ T (eq_trans (eq_sym D) X)).
Qed.
Lemma maintain v a b:0<v<128 -> (b<=8)%nat ->
 CsrPathRefEdge.refs st v a=0 -> no_new st v a b -> quiet st v a b.
Proof.
 intros V B Z F i I. induction i as [i IH] using lt_wf_ind.
 refine (inactive v i V ltac:(lia) _ (F i I)).
 rewrite (unchanged _ _ a i ltac:(lia) ltac:(intros h J;apply IH;lia)). exact Z.
Qed.
End Run.
End CsrPathIqMoveReal.
