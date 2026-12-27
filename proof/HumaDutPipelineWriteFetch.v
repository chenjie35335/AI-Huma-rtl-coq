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

Import Bus.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQBNoKill.

From Huma Require Import HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutCacheFlush HumaDutPtabCount HumaDutIqCount HumaDutMatchFront.
Import MatchFront.

From Huma Require Import HumaDutPipelineWriteFront HumaDutCacheReply.
Import PipelineWriteFront.

From Huma Require Import HumaDutStqFastTypeQBDSample HumaDutStqFastTypeQBSpan
 HumaDutStqFastTypeQBOrigin.

From Huma Require Import HumaDutPipelineWriteSilence HumaDutNpcDeepJalFaCache HumaDutNpcDeepJalFaCacheLive
 HumaDutNpcDeepJalFaOrder HumaDutNpcDeepJalFaLife HumaDutFaCount.
Module PipelineWriteFetch.
Lemma arrived init env s u t m:DutTrace.legal init env s t ->
 MatchDecodeBus.powered (env u)=true -> ~StqFastTypeQBNoKill.steady (cycle s u) ->
 (u<t)%nat -> RobEnqueue.active (fst(s t)) m ->
 exists a,(u+2<=a /\ a+3<=t)%nat /\ IqCount.push (cycle s a)=true.
Proof.
 intros L P F T M.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ L ltac:(lia) M) as (r&O&J&_&_&_&_&V).
 pose proof (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ L ltac:(lia) M O) as S0.
 destruct (StqFastTypeQBDSample.held _ _ _ _ m _ L (proj1 M) O) as (b&[B _]&_).
 pose proof (WbRobRetained.prefix _ _ _ _ r L ltac:(lia)) as K.
 assert (R:(u+2<=r)%nat).
 { destruct (Nat.le_gt_cases r u) as [A|A];[exfalso;exact (F (proj2 (S0 u ltac:(lia))))|].
   destruct (Nat.eq_dec r (S u)) as [->|D];[exfalso;exact (F (PipelineWriteFront.lane _ _ _ _ m K P (proj1 M) V))|lia]. }
 destruct (PipelineWriteSilence.prior_packet _ _ _ _ _ m K P F ltac:(pose proof (proj1 M);lia) V)
   as (a&X&Y). exists a. split;[lia|exact Y].
Qed.
Definition trace s u a f b:=
 (u<b<f /\ f<=a)%nat /\ FaCount.push (cycle s b)=true /\ FaCount.take (cycle s f)=true /\
 IqCount.push (cycle s a)=true /\ word (cycle s a) 160128=word (cycle s f) 160228 /\
 (forall k,(b<k<=a)%nat -> PtabCount.clear (cycle s k)=false).
Lemma fetch init env s u a:DutTrace.legal init env s a ->
 MatchDecodeBus.powered (env u)=true -> ~StqFastTypeQBNoKill.steady (cycle s u) ->
 (u+2<=a)%nat -> IqCount.push (cycle s a)=true -> exists f b,trace s u a f b.
Proof.
 intros L P F A V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (CacheReply.response d (cycle s a) H V) as [X Z].
 destruct (NpcDeepJalFaCache.delivered _ _ _ _ L ltac:(lia) X) as (f&T&R&Y&W).
 destruct (NpcDeepJalFaCacheLive.continuous _ _ _ _ _ L ltac:(lia) V R) as (_&_&D).
 pose proof (WbRobRetained.prefix _ _ _ _ f L ltac:(lia)) as K.
 destruct (NpcDeepJalFaOrder.producer _ _ _ _ K ltac:(lia) Y) as (b&B&G&O).
 destruct (NpcDeepJalFaLife.survives _ _ _ _ _ K ltac:(lia) Y O) as (_&_&_&C&_).
 assert (J:forall k,(b<k<=a)%nat -> PtabCount.clear (cycle s k)=false).
 { intros k I. destruct (Nat.eq_dec k a) as [->|E];[assumption|].
   destruct (Nat.lt_ge_cases k f) as [M|M];[exact (proj2 (C k ltac:(lia)))|exact (proj2 (D k ltac:(lia)))]. }
 assert (U:(u<b)%nat).
 { destruct (Nat.lt_ge_cases u b) as [M|M];[assumption|].
   pose proof (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia)) as Q.
   destruct (Frame.at_edge _ _ _ _ Q) as [e E]. specialize (J (S u) ltac:(lia)).
   rewrite (CacheFlush.clear e (cycle s (S u)) E),orb_false_iff in J.
   exfalso. exact (F (PipelineWriteFront.prior _ _ _ _ Q P (proj1 J))). }
 exists f,b. split;[lia|]. exact (conj G (conj Y (conj V (conj W J)))).
Qed.
End PipelineWriteFetch.
