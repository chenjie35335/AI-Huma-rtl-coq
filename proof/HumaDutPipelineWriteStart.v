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

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutLdOwnerUpdate.

From Huma Require Import HumaDutStqFastTypeQBNoKill HumaDutNpcDeepLdIqSources HumaDutNpcDeepLdState.

From Huma Require Import HumaDutIqCount HumaDutMatchFront.
Import MatchFront.

From Huma Require Import HumaDutPipelineWriteRank HumaDutNpcDeepLdFlow HumaDutNpcDeepLdBound
 HumaDutCsrPathIqLoadPending HumaDutNpcDeepLdWindow HumaDutStq.

From Huma Require Import HumaDutPipelineWriteFetch HumaDutPipelineWriteCover HumaDutPipelineWriteSix
 HumaDutMatchFront.
Import PipelineWriteFetch PipelineWriteCover MatchFront.

Module PipelineWriteStart.
Definition first (s:nat->IFF) u a:=(u+2<=a)%nat /\ IqCount.push (cycle s a)=true /\
 forall b,(u+2<=b<a)%nat -> IqCount.push (cycle s b)=false.
Lemma least s u x:(u+2<=x)%nat -> IqCount.push (cycle s x)=true -> exists a,(a<=x)%nat /\ first s u a.
Proof.
 induction x using lt_wf_ind. intros X V.
 destruct (existsb (fun b => IqCount.push (cycle s b)) (seq (u+2) (x-u-2))) eqn:B.
 - apply existsb_exists in B as [b [A F]]. apply in_seq in A.
   destruct (H b ltac:(lia) ltac:(lia) F) as (a&T&C). exists a;split;[lia|assumption].
 - exists x. repeat split;try lia;try assumption. intros b T.
   destruct (IqCount.push (cycle s b)) eqn:Y;[|reflexivity]. exfalso.
   apply Bool.diff_false_true. rewrite <-B. apply existsb_exists. exists b;split;[apply in_seq;lia|exact Y].
Qed.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (h u:nat).
Hypotheses (L:DutTrace.legal init env s h) (N:StqFastTypeQPlain.no_atomic s h).
Hypotheses (P:MatchDecodeBus.powered (env u)=true) (F:~StqFastTypeQBNoKill.steady (fst(s u))).
Lemma first_at t q: (u<t<=h)%nat -> 0<=q<64 -> LdOwnerUpdate.allocated (fst(s t)) q=true ->
 exists a f b, first s u a /\ trace s u a f b /\ (a+3<=t)%nat.
Proof.
 intros T Q A. pose proof (WbRobRetained.prefix _ _ _ _ t L ltac:(lia)) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 destruct (NpcDeepLdIqSources.allocated _ _ H _ Q A) as (m&[M _]&_).
 destruct (arrived _ _ _ _ _ m K P F ltac:(lia) M) as (r&J&V).
 destruct (least s u r ltac:(lia) V) as (a&B&C).
 destruct (fetch _ _ _ u a (WbRobRetained.prefix _ _ _ _ a K ltac:(lia)) P F
   (proj1 C) (proj1 (proj2 C))) as (f&b&D). exists a,f,b. split;[exact C|]. split;[exact D|lia].
Qed.
Lemma entry a t q r:first s u a -> (u<t<=h)%nat -> 0<=q<64 -> LdOwnerUpdate.allocated (fst(s t)) q=true ->
 0<=r<=q -> (r=q \/ NpcDeepLdState.busy (fst(s(S u))) r=false) ->
 exists j,(a+3<=j<=t)%nat /\ LdOwnerUpdate.allocated (fst(s j)) r=true /\ In r (ports s j).
Proof.
 intros D T Q A R B.
 pose proof (WbRobRetained.prefix _ _ _ _ t L ltac:(lia)) as K.
 assert (J:exists j,(u<j<=t)%nat /\ LdOwnerUpdate.allocated (fst(s j)) r=true).
 { destruct B as [->|B];[exists t;split;[lia|exact A]|].
   destruct (Stq.on_trace _ _ _ _ K) as (d&H&U).
   destruct (Z.eq_dec r q) as [->|Z];[exists t;split;[lia|exact A]|].
   destruct (PipelineWriteRank.full _ _ H U q r Q A ltac:(lia)) as [Y|X];[|exists t;split;[lia|exact X]].
   assert (W:forall j,(0<j<t)%nat -> NpcDeepLdWindow.retains (fst(s j)) (fst(s(S j))) r).
   { intros j E. pose proof (WbRobRetained.prefix _ _ _ _ (S j) K ltac:(lia)) as O.
     destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ O)) as [e G].
     exact (NpcDeepLdFlow.keeps _ _ _ _ r O ltac:(lia) (proj2 (CsrPathIqLoadPending.closes _ _ _ _ L N j ltac:(lia) r ltac:(lia)))
       (NpcDeepLdBound.response _ _ G r ltac:(lia))). }
   destruct (NpcDeepLdWindow.history _ _ _ _ r K ltac:(lia) ltac:(lia) W Y) as (j&E&O&C&S0).
   exists j. split;[|exact C].
   destruct (Nat.lt_trichotomy j u) as [M|[->|M]];[pose proof (proj1 (S0 u ltac:(lia))) as O0| |lia];
     unfold NpcDeepLdWindow.run,NpcDeepLdWindow.present in *;congruence. }
 destruct J as (j&E&C). pose proof (WbRobRetained.prefix _ _ _ _ j K ltac:(lia)) as O.
 destruct (Stq.on_trace _ _ _ _ O) as (d&H&U).
 destruct (NpcDeepLdIqSources.allocated _ _ H r ltac:(lia) C) as (m&[M _]&_).
 destruct (arrived _ _ _ _ _ m O P F ltac:(lia) M) as (b&X&Y).
 exists j. split.
 - destruct (Nat.lt_ge_cases b a) as [I|I];[rewrite (proj2 (proj2 D) b ltac:(lia)) in Y;discriminate|lia].
 - split;[exact C|exact (PipelineWriteSix.assigned _ _ H r U ltac:(lia) C)].
Qed.
End Run.
End PipelineWriteStart.
