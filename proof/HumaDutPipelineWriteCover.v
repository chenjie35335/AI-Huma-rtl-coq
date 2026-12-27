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

From Huma Require Import HumaDutStqFastTypeQBNoKill HumaDutRobDoneOffers HumaDutNpcDeepLdIqSources
 HumaDutNpcDeepLdState.

From Huma Require Import HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutPipelineWriteFlush.

From Huma Require Import HumaDutPipelineWritePause.

From Huma Require Import HumaDutPipelineWriteRank HumaDutPipelineWriteEight HumaDutNpcDeepLdFlow
 HumaDutNpcDeepLdBound HumaDutCsrPathIqLoadPending HumaDutStq.

From Huma Require Import HumaDutPipelineWriteSix HumaDutNpcDeepLdIqSelector.
Module PipelineWriteCover.
Import NpcDeepLdState.
Definition ports (s:nat->IFF) t := map (NpcDeepLdIqSelector.port_id (fst(s t))) (seq 0 6).
Definition supply s u t := flat_map (ports s) (seq (u+5) (t-u-4)).
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (h u:nat).
Hypotheses (L:DutTrace.legal init env s h) (N:StqFastTypeQPlain.no_atomic s h).
Hypotheses (P:MatchDecodeBus.powered (env u)=true) (F:~StqFastTypeQBNoKill.steady (fst(s u))).
Lemma delay t m:(u<t<=h)%nat -> RobEnqueue.active (fst(s t)) m -> (u+5<=t)%nat.
Proof.
 intros T A. pose proof (WbRobRetained.prefix _ _ _ _ t L ltac:(lia)) as K.
 destruct (Nat.eq_dec (S u) t) as [<-|C].
 { destruct (Frame.at_edge _ _ _ _ K) as [d H]. destruct A as [M X].
   exfalso. exact (F (StqFastTypeQBNoKill.clear_path _ _ _ _ _ K M (proj1 (proj1 (RobOffers.eligible _ _ H _ M X))))). }
 destruct (Nat.eq_dec (S(S u)) t) as [<-|D].
 { exfalso. exact (F (PipelineWriteFlush.steady _ _ _ _ m K A)). }
 destruct (Nat.eq_dec (S(S(S u))) t) as [<-|E].
 { exfalso. exact (F (PipelineWritePause.before _ _ _ _ m K P A)). }
 destruct (Nat.eq_dec (S(S(S(S u)))) t) as [<-|Y];[|lia].
 exfalso. exact (F (PipelineWriteEight.before _ _ _ _ m K P A)).
Qed.
Lemma earlier t r: (u<t<=h)%nat -> 0<=r<64 ->
 busy (fst(s(S u))) r=false ->
 busy (fst(s t)) r=true \/ LdOwnerUpdate.allocated (fst(s t)) r=true ->
 exists a,(u+5<=a<=t)%nat /\ In r (ports s a).
Proof.
 intros T R B. induction t as [|t IH];[lia|]. intros E.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as K.
 destruct (LdOwnerUpdate.allocated (fst(s(S t))) r) eqn:A.
 - destruct (Stq.on_trace _ _ _ _ K) as (d&H&U).
   destruct (NpcDeepLdIqSources.allocated _ _ H _ R A) as (m&[M _]&V&_).
   exists (S t). split;[split;[exact (delay _ _ T M)|lia]|].
   exact (PipelineWriteSix.assigned _ _ H _ U R A).
 - destruct E as [E|E];[|discriminate]. assert (Y:(u<t)%nat) by (destruct (Nat.eq_dec t u) as [->|Z];[congruence|lia]).
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ K)) as [d H].
   pose proof (NpcDeepLdFlow.keeps _ _ _ _ _ K R (proj2 (CsrPathIqLoadPending.closes _ _ _ _ L N t ltac:(lia) r R))
     (NpcDeepLdBound.response _ _ H _ R) E) as W.
   destruct (IH ltac:(lia) ltac:(destruct (LdOwnerUpdate.allocated (fst(s t)) r) eqn:X;[right;reflexivity|left;exact (W eq_refl)])) as (a&X&J).
   exists a. split;[lia|exact J].
Qed.
Theorem covers t q r:(u<t<=h)%nat -> 0<=q<64 -> LdOwnerUpdate.allocated (fst(s t)) q=true ->
 0<=r<=q -> busy (fst(s(S u))) r=false -> In r (supply s u t).
Proof.
 intros T Q A R B. destruct (Stq.on_trace _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as (d&H&U).
 assert (X:busy (fst(s t)) r=true \/ LdOwnerUpdate.allocated (fst(s t)) r=true).
 { destruct (Z.eq_dec r q) as [->|Z];[right;assumption|exact (PipelineWriteRank.full _ _ H U q r Q A ltac:(lia))]. }
 destruct (earlier t r T ltac:(lia) B X) as (a&Y&G).
 apply in_flat_map. exists a. split;[apply in_seq;lia|exact G].
Qed.
End Trace.
End PipelineWriteCover.
