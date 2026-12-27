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

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutLdOwnerUpdate.

From Huma Require Import HumaDutNpcDeepLdAg HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutNpcDeepLdProtect HumaDutRobDoneOffers HumaDutNpcDeepLdIqSources
 HumaDutPipelineWriteGap.

From Huma Require Import HumaDutNpcDeepLdFlow HumaDutNpcDeepLdBound HumaDutCsrPathIqLoadPending
 HumaDutNpcDeepLdWindow.

From Huma Require Import HumaDutNpcDeepLdWindow.

From Huma Require Import HumaDutPipelineWriteStart HumaDutPipelineWriteFetch.
Import PipelineWriteStart.

From Huma Require Import HumaDutPipelineWriteBranch.
Import PipelineWriteBranch.

Module PipelineWriteSurvivor.
Definition resident (s:nat->IFF) q u j r:=
 0<=r<64 /\ r<>q /\ victims (fst(s u)) r=false /\
 exists t,(t<u)%nat /\ NpcDeepLdWindow.span s r (S j) t.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (h u a:nat) (q:Z).
Hypotheses (L:DutTrace.legal init env s h) (N:StqFastTypeQPlain.no_atomic s h)
 (G:flag (fst(s u)) 236994=true) (P:MatchDecodeBus.powered (env u)=true)
 (D:first s u a) (K:NpcDeepLdFlush.killed (fst(s u)) q=true).
Lemma absent r:0<=r<64 -> (0<u<h)%nat -> LdOwnerUpdate.allocated (fst(s u)) r=false.
Proof.
 intros R J. destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u L ltac:(lia))) as [d H].
 destruct (LdOwnerUpdate.allocated _ _) eqn:E;[|reflexivity].
 destruct (NpcDeepLdIqSources.allocated _ _ H _ R E) as (m&[[I V] _]&_).
 rewrite (proj2 (proj1 (RobOffers.eligible _ _ H _ I V))) in G. discriminate.
Qed.
Lemma old j r:(0<u /\ u<=j<a+5 /\ j<h)%nat -> 0<=r<64 ->
 NpcDeepLdAg.sent (fst(s(S j))) r=true -> resident s q u j r.
Proof.
 intros J R V.
 pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as H0.
 assert (W:forall b,(0<b<S j)%nat -> NpcDeepLdWindow.retains (fst(s b)) (fst(s(S b))) r).
 { intros b E. pose proof (WbRobRetained.prefix _ _ _ _ (S b) H0 ltac:(lia)) as O.
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ O)) as [e H].
   exact (NpcDeepLdFlow.keeps _ _ _ _ r O R (proj2 (CsrPathIqLoadPending.closes _ _ _ _ L N b ltac:(lia) r R))
     (NpcDeepLdBound.response _ _ H r R)). }
 destruct (NpcDeepLdWindow.history _ _ _ _ r H0 ltac:(lia) R W (proj1 (andb_prop _ _ V))) as [t S0].
 destruct S0 as (T&O&C&X).
 assert (A:LdOwnerUpdate.allocated (fst(s u)) r=false) by (apply absent;lia).
 assert (B:(t<u)%nat).
 { destruct (Nat.lt_trichotomy u t) as [M|[M|M]].
   - pose proof (WbRobRetained.prefix _ _ _ _ t H0 ltac:(lia)) as L0.
     destruct (Frame.at_edge _ _ _ _ L0) as [e F].
     destruct (NpcDeepLdIqSources.allocated _ _ F _ R C) as (m&[I _]&_).
     destruct (PipelineWriteFetch.arrived _ _ _ u _ m L0 P ltac:(intros [_ Y];change (flag (fst(s u)) 236994=false) in Y;congruence) M I) as (b&U&Z).
     pose proof (PipelineWriteGap.delay _ _ _ _ L N r t (S j) R ltac:(lia) C V) as O1.
     rewrite (proj2 (proj2 D) b ltac:(lia)) in Z. discriminate.
   - subst t. unfold NpcDeepLdWindow.pushed in C. congruence.
   - assumption. }
 pose proof (proj1 (X u ltac:(lia))) as U.
 pose proof (WbRobRetained.prefix _ _ _ _ (S u) H0 ltac:(lia)) as L0.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L0)) as [d H].
 assert (Y:victims (fst(s u)) r=false).
 { destruct (victims _ _) eqn:Y;[|reflexivity].
   pose proof (PipelineWriteBranch.cleared _ _ _ _ r L0 ltac:(intros b m Z;apply N;lia) ltac:(lia) R G Y) as Q.
   unfold NpcDeepLdWindow.run,NpcDeepLdWindow.present in U. congruence. }
 refine (conj R (conj _ (conj Y (ex_intro _ t (conj B (conj T (conj O (conj C X)))))))).
 intros ->. pose proof (NpcDeepLdFlush.clear _ _ _ _ _ L0 R U) as F.
 pose proof (NpcDeepLdProtect.safe _ _ H _ R F) as Z. cbv zeta in Z. rewrite A in Z.
 apply orb_false_iff in Y. rewrite (Z ltac:(intros;exact (proj2 Y))) in K. discriminate.
Qed.
End Trace.
End PipelineWriteSurvivor.
