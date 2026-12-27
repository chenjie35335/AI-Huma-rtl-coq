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

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutStq.

Import Stq StqWrite.

From Huma Require Import HumaDutStqStaRequest.
From Huma Require Import HumaDutStqFastTypeQBReplay.
From Huma Require Import HumaDutStqFastTypeQBTarget.
From Huma Require Import HumaDutStqFastTypeQBChoice.
From Huma Require Import HumaDutStore HumaDutStqFastTypeQBPort HumaDutStqStaHistory HumaDutStqStaStage
 HumaDutStqStaFields HumaDutStqStaDeferred HumaDutReadRoute HumaDutSelect HumaDutStqFastTypeQBPayloadValid.
From Huma Require Import HumaDutNpcDeepStaTlbRetry HumaDutNpcDeepStaTlbGuard HumaDutMemReadyStore.
From Huma Require Import HumaDutEdge HumaDutWbRobRetained HumaDutWbRobGeneration HumaDutWbRobEnqueue
 HumaDutWbRobOwner HumaDutWbRobEdge HumaDutStqFastTypeQPlain HumaDutStqFastTypeQIdentity
 HumaDutStqFastTypeQExact HumaDutStqFastTypeQBWidthHistory HumaDutStqFastTypeQBPayloadAge
 HumaDutStqFastTypeQBPayloadValid HumaDutStqFastTypeQBPayloadSeen HumaDutStqFastTypeQBPayloadFault
 HumaDutStqFastTypeQBSingleUnique HumaDutNpcDeepStaTlbCompete HumaDutNpcDeepStaTlbPeek
 HumaDutNpcDeepStaTlbDirect HumaDutNpcDeepStaTlbOrigin HumaDutNpcDeepStaTlbVaddr
 HumaDutNpcDeepStaTlbRouteVA HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbPins
 HumaDutPipelineDrobStaFlag HumaDutPipelineStaChoice HumaDutSqNextControl HumaDutStqUpdate HumaDutLoadCore.
From Huma Require Import HumaDutPipelineStaWindow HumaDutPipelineStaRank HumaDutPipelineStaExclusive
 HumaDutStqStaTrRows HumaDutStqStaTrMux HumaDutStqStaResult HumaDutStqFastTypeQBSingleMiss
 HumaDutStqFastTypeQBPayloadPins HumaDutStqFastTypeQBPayloadReady HumaDutReadZero.
Module PipelineStaUnique.
Import PipelineStaWindow PipelineStaChoice NpcDeepStaTlbCompete WbRobRetained.
Lemma detail_at init env s h q i: DutTrace.legal init env s h -> 0<=q<64 ->
 (i<3)%nat -> match_row (fst(s h)) q i=true -> detail s h (path_at i) q.
Proof.
 intros L Q I M. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (proj1 (decoder _ _ (port i) _ H Q
   ltac:(destruct i as [|[|[|i]]];[now left|now right;left|now right;right|lia])) M) as [W E].
 rewrite <- E. destruct i as [|[|[|i]]].
 - exact (chosen_detail _ _ _ _ L StqFastTypeQBPort.t0 (or_introl eq_refl) W).
 - exact (chosen_detail _ _ _ _ L StqFastTypeQBPort.t1 (or_intror (or_introl eq_refl)) W).
 - exact (chosen_detail _ _ _ _ L StqFastTypeQBPort.t2 (or_intror (or_intror eq_refl)) W).
 - lia.
Qed.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j n t m k:nat) (q:Z).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQPlain.no_atomic s j.
Hypothesis O:WbRobGeneration.origin env s j n t m.
Hypothesis K:(S t<k<j)%nat.
Hypothesis W:kept s t k n m q.
Definition seen h :=exists u p,(S t<u<h)%nat /\ StqStaReplay.winner env s u q=Some p.
Lemma classify h i:(S t<h<=k)%nat -> (i<3)%nat -> match_row (fst(s h)) q i=true ->
 (seen h /\ Z.of_nat i=word (fst(s h)) 96018 /\
   StqFastTypeQBPayloadFault.physical (fst(s h)) q=false /\ StqFastTypeQBPayloadFault.fault (fst(s h)) q=false)
 \/ (StqStaReplay.winner env s h q<>None /\
   exists u, 0<=u<3 /\ test (fst(s h)) (path_at i) u=true /\
   StqStaStage.member_port (NpcDeepStaTlbOrigin.port u) /\
   StqStaReplay.hit env s h q (NpcDeepStaTlbOrigin.port u)=true).
Proof.
 intros U I X. pose proof (prefix _ _ _ _ h L ltac:(lia)) as D.
 destruct (detail_at _ _ _ _ _ _ D (proj1 W) I X) as [(E&A&B&C)|(u&R&V&T&P)].
 - left. split;[exact (prior _ _ _ _ _ _ _ L _ _ K W _ U A)|].
   destruct (Frame.at_edge _ _ _ _ D) as [d H].
   split;[exact (eq_sym (PipelineStaRank.rank _ _ H i 3 I ltac:(lia) E))|exact (conj B C)].
 - right. destruct (NpcDeepStaTlbRouteVA.hit _ _ _ _ _ _ D R V T) as [A B].
   split;[exact (NpcDeepStaTlbVaddr.active _ _ _ _ _ A B)|].
   exists u. exact (conj R (conj P (conj A B))).
Qed.
Lemma never h:(S t<h<=k)%nat -> seen h -> StqStaReplay.winner env s h q=None.
Proof.
 intros U (u&p&T&A). exact (single _ _ _ _ _ _ _ L N O _ _ K W u h p T (proj2 U) A).
Qed.
Lemma unique h i l:(S t<h<=k)%nat -> (i<3)%nat -> (l<3)%nat ->
 match_row (fst(s h)) q i=true -> match_row (fst(s h)) q l=true -> i=l.
Proof.
 intros U I J A B.
 destruct (classify h i U I A) as [(Y&R&_)|[Y (x&X&Tx&Px&Vx)]];
 destruct (classify h l U J B) as [(Z&T&_)|[Z (y&Y0&Ty&Py&Vy)]].
 - lia.
 - contradiction (Z (never h U Y)).
 - contradiction (Y (never h U Z)).
 - destruct h as [|h];[lia|].
   destruct (launched _ _ _ _ _ _ _ L N O _ _ K W h _ U Px Vx) as [Ax Rx].
   destruct (launched _ _ _ _ _ _ _ L N O _ _ K W h _ U Py Vy) as [Ay Ry].
   pose proof (PipelineStaExclusive.unique _ _ _ t m h _ _
      (prefix _ _ _ _ h L ltac:(lia)) Px Ax Py Ay Rx Ry) as E.
   assert (Eq:x=y).
   { assert (x=0 \/ x=1 \/ x=2) as C by lia. assert (y=0 \/ y=1 \/ y=2) as D by lia.
     destruct C as [->|[->| ->]],D as [->|[->| ->]];try reflexivity;discriminate. }
   subst y. destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S h) L ltac:(lia))) as [d H].
   exact (PipelineStaRank.unique _ _ H _ _ _ I J X Tx Ty).
Qed.
End Run.
End PipelineStaUnique.
