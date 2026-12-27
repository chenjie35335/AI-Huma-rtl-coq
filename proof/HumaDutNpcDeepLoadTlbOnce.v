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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutStqWrite HumaDutEdge HumaDutLdOwnerPins HumaDutLdOwnerUpdate
 HumaDutExLoadAgPins HumaDutExLoadAgUpdate HumaDutExLoadArray.
Import StqWrite LdOwnerPins LdOwnerUpdate ExLoadAgPins ExLoadAgUpdate.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.

From Huma Require Import HumaDutPipelineLoadPaSelect HumaDutExLoadAgHistory.
From Huma Require Import HumaDutPipelineLoadPaStep HumaDutLdOwnerHistory.
From Huma Require Import HumaDutPipelineLoadPaHistory HumaDutNpcDeepLoadTlbBlocked
 HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqGuard HumaDutNpcDeepLdIqLifetime
 HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLdArrival HumaDutWbRobRetained
 HumaDutNpcDeepLdIqLsuTlMux HumaDutExLoadMux HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.
Module NpcDeepLoadTlbOnce.
Import PipelineLoadPaSelect PipelineLoadPaStep WbRobRetained.
Theorem blocked init env s t q h a p l:
 DutTrace.legal init env s (S t) -> StqFastTypeQPlain.no_atomic s (S t) ->
 0<=q<64 -> (h<a<=p)%nat -> (p<t)%nat -> LdOwnerHistory.latest s t q=Some h ->
 accepted (fst(s a)) q=true -> hit (fst(s p)) q=true ->
 (14<=l<18)%nat -> NpcDeepLdIqLsuTlMux.target (fst(s t)) q l=true -> False.
Proof.
 intros L N Q T R A X D I G.
 pose proof (NpcDeepLdIqLsuBack.guards _ _ _ _ L N) as W.
 pose proof (proj1 (NpcDeepLdIqUnique.reduce _ _ _ _ L (NpcDeepLdIqLifetime.reduce _ _ _ _ L
  (NpcDeepLdIqGuard.reduce _ _ _ _ L W)))) as U.
 pose proof (NpcDeepLdArrival.prior _ _ _ a q (prefix _ _ _ _ a L ltac:(lia)) Q ltac:(lia) X) as J.
 destruct (proj1 (LdOwnerHistory.most_recent _ _ _ _) A) as [_ [Y B]].
 assert (E:forall v,(a<v<=t)%nat -> accepted (fst(s v)) q=false).
 { intros v V. destruct (accepted (fst(s v)) q) eqn:C;[|reflexivity].
   pose proof (NpcDeepLdArrival.prior _ _ _ v q (prefix _ _ _ _ v L ltac:(lia)) Q ltac:(lia) C) as Z.
   destruct (U v ltac:(lia) q Q Z) as (k&K&_&_&P).
   assert (F:LdOwnerHistory.latest s v q=Some h).
   { apply LdOwnerHistory.most_recent. split;[lia|]. split;[exact Y|]. intros;apply B;lia. }
   rewrite K in F. injection F as F. subst k. exfalso. exact (P a ltac:(lia) J). }
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H C]].
 apply (NpcDeepLoadTlbBlocked.blocked _ _ _ _ H C Q I G (E t ltac:(lia))).
 change (fst (result (fst(s t)) q)=1).
 assert (F:forall v,(p<v<=t)%nat -> fst (result (fst(s v)) q)=1).
 { induction v as [|v IH];intro V;[lia|].
   rewrite (PipelineLoadPaHistory.stable _ _ _ v _ (prefix _ _ _ _ (S v) L ltac:(lia)) Q), (B v ltac:(lia)).
   destruct (Nat.eq_dec v p) as [->|M];[rewrite D;reflexivity|].
   destruct (hit (fst(s v)) q);[reflexivity|]. rewrite (E v ltac:(lia)). apply IH;lia. }
 apply F;lia.
Qed.
End NpcDeepLoadTlbOnce.
