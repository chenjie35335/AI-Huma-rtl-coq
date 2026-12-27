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

From Huma Require Import HumaDutLoadCore HumaDutBus HumaDutReadZero HumaDutEdge HumaDutExLoadReplay
 HumaDutExLoadPaths HumaDutExLoadFinal HumaDutExLoadPackets HumaDutExLoadResponse
 HumaDutStateNextProducer HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBWakeStart
 HumaDutStqFastTypeQBHeldBefore HumaDutStqFastTypeQBHeldSeedOwner HumaDutWbRobRetained
 HumaDutCsrPathIqPairUnique HumaDutCsrPathIqLoadMatch HumaDutCsrPathIqLoadResult
 HumaDutNpcDeepLdIqLsuClaims HumaDutNpcDeepLdIqLsuGate HumaDutWbRobEdge.
Module NpcDeepLdIqLsuOwner.
Import LoadLogic Bus ReadZero WbRobRetained NpcDeepLdIqLsuGate.
Theorem deferred init env s t j v n c e :
 DutTrace.legal init env s t -> StqFastTypeQPlain.no_atomic s t ->
 (0<j /\ S j<t)%nat -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
 StqFastTypeQBWakeStart.owner s (S j) v n ->
 In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) ->
 ExLoadReplay.hit (fst(s j)) v c e=true ->
 flag (fst(s j)) (id (defer c))=true.
Proof.
 intros L N J R [[B T] P] I H.
 assert (NZ:v<>0) by (rewrite <-T;exact (proj2 B)).
 pose proof (prefix _ _ _ _ (S j) L ltac:(lia)) as K.
 pose proof (DutEdge.previous _ _ _ _ K) as Lj.
 pose proof H as D. unfold ExLoadReplay.hit in D. apply andb_true_iff in D as [F D].
 pose proof (StqFastTypeQBHeldBefore.power _ _ _ _ Lj (proj1 (andb_prop _ _ F))) as G.
 apply Z.eqb_eq in D. unfold ExLoadPackets.chosen in D.
 destruct (ExLoadPackets.route _ _ _) as [p|] eqn:Y;[|congruence].
 unfold ExLoadResponse.target_tag in D. destruct (ExLoadResponse.blocked _ _) eqn:U;[congruence|].
 set (m:=Z.to_nat (pick (fst(s j)) 7 (ExLoadResponse.number p))).
 assert (M:StateNextProducer.mem_result (fst(s j)) m v (ExLoadFinal.response (fst(s j)) c e)).
 { exists c,e,p. exact (conj I (conj H (conj Y (conj U (conj D (conj eq_refl eq_refl)))))). }
 pose proof (CsrPathIqLoadResult.active _ _ _ _ j _ _ _ L N ltac:(lia) M) as A.
 pose proof (CsrPathIqLoadMatch.tag _ _ _ _ j _ _ _ L N ltac:(lia) M) as E.
 assert (A0:recorded_tag (fst(s j)) m<>0) by congruence.
 destruct (CsrPathIqPairUnique.next _ _ _ _ j m n L N J G (StqFastTypeQBHeldSeedOwner.rst _ _ R)
    (conj A A0) B (eq_trans E (eq_sym T))) as [Eq W].
 apply not_false_iff_true. intro X.
 pose proof (NpcDeepLdIqLsuClaims.ready _ _ _ _ _ K (proj1 A) W
   (claims _ _ _ _ v c e p Lj I H Y X)) as C.
 unfold WbRobEdge.ready in C. rewrite Eq in C. congruence.
Qed.
End NpcDeepLdIqLsuOwner.
