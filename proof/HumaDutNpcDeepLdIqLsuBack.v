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

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutPipelineCoverage HumaDutPipelineJoint
 HumaDutNpcDeepLdWindow HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLdIqGuard HumaDutNpcDeepLdIqCard
 HumaDutNpcDeepLdIqFit HumaDutNpcDeepLdIqFree HumaDutNpcDeepLdIqPicker HumaDutNpcDeepLdIqActiveAge
 HumaDutNpcDeepLdIqReturn HumaDutNpcDeepLdIqRelease HumaDutEdge HumaDutBus.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdAg HumaDutNpcDeepLdState
 HumaDutCsrPathIqLoadPending HumaDutExLoadAgUpdate.
From Huma Require Import HumaDutNpcDeepLdBound HumaDutNpcDeepLdPacket HumaDutNpcDeepLdFlush
 HumaDutExLoadMux HumaDutReadZero HumaDutLdOwnerUpdate HumaDutNpcDeepLdGate
 HumaDutNpcDeepLdIqLsuFault.
Module NpcDeepLdIqLsuBack.
Import NpcDeepLdWindow NpcDeepLdKeep NpcDeepLdAg NpcDeepLdState NpcDeepLdFlush.
Lemma guards init env s j:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> NpcDeepLdIqGuard.local env s j.
Proof.
 intros P B.
 assert (O:NpcDeepLdIqUnique.isolated s j).
 { apply (NpcDeepLdIqActiveAge.reduce _ _ _ _ P B).
   apply NpcDeepLdIqRelease.reduce.
   exact (proj2 (NpcDeepLdIqReturn.maintained _ _ _ _ P B
     (PipelineJoint.sufficient _ _ _ _ P B (proj1 (PipelineCoverage.combined _ _ _ _ P B))))). }
 apply (NpcDeepLdIqCard.reduce _ _ _ _ P).
 apply (NpcDeepLdIqFit.reduce _ _ _ _ P).
 apply (NpcDeepLdIqFree.reduce _ _ _ _ P).
 exact (NpcDeepLdIqPicker.reduce _ _ _ _ P O).
Qed.

Lemma fresh init env s t q:
 DutTrace.legal init env s (S t) -> StqFastTypeQPlain.no_atomic s (S t) ->
 0<=q<64 -> sent (fst(s(S t))) q=true -> LdOwnerUpdate.allocated (fst(s t)) q=false.
Proof.
 intros L N Q A. pose proof (proj1 (powered _ _ _ _ _ L Q (proj1 (andb_prop _ _ A)))) as T.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 exact (proj1 (NpcDeepLdPacket.advanced _ _ _ _ _ L Q
   (proj2 (CsrPathIqLoadPending.closes _ _ _ _ L N t ltac:(lia) q Q))
   (NpcDeepLdBound.response _ _ H _ Q)
   (proj1 (proj1 (guards _ _ _ _ L N) t ltac:(lia)) q Q) A)).
Qed.
Lemma prior init env s t q:
 DutTrace.legal init env s (S t) -> 0<=q<64 ->
 sent (fst(s(S t))) q=true -> state (fst(s(S t))) q=9 -> sent (fst(s t)) q=true.
Proof.
 intros L Q B V. set (st:=fst(s t)) in *. destruct (sent st q) eqn:T;[reflexivity|].
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&R).
 assert (F:state st q=0 \/ state st q=1).
 { unfold sent,busy in T. rewrite andb_false_iff,!negb_false_iff,!Z.eqb_eq in T. exact T. }
 assert (Y:writing st q=false) by (destruct (writing st q) eqn:G;[rewrite (NpcDeepLdBound.response d st H _ Q G) in T;discriminate|reflexivity]).
 destruct (early d st q H R Q ltac:(lia) Y) as (P&E).
 pose proof (proj2 (step _ _ _ _ _ L Q (proj1 (andb_prop _ _ B)))) as D.
 change (state (fst(s(S t))) q=Bus.word st (ReadZero.id (NpcDeepLdGate.incoming q))) in D.
 rewrite (forward d st H _ Q) in D. unfold value_in in D.
 rewrite V,(proj2 (proj2 (alive_reset d st H _ Q))),P,E in D.
 destruct (replay st q),(killed st q),(LdOwnerUpdate.allocated st q),(ExLoadAgUpdate.accepted st q);cbn [andb] in D;lia.
Qed.
Lemma before init env s p q:
 DutTrace.legal init env s p -> StqFastTypeQPlain.no_atomic s p -> (0<p)%nat ->
 0<=q<64 -> sent (fst(s p)) q=true -> state (fst(s p)) q=9 ->
 NpcDeepLdIqLsuFault.failed (fst(s p)) q=false ->
 exists j,p=S (S j) /\ (NpcDeepLdIqLsuFault.incoming (fst(s j)) q=?1)=false.
Proof.
 intros L N P Q B V F. destruct p as [|t];[lia|].
 pose proof (prior _ _ _ _ _ L Q B V) as A.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (proj1 (NpcDeepLdIqLsuFault.step _ _ _ _ _ L Q (fresh _ _ _ _ _ L N Q B) F)) as J.
 destruct t as [|j];[pose proof (proj1 (powered _ _ _ _ _ L Q (proj1 (andb_prop _ _ B))));lia|].
 exists j. split;[reflexivity|].
 exact (proj2 (NpcDeepLdIqLsuFault.step _ _ _ _ _ K Q (fresh _ _ _ _ _ K
    ltac:(intros u i U;apply N;lia) Q A) J)).
Qed.
End NpcDeepLdIqLsuBack.
