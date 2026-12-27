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

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutNpcDeepLdWindow HumaDutLdOwnerRead
 HumaDutEdge HumaDutBus.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdState HumaDutStateNextProducer
 HumaDutWbRobRetained.

From Huma Require Import HumaDutNpcDeepLdIqLsuSpan HumaDutExLoadMux HumaDutNpcDeepLdResponse
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdGate HumaDutNpcDeepLdFree HumaDutReadZero.
Module NpcDeepLdIqLsuDefer.
Import NpcDeepLdWindow NpcDeepLdIqLsuSpan WbRobRetained StateNextProducer.
Lemma replay init env s p q : DutTrace.legal init env s p -> 0<=q<64 ->
 NpcDeepLdKeep.writing (fst(s p)) q=true -> NpcDeepLdFlush.replay (fst(s p)) q=false.
Proof.
 intros L Q W. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 set (st:=fst(s p)) in *.
destruct (NpcDeepLdFlush.replay st q) eqn:G;[|reflexivity].
   pose proof (proj1 (NpcDeepLdFlush.replayed d st H q Q G)) as Z0.
   pose proof (NpcDeepLdResponse.response d st H q Q W) as Y.
   unfold NpcDeepLdResponse.returning,NpcDeepLdKeep.state in Y. rewrite Z0 in Y. discriminate. 
Qed.
Lemma deferred init env s p u q n :
 DutTrace.legal init env s u -> 0<=q<64 -> (p<u)%nat ->
 held s p u q n -> NpcDeepLdKeep.writing (fst(s p)) q=true ->
 NpcDeepLdFree.deferred (fst(s p)) q=true.
Proof.
 intros K Q T [B F0] W. set (st:=fst(s p)) in *.
 destruct (NpcDeepLdFree.deferred st q) eqn:D;[reflexivity|].
 pose proof (prefix _ _ _ _ (S p) K ltac:(lia)) as L.
 pose proof (proj2 (proj2 (B p ltac:(lia)))) as A.
 pose proof (proj1 (B (S p) ltac:(lia))) as Y.
 pose proof (F0 p ltac:(lia)) as F.
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&R).
 destruct (NpcDeepLdFree.release d st q H R Q W A D) as [P E].
 pose proof (replay _ _ _ _ _ (DutEdge.previous _ _ _ _ L) Q W) as U. fold st in U.
 pose proof (proj2 (NpcDeepLdState.step _ _ _ _ _ L Q Y)) as Z0.
 change (Bus.word (fst(s(S p))) (LdOwnerRead.ff q 24)=Bus.word st (ReadZero.id (NpcDeepLdGate.incoming q))) in Z0.
 unfold present,NpcDeepLdState.busy in Y. unfold pushed in F. fold st in F.
 rewrite Z0,(NpcDeepLdFlush.forward d st H _ Q) in Y. unfold NpcDeepLdFlush.value_in in Y.
 rewrite U,(proj2 (proj2 (NpcDeepLdFlush.alive_reset d st H _ Q))),P,E,F in Y.
 destruct (NpcDeepLdFlush.killed st q);discriminate.
Qed.

Theorem repeated init env s h p u n a z y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<u<h)%nat ->
 unallocated s p u n -> mem_result (fst(s p)) n a z -> mem_result (fst(s u)) n a y ->
 (0<p)%nat /\ exists q,0<=q<64 /\ held s p u q n /\
 NpcDeepLdKeep.writing (fst(s p)) q=true /\ NpcDeepLdKeep.writing (fst(s u)) q=true /\
 NpcDeepLdFlush.replay (fst(s p)) q=false /\ NpcDeepLdFlush.replay (fst(s u)) q=false /\
 NpcDeepLdFree.deferred (fst(s p)) q=true.
Proof.
 intros L N T G M M'.
 destruct (NpcDeepLdIqLsuSpan.repeated _ _ _ _ _ _ _ _ _ _ L N T G M M') as (P&q&Q&B&W&W').
 split;[exact P|]. exists q. split;[exact Q|]. split;[exact B|]. split;[exact W|]. split;[exact W'|].
 split;[exact (replay _ _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) Q W)|].
 split;[exact (replay _ _ _ _ _ (prefix _ _ _ _ u L ltac:(lia)) Q W')|].
 exact (deferred _ _ _ _ _ _ _ (prefix _ _ _ _ u L ltac:(lia)) Q (proj1 T) B W).
Qed.
End NpcDeepLdIqLsuDefer.
