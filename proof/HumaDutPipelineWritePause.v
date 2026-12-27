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

From Huma Require Import HumaDutPipelineWriteSpell HumaDutStqFastTypeQPlain.
Import PipelineWriteSpell.
From Huma Require Import HumaDutPipelineWriteContest HumaDutLdOwnerUpdate.
Import PipelineWriteContest.
From Huma Require Import HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutStqFastTypeQBNoKill HumaDutNpcDeepLdProtect HumaDutRobDoneOffers
 HumaDutNpcDeepLdIqSources.

From Huma Require Import HumaDutStqFastTypeQBAlive HumaDutStqFastTypeQBValid HumaDutRobDoneEnqueue
 HumaDutPipelineWriteCool.

From Huma Require Import HumaDutPipelineWriteFlush.

From Huma Require Import HumaDutPipelineWriteFront.
Module PipelineWritePause.
Theorem before init env s j i:
 DutTrace.legal init env s (S(S(S j))) -> MatchDecodeBus.powered (env j)=true ->
 RobEnqueue.active (fst(s(S(S(S j))))) i ->
 StqFastTypeQBNoKill.steady (fst(s j)).
Proof.
 intros L P [I V]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (proj1 (RobOffers.eligible _ _ H _ I V))) as A.
 pose proof (proj2 (StqFastTypeQBValid.offered_before _ _ _ _ _ L I A)) as E.
 pose proof (DutEdge.previous _ _ _ _ L) as K. pose proof (DutEdge.previous _ _ _ _ K) as U.
 destruct (MatchDecodeBus.take_rename (fst(s(S(S j))))) in E.
 - destruct (StqFastTypeQBAlive.prior _ _ _ _ _ K I E) as (_&_&_&B).
   destruct (MatchDecodeBus.take_decode (fst(s(S j)))) in B.
   + exact (PipelineWriteFront.lane _ _ _ _ _ U P I B).
   + destruct (StqFastTypeQBAlive.prior _ _ _ _ _ U I B) as (_&F&M&_). exact (conj F M).
 - pose proof (proj2 (StqFastTypeQBValid.offered_before _ _ _ _ _ K I E)) as B.
   destruct (MatchDecodeBus.take_rename (fst(s(S j)))) in B.
   + destruct (StqFastTypeQBAlive.prior _ _ _ _ _ U I B) as (_&F&M&_). exact (conj F M).
   + exact (StqFastTypeQBNoKill.clear_path _ _ _ _ _ U I B).
Qed.
Theorem duration init env s h q i l p t u k : DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 0<=q<64 -> (14<=l<18 /\ k<=u<t /\ t<p<=h)%nat -> blocked env s i q k p ->
 claimed env s l q p -> LdOwnerUpdate.allocated (fst(s t)) q=true ->
 NpcDeepLdFlush.killed (fst(s u)) q=true -> (u+4<=t /\ t+3<=p)%nat.
Proof.
 intros L N Q T B C A Y.
 destruct (PipelineWriteCool.timing _ _ _ _ q l p t u L N Q ltac:(lia) C A Y) as [J V].
 split;[|assumption].
 destruct (Nat.eq_dec (S(S u)) t) as [<-|U].
 - rewrite (PipelineWriteFlush.quiet _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S(S u)) L ltac:(lia)) Q A) in Y. discriminate.
 - destruct (Nat.eq_dec (S(S(S u))) t) as [<-|Z];[|lia].
 pose proof (WbRobRetained.prefix _ _ _ _ (S(S(S u))) L ltac:(lia)) as R.
 destruct (Frame.at_edge _ _ _ _ R) as [d H].
 destruct (NpcDeepLdIqSources.allocated _ _ H _ Q A) as (m&[M _]&_).
 destruct (before _ _ _ _ m R (proj2 (proj2 (proj2 (proj2 B)) (S u) ltac:(lia))) M) as [F G].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u L ltac:(lia))) as [e D].
 rewrite (NpcDeepLdProtect.safe _ _ D _ Q F ltac:(intros;congruence)) in Y. discriminate.
Qed.
End PipelineWritePause.
