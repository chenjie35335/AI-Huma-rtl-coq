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

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutNpcDeepLdKeep.

From Huma Require Import HumaDutPipelineWriteContest HumaDutLdOwnerUpdate.
Import PipelineWriteContest.
From Huma Require Import HumaDutNpcDeepLdAg HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutStqFastTypeQBNoKill HumaDutNpcDeepLdProtect HumaDutRobDoneOffers
 HumaDutNpcDeepLdIqSources HumaDutPipelineWriteGap HumaDutNpcDeepLdState.
Module PipelineWriteCool.
Lemma blocked_after init env s t q :
 DutTrace.legal init env s (S t) -> 0<=q<64 ->
 LdOwnerUpdate.allocated (fst(s(S t))) q=true ->
 NpcDeepLdFlush.killed (fst(s t)) q=false.
Proof.
 intros L Q V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (NpcDeepLdIqSources.allocated _ _ H _ Q V) as (m&[[M A] _]&_).
 pose proof (proj1 (proj1 (RobOffers.eligible _ _ H _ M A))) as E.
 destruct (StqFastTypeQBNoKill.clear_path _ _ _ _ _ L M E) as [F G].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [e J].
 apply (NpcDeepLdProtect.safe _ _ J _ Q F). intros K. congruence.
Qed.
Lemma timing init env s h q l p t u : DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 0<=q<64 -> (14<=l<18 /\ u<t<p /\ p<=h)%nat ->
 claimed env s l q p -> LdOwnerUpdate.allocated (fst(s t)) q=true ->
 NpcDeepLdFlush.killed (fst(s u)) q=true -> (u+2<=t /\ t+3<=p)%nat.
Proof.
 intros L N Q T C A K.
 split.
 - destruct (Nat.eq_dec (S u) t) as [<-|D];[|lia].
   rewrite (blocked_after _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia)) Q A) in K. discriminate K.
 - pose proof (proj1 (dc _ _ _ _ L N l q p ltac:(lia) Q C)) as X.
   apply (PipelineWriteGap.delay _ _ _ _ L N q t p Q ltac:(lia) A).
   unfold NpcDeepLdAg.sent,NpcDeepLdState.busy. unfold NpcDeepLdKeep.state in X. rewrite X. reflexivity.
Qed.
End PipelineWriteCool.
