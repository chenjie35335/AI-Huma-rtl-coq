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

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineWriteSpell HumaDutStqFastTypeQPlain.
Import PipelineWriteSpell.
From Huma Require Import HumaDutPipelineWriteContest HumaDutLdOwnerUpdate.
Import PipelineWriteContest.
From Huma Require Import HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutPipelineWriteEight.

From Huma Require Import HumaDutPipelineWriteCount.

From Huma Require Import HumaDutPipelineWriteRun.
From Huma Require Import HumaDutPipelineWriteBacklog HumaDutPipelineWriteStart HumaDutPipelineWriteFetch HumaDutPipelineWriteService.
Import PipelineWriteRun PipelineWriteBacklog PipelineWriteStart.

From Huma Require Import HumaDutPipelineWriteHorizon HumaDutPipelineWriteBlocks.
Module PipelineWriteLatency.
Import PipelineWriteBlocks.
Definition pressure s u a i:=
 (a+4-u<expense s u a i+tally s (S u) (a+4-u))%nat /\
 forall n,(expense s u a i*n<=a+4-u)%nat ->
 exists j,(u<j /\ j+n<=a+5)%nat /\ delayed s j n.
Lemma ordinary s u a i:pressure s u a i -> (i<17)%nat ->
 forall n,((i-13)*n<=a+4-u)%nat ->
 exists j,(u<j /\ j+n<=a+5)%nat /\ delayed s j n.
Proof.
 intros [_ W] I n T. apply W. unfold expense,shared.
 assert (E:Nat.eqb i 17=false) by (apply Nat.eqb_neq;lia).
 rewrite E. cbn [andb].
 assert (R:forall xs:list nat,filter (fun _=>false) xs=[]) by (induction xs;[reflexivity|exact IHxs]).
 rewrite R. cbn [List.length]. now rewrite Nat.mul_0_r,Nat.add_0_r.
Qed.
Theorem required init env s h q i l p t u k:DutTrace.legal init env s h ->
 StqFastTypeQPlain.no_atomic s h -> 0<=q<64 -> (14<=i<18 /\ 14<=l<18 /\ k<=u<t /\ t<p<=h)%nat ->
 PipelineWriteSpell.blocked env s i q k p -> claimed env s l q p -> LdOwnerUpdate.allocated (fst(s t)) q=true ->
 flag (fst(s u)) 89879=true ->
 exists a f b,first s u a /\ PipelineWriteFetch.trace s u a f b /\ (a+3<=t)%nat /\
 (PipelineWriteCount.need s u q<=List.length (PipelineWriteService.cycles s q a t)<=6*(t-a-2))%nat /\
 pressure s u a i.
Proof.
 intros L N Q T B C A G.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u L ltac:(lia))) as [d H].
 assert (Y:NpcDeepLdFlush.killed (fst(s u)) q=true).
 { rewrite (proj1 (proj2 (NpcDeepLdFlush.alive_reset _ _ H _ Q))),G. reflexivity. }
 pose proof (PipelineWriteEight.duration _ _ _ _ q i l p t u k L N Q ltac:(lia) B C A Y) as J.
 pose proof (proj2 (proj2 (proj2 (proj2 B)) (S u) ltac:(lia))) as P.
 destruct (PipelineWriteService.limit _ _ _ _ q u t L N Q ltac:(lia) P A Y) as (a&f&b&D&R&X&O).
 exists a,f,b. refine (conj D (conj R (conj X (conj O _)))).
 pose proof (proj1 D) as Z.
 pose proof (PipelineWriteHorizon.bound _ _ _ _ u a L N G P D i q k p ltac:(lia) B) as W.
 pose proof (charge s u a i ltac:(lia) W) as U.
 split;[exact U|]. intros n M.
 destruct (streak s (S u) (a+4-u)%nat (expense s u a i) n (conj M U)) as (j&E&V).
 exists j. split;[lia|]. exact (consequence _ _ _ _ j n L ltac:(lia) V).
Qed.
End PipelineWriteLatency.
