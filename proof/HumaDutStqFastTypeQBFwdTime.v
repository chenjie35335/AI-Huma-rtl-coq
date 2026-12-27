From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.

From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStqDataForward HumaDutStqDataMerge.
Import StqDataMerge StqDataForward.
From Huma Require Import HumaDutArbHistory.
From Huma Require Import HumaDutArbResults HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobExclusive
 HumaDutStqDataTag.
Import LoadLogic.

From Huma Require Import HumaDutStqFastPath HumaDutStqFastTypeQBFwdRoute HumaDutStqFastHistory
 HumaDutStateNextProducer HumaDutCsrPathPendingSource HumaDutArbProducer
 HumaDutStqFastTypeQBDProducer.
Module StqFastTypeQBFwdTime.

Import StqFastTypeQBFwdRoute StqFastHistory.
(* Only tag conflicts matter. The read can be delayed by a registered
   forward from the preceding beat when there is no immediate forward. *)
Definition busy st a := exists n z, StateNextProducer.issued st n a z.
Definition single st a :=
 (forall n z, ~ StateNextProducer.mem_result st n a z) /\
 forall w l r w' l' r', In (w,(l,r)) WbRob.mapping -> In (w',(l',r')) WbRob.mapping ->
 WbRobPacket.sent st w=true -> WbRobPacket.sent st w'=true ->
 WbRob.regtag st w=a -> WbRob.regtag st w'=a -> r'=r.
Definition window (s:nat->IFF) k a t :=
 (forall p, (k<=p<t)%nat -> busy (fst(s p)) a -> p=k /\ fast (fst(s k)) a=true) /\
 (fast (fst(s k)) a=true -> single (fst(s k)) a /\
   forall p,k=S p -> ~ busy (fst(s p)) a).
Lemma origin init env s k a l r :
 DutTrace.legal init env s k -> a<>0 -> In (l,r) WbRobExclusive.routes ->
 ArbResults.hit (fst(s k)) a l r=true -> busy (fst(s k)) a.
Proof.
 intros L NZ M T.
 destruct (CsrPathPendingSource.source _ _ _ _ _ _ _ L NZ M T) as [(w&W&X&Y)|(n&z&B)].
 - eexists _,_. left. exists w,l,r. exact (conj W (conj X (conj Y (conj eq_refl eq_refl)))).
 - exists n,z. now right.
Qed.
Lemma immediate init env s k a t c :
 DutTrace.legal init env s t -> (k<t)%nat -> a<>0 ->
 window s k a t -> fast (fst(s k)) a=true ->
 grant (fst(s k)) c -> StqDataMerge.hit (fst(s k)) a c=true ->
 winner s k t a c.
Proof.
 intros L B NZ [Y J] F (w&l&r&M&C&D) G.
 exists w,l,r. split;[exact M|]. split;[exact C|]. split;[exact D|].
 intros p l' r' P I T.
 pose proof (StqDataTag.prefix _ _ _ _ p L ltac:(lia)) as U.
 destruct (Y p P (origin _ _ _ _ _ _ _ U NZ I T)) as [-> _]. split;[reflexivity|].
 destruct (J F) as [[A R] _].
 destruct (CsrPathPendingSource.source _ _ _ _ _ _ _ U NZ I T) as [(w'&M'&D'&Q)|(n&z&X)].
 - destruct (Frame.at_edge _ _ _ _ U) as [d H].
   exact (R _ _ _ _ _ _ M M' D D' (proj1 (StqFastPath.packet _ _ _ _ _ _ _ H M C G)) Q).
 - contradiction (A n z X).
Qed.
Lemma stable init env s k a t :
 DutTrace.legal init env s t -> (k<t)%nat -> a<>0 -> active s k t ->
 window s k a t -> fast (fst(s k)) a=false -> StqDataTag.stable s a k t.
Proof.
 intros L B NZ A [Y _] F [|p] P;[lia|]. cbn [ArbHistory.event].
 rewrite (A (S p) ltac:(lia)). apply ArbProducer.silent.
 pose proof (StqDataTag.prefix _ _ _ _ p L ltac:(lia)) as U.
 destruct (Frame.at_edge _ _ _ _ U) as [d H].
 apply (proj2 (ArbResults.quiet _ _ _ H)).
 destruct (ArbResults.results _ _) as [|z zs] eqn:E;[reflexivity|].
 assert (X:In z (ArbResults.results (fst(s p)) a)) by (rewrite E;now left).
 destruct (WbRobExclusive.from_lane _ _ _ _ _ X) as (l&r&I&T&_).
 destruct (Y p ltac:(lia) (origin _ _ _ _ _ _ _ U NZ I T)). congruence.
Qed.
Theorem transfer init env s k a t w :
 DutTrace.legal init env s t -> (k<t)%nat -> a<>0 -> active s k t ->
 flag (fst(s k)) PhysicalGuard.running=true -> flag (fst(s k)) 89879=false ->
 eligible (fst(s k)) a -> window s k a t -> StqFastTypeQBDProducer.writes s k a w t.
Proof.
 intros L B NZ A R F D Y. unfold StqFastTypeQBDProducer.writes.
 destruct (fast _ _) eqn:G;[|exact (stable _ _ _ _ _ _ L B NZ A Y G)].
 split.
 - intros c I X. destruct (Frame.at_edge _ _ _ _ (StqDataTag.prefix _ _ _ _ k L ltac:(lia))) as [d H].
   exact (immediate _ _ _ _ _ _ _ L B NZ Y G (route _ _ _ _ H R F D I X) X).
 - intros c I X p l r K _ M T. exfalso.
   exact (proj2 (proj2 Y G) p K (origin _ _ _ _ _ _ _
    (StqDataTag.prefix _ _ _ _ p L ltac:(lia)) NZ M T)).
Qed.
End StqFastTypeQBFwdTime.
