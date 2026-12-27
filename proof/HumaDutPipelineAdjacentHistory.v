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

From Huma Require Import HumaDutPc.
Import Bus.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.

From Huma Require Import HumaDutLoadCore HumaDutStqWrite.
Import LoadLogic.
From Huma Require Import HumaDutExMulMask.

From Huma Require Import HumaDutMatchFront HumaDutWbRobRetained HumaDutRobDoneEnqueue.
Import MatchFront.

From Huma Require Import HumaDutMatchPipeEdge.
Import ExMulMask.
From Huma Require Import HumaDutNpcDeepJalIbEntry.
Import NpcDeepJalIbEntry.
From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbSelected.
Import NpcDeepJalIbTable NpcDeepJalIbSelected.

From Huma Require Import HumaDutNpcDeepJalIbQueue.
Import NpcDeepJalIbQueue MatchPipeEdge.

From Huma Require Import HumaDutNpcDeepJalIbRank.
Import NpcDeepJalIbRank.
From Huma Require Import HumaDutNpcDeepJalIbCompare.
Import NpcDeepJalIbCompare.
From Huma Require Import HumaDutPipelineLastRob HumaDutPipelineLastIb HumaDutPipelineLastRank
 HumaDutNpcDeepJalIbUnique HumaDutNpcDeepJalIbAgePush HumaDutNpcDeepJalIbEntry HumaDutPipelineTimes HumaDutNpcDeepLifeWindow HumaDutNpcDeepJalIbAgePrefix HumaDutRobDoneEnqueue HumaDutWbRobRetained.
From Huma Require Import HumaDutMatchFtqOrigin HumaDutFrontRetired HumaDutPipelineValid HumaDutMatchDecodeBus
 HumaDutMatchRobPath HumaDutMatchFtqRead HumaDutMatchFtqEdge HumaDutNpcDeepJalIbOrigin
 HumaDutNpcDeepJalIbAgeLive HumaDutNpcDeepJalIbAgeOrigin HumaDutNpcDeepJalIbAgeNext
 HumaDutNpcDeepJalIbAgeDepth HumaDutRobDoneTally.
From Huma Require Import 
 HumaDutFrontPacket HumaDutNpcDeepJalIbAgeTail HumaDutNpcDeepJalIbAgeCapacity HumaDutNpcDeepJalIbEdge.

From Huma Require Import HumaDutNpcDeepJalIbAgePop HumaDutNpcDeepJalIbAgeReduce HumaDutNpcDeepJalIbAgeMatch
 HumaDutNpcDeepJalIbLayout HumaDutNpcDeepJalIbAgeGate HumaDutEdge HumaDutMatchDecodeBus HumaDutStqFastTypeQBPack.
From Huma Require Import HumaDutPipelineAdjacentPosition.
Module PipelineAdjacentHistory.
Import PipelineAdjacentPosition NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext NpcDeepJalIbAgeDepth
 NpcDeepJalIbAgePush NpcDeepJalIbAgePop NpcDeepJalIbAgeCapacity NpcDeepJalIbEdge.
Definition there s a x h l:=
 let st:=cycle s a in let u:=cycle s h in
 (0<h<=a)%nat /\ 0<=x<total st /\ 0<l<push u /\ PipelineAdjacentPosition.row s a x=Some h /\
 (head st+x) mod 64=(tail u+l) mod 64.
Lemma now init env s a x h l:DutTrace.legal init env s a ->
 there s a x h l -> size (cycle s a)<=x ->
 h=a /\ x=size (cycle s a)+l /\ 0<x /\ PipelineAdjacentPosition.row s a (x-1)=Some h.
Proof.
 intros L (A&X&Y&R&E) B.
 destruct (limits _ _ _ _ L ltac:(lia)) as (T&D&Z).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold PipelineAdjacentPosition.row in R. cbn [NpcDeepJalIbQueue.last] in R.
 rewrite (pushed (cycle s a) _ _ H T (conj B (proj2 X))) in R. injection R as <-.
 rewrite T,Z.add_mod_idemp_l in E by lia.
 unfold total in D,X.
 pose proof (Z.div_mod (head (cycle s a)+x) 64 ltac:(lia)) as U.
 pose proof (Z.div_mod (head (cycle s a)+size (cycle s a)+l) 64 ltac:(lia)) as V.
 rewrite E in U.
 split;[reflexivity|]. split;[lia|]. split;[lia|].
 unfold PipelineAdjacentPosition.row. cbn [NpcDeepJalIbQueue.last].
 rewrite (pushed (cycle s a) _ (x-1) H T ltac:(unfold total;lia)). reflexivity.
Qed.
Lemma back init env s a x h l:DutTrace.legal init env s (S a) ->
 there s (S a) x h l -> x<size (cycle s (S a)) ->
 clear (cycle s a)=false /\
 there s a (pop (cycle s a)+x) h l /\
 (0<x -> PipelineAdjacentPosition.row s (S a) (x-1)=PipelineAdjacentPosition.row s a (pop (cycle s a)+x-1)).
Proof.
 intros L (A&X&Y&R&E) B.
 destruct (limits _ _ _ _ L ltac:(lia)) as (T&D&Z).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 set (nxt:=cycle s (S a)) in *. set (st:=cycle s a) in *.
 unfold PipelineAdjacentPosition.row in R. cbn [NpcDeepJalIbQueue.last] in R. fold nxt in R.
 rewrite (apart d nxt x H T D (conj (proj1 X) B)) in R.
 destruct (NpcDeepJalIbQueue.history _ _ _ _ (slot nxt x) _ L ltac:(unfold slot;pose proof (Z.mod_pos_bound (head nxt+x) 64 ltac:(lia));lia) R) as [J _].
 pose proof (transition _ _ _ _ L) as R0. cbv zeta in R0. fold st nxt in R0.
 destruct R0 as [M [_ S0]].
 destruct (MatchDecodeBus.powered (env a) && negb (clear st)) eqn:Run;[|lia].
 split;[exact (proj1 (negb_true_iff _) (proj2 (andb_prop _ _ Run)))|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [e G].
 destruct (limits _ _ _ _ P ltac:(lia)) as [_ [Cap _]]. fold st in Cap. unfold total in Cap.
 pose proof (NpcDeepJalIbAgePush.range st).
 pose proof (proj1 (advance e st G ltac:(lia))) as Q.
 pose proof (fits e st G).
 assert (K:forall y,slot nxt y=slot st (pop st+y)).
 { intro y. unfold slot. rewrite M,Z.add_mod_idemp_l,Z.add_assoc by lia. reflexivity. }
 split.
 - split;[lia|]. split;[unfold total;fold st;lia|]. split;[exact Y|]. split.
   + rewrite K in R. exact R.
   + rewrite M,Z.add_mod_idemp_l,<-Z.add_assoc in E by lia. exact E.
 - intro I. unfold PipelineAdjacentPosition.row at 1. cbn [NpcDeepJalIbQueue.last]. fold nxt.
   rewrite (apart d nxt (x-1) H T D ltac:(lia)),K.
   replace (pop st+(x-1)) with (pop st+x-1) by lia. reflexivity.
Qed.
Lemma previous init env s a x h l:DutTrace.legal init env s a ->
 there s a x h l -> 0<x -> PipelineAdjacentPosition.row s a (x-1)=Some h.
Proof.
 revert x. induction a as [|a IH];intros x L V X;[pose proof (proj1 V);lia|].
 destruct (Z_lt_ge_dec x (size (cycle s (S a)))) as [B|B].
 - destruct (back _ _ _ _ _ _ _ L V B) as (_&V'&E).
   rewrite (E X). pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H].
   pose proof (fits d (cycle s a) H). apply IH;auto;lia.
 - exact (proj2 (proj2 (proj2 (now _ _ _ _ _ _ _ L V ltac:(lia))))).
Qed.
Lemma zero init env s a h l:DutTrace.legal init env s (S a) ->
 there s (S a) 0 h l -> clear (cycle s a)=false /\ there s a (pop (cycle s a)) h l.
Proof.
 intros L V. destruct (Z_lt_ge_dec 0 (size (cycle s (S a)))) as [B|B].
 - destruct (back _ _ _ _ _ _ _ L V B) as (C&D&_). rewrite Z.add_0_r in D;auto.
 - destruct (now _ _ _ _ _ _ _ L V ltac:(lia)) as (_&_&Z&_). lia.
Qed.
End PipelineAdjacentHistory.
