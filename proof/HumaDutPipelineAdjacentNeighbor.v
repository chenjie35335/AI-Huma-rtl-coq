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
Module PipelineAdjacentNeighbor.
Import PipelineAdjacentPosition NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext NpcDeepJalIbAgeDepth
 NpcDeepJalIbAgePush NpcDeepJalIbAgePop NpcDeepJalIbAgeCapacity NpcDeepJalIbEdge.

Lemma following init env s a x h l :
 DutTrace.legal init env s a -> (0<h<=a)%nat ->
 0<=x<total (cycle s a) -> 0<=l -> l+1<push (cycle s h) ->
 PipelineAdjacentPosition.row s a x=Some h ->
 (head (cycle s a)+x) mod 64=(tail (cycle s h)+l) mod 64 ->
 x+1<total (cycle s a) /\ PipelineAdjacentPosition.row s a (x+1)=Some h.
Proof.
 revert x. induction a as [|a IH];intros x L A X Y Y1 R E;[lia|].
 destruct (limits _ _ _ _ L ltac:(lia)) as (T&D&Z).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 set (nxt:=cycle s (S a)) in *. set (st:=cycle s a) in *.
 unfold PipelineAdjacentPosition.row in R|-*. cbn [NpcDeepJalIbQueue.last] in R|-*. fold nxt in R|-*.
 destruct (Z_lt_ge_dec x (size nxt)) as [B|B].
 2:{ rewrite (pushed nxt _ x H T ltac:(lia)) in R. injection R as <-.
     fold nxt in E,Y1. rewrite T,Z.add_mod_idemp_l in E by lia.
     unfold total in D,X.
     pose proof (Z.div_mod (head nxt+x) 64 ltac:(lia)) as U.
     pose proof (Z.div_mod (head nxt+size nxt+l) 64 ltac:(lia)) as V.
     rewrite E in U.
     assert (K:size nxt<=x+1<total nxt) by (unfold total;lia).
     rewrite (pushed nxt _ _ H T K). exact (conj (proj2 K) eq_refl). }
 rewrite (apart d nxt x H T D (conj (proj1 X) B)) in R.
 destruct (NpcDeepJalIbQueue.history _ _ _ _ (slot nxt x) _ L ltac:(unfold slot;pose proof (Z.mod_pos_bound (head nxt+x) 64 ltac:(lia));lia) R) as [J _].
 pose proof (transition _ _ _ _ L) as R0. cbv zeta in R0. fold st nxt in R0.
 destruct R0 as [M [_ S0]].
 destruct (MatchDecodeBus.powered (env a) && negb (clear st)) eqn:Run;[|lia].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [e G].
 destruct (limits _ _ _ _ P ltac:(lia)) as [_ [Cap _]]. fold st in Cap. unfold total in Cap.
 pose proof (NpcDeepJalIbAgePush.range st).
 pose proof (proj1 (advance e st G ltac:(lia))) as Q.
 pose proof (fits e st G).
 assert (K:forall y,slot nxt y=slot st (pop st+y)).
 { intro y. unfold slot. rewrite M,Z.add_mod_idemp_l,Z.add_assoc by lia. reflexivity. }

 rewrite K in R. rewrite M,Z.add_mod_idemp_l,<-Z.add_assoc in E by lia.
 destruct (IH (pop st+x) P ltac:(lia) ltac:(unfold total;fold st;lia) Y Y1 R E) as [N I].
 unfold total in N. fold st in N.
 assert (O:x+1<size nxt) by lia.
 rewrite (apart d nxt (x+1) H T D ltac:(lia)),K,Z.add_assoc.
 split;[unfold total;pose proof (NpcDeepJalIbAgePush.range nxt);lia|exact I].
Qed.
Lemma advance_row init env s a h:
 DutTrace.legal init env s (S a) -> (0<a)%nat -> running env s a=true ->
 pop (cycle s a)<total (cycle s a) ->
 PipelineAdjacentPosition.row s a (pop (cycle s a))=Some h ->
 0<total (cycle s (S a)) /\ PipelineAdjacentPosition.row s (S a) 0=Some h.
Proof.
 intros L A W X R.
 destruct (limits _ _ _ _ L ltac:(lia)) as (T&D&Z).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (transition _ _ _ _ L) as V. cbv zeta in V.
 fold (running env s a) in V. rewrite W in V. destruct V as (M&_&C).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [e G].
 destruct (limits _ _ _ _ P A) as [_ [Cap _]]. unfold total in Cap,X.
 pose proof (NpcDeepJalIbAgePush.range (cycle s a)).
 pose proof (proj1 (advance e (cycle s a) G ltac:(lia))) as Q.
 split;[unfold total;pose proof (NpcDeepJalIbAgePush.range (cycle s (S a)));lia|].
 unfold PipelineAdjacentPosition.row at 1. cbn [NpcDeepJalIbQueue.last].
 rewrite (apart d (cycle s (S a)) 0 H T D ltac:(lia)).
 unfold slot. rewrite M,Z.add_0_r,Z.mod_mod by lia. exact R.
Qed.
Lemma continuous init env s a b h:
 DutTrace.legal init env s b -> (0<a<b)%nat ->
 (forall k,(a<=k<b)%nat -> running env s k=true) ->
 (forall k,(a<k<b)%nat -> pop (cycle s k)=0) ->
 pop (cycle s a)<total (cycle s a) ->
 PipelineAdjacentPosition.row s a (pop (cycle s a))=Some h ->
 0<total (cycle s b) /\ PipelineAdjacentPosition.row s b 0=Some h.
Proof.
 induction b as [|b IH];intros L A R G X P;[lia|].
 apply (advance_row _ _ _ _ _ L ltac:(lia) (R b ltac:(lia))).
 all:destruct (Nat.eq_dec a b) as [->|I];[assumption|];
 rewrite (G b ltac:(lia));destruct (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) ltac:(intros;apply R;lia) ltac:(intros;apply G;lia) X P);assumption.
Qed.
End PipelineAdjacentNeighbor.
