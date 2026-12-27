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
Module PipelineAdjacentBetween.
Import PipelineAdjacentPosition NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext NpcDeepJalIbAgeDepth
 NpcDeepJalIbAgePush NpcDeepJalIbAgePop NpcDeepJalIbAgeCapacity NpcDeepJalIbEdge.


Definition consecutive env s a r:=(a<r)%nat /\
 (forall k,(a<=k<r)%nat -> running env s k=true) /\
 (forall k,(a<k<r)%nat -> push (cycle s k)=0).
Definition next env s a x r:=
 (x<total (cycle s a) /\ PipelineAdjacentPosition.row s a x=Some r) \/
 (x=total (cycle s a) /\ consecutive env s a r).
Lemma new init env s a x r:DutTrace.legal init env s a -> (0<a)%nat ->
 size (cycle s a)<=x<total (cycle s a) -> PipelineAdjacentPosition.row s a x=Some r -> a=r.
Proof.
 intros L A X V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (limits _ _ _ _ L A)) as T.
 unfold PipelineAdjacentPosition.row in V. cbn [NpcDeepJalIbQueue.last] in V.
 rewrite (pushed (cycle s a) _ _ H T X) in V. now injection V.
Qed.
Lemma pull init env s a x r:
 DutTrace.legal init env s (S a) -> (0<a)%nat -> running env s a=true ->
 0<=x<=size (cycle s (S a)) -> next env s (S a) x r ->
 next env s a (pop (cycle s a)+x) r /\ (x<size (cycle s (S a)) -> pop (cycle s a)+x<total (cycle s a)).
Proof.
 intros L A Run X V.
 destruct (limits _ _ _ _ L ltac:(lia)) as (T&D&Z).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (transition _ _ _ _ L) as M. cbv zeta in M. fold (running env s a) in M.
 rewrite Run in M. destruct M as [M [_ S0]].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [e G].
 destruct (limits _ _ _ _ P A) as [_ [Cap _]]. unfold total in Cap.
 set (nxt:=cycle s (S a)) in *. set (st:=cycle s a) in *.
 pose proof (NpcDeepJalIbAgePush.range st).
 pose proof (proj1 (advance e st G ltac:(lia))) as Q.
 assert (Y:total st=pop st+size nxt) by (unfold total;lia).
 split;[|fold st;lia].
 destruct V as [[B R]|[B [I [F U]]]];fold nxt in B.
 - destruct (Z_lt_ge_dec x (size nxt)) as [C|C].
   + left. split;[fold st;lia|].
     unfold PipelineAdjacentPosition.row in R. cbn [NpcDeepJalIbQueue.last] in R. fold nxt in R.
     rewrite (apart d nxt x H T D ltac:(lia)) in R.
     assert (K:slot nxt x=slot st (pop st+x)).
     { unfold slot. rewrite M,Z.add_mod_idemp_l,Z.add_assoc by lia. reflexivity. }
     rewrite K in R. exact R.
   + assert (V:S a=r) by exact (new _ _ _ _ x _ L ltac:(lia) ltac:(fold nxt;lia) R).
     subst r. right. split;[fold st;lia|]. split;[lia|]. split;[intros k K;replace k with a by lia;exact Run|intros;lia].
 - pose proof (NpcDeepJalIbAgePush.range nxt).
   unfold total in B. right. split;[fold st;lia|]. split;[lia|]. split.
   + intros k K. destruct (Nat.eq_dec k a) as [->|D0];[exact Run|apply F;lia].
   + intros k K. destruct (Nat.eq_dec k (S a)) as [->|D0];[fold nxt;lia|apply U;lia].
Qed.
Lemma at_head init env s a b r:
 DutTrace.legal init env s b -> (0<a<b)%nat ->
 (forall k,(a<=k<b)%nat -> running env s k=true) ->
 (forall k,(a<k<b)%nat -> pop (cycle s k)=0) ->
 next env s b 0 r -> next env s a (pop (cycle s a)) r.
Proof.
 induction b as [|b IH];intros L A Run G V;[lia|].
 pose proof (proj2 (proj2 (limits _ _ _ _ L ltac:(lia)))) as W.
 pose proof (proj1 (pull _ _ _ _ 0 _ L ltac:(lia) (Run b ltac:(lia)) ltac:(lia) V)) as Y.
 rewrite Z.add_0_r in Y. destruct (Nat.eq_dec a b) as [->|D];[exact Y|].
 rewrite (G b ltac:(lia)) in Y.
 exact (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) ltac:(intros;apply Run;lia) ltac:(intros;apply G;lia) Y).
Qed.
Lemma gap init env s a x h r:
 DutTrace.legal init env s a -> (0<h<=a)%nat -> h<>r ->
 0<=x<total (cycle s a) -> PipelineAdjacentPosition.row s a x=Some h ->
 next env s a (x+1) r -> consecutive env s h r.
Proof.
 revert x. induction a as [|a IH];intros x L A D X R V;[lia|].
 destruct (Z_lt_ge_dec x (size (cycle s (S a)))) as [B|B].
 2:{ assert (S a=h) by exact (new _ _ _ _ x _ L ltac:(lia) ltac:(lia) R).
     subst h. destruct V as [[M E]|[_ C]];[|exact C].
     exfalso. apply D. exact (new _ _ _ _ (x+1) _ L ltac:(lia) ltac:(lia) E). }
 assert (Run:running env s a=true).
 { pose proof (transition _ _ _ _ L) as M. cbv zeta in M. fold (running env s a) in M.
   destruct (running env s a);[reflexivity|lia]. }
 assert (Y:(0<a)%nat).
 { destruct a;[|lia]. unfold running in Run. rewrite (begin_reset _ _ _ _ L) in Run;discriminate. }
 destruct (pull _ _ _ _ x h L Y Run ltac:(lia) (or_introl (conj (proj2 X) R))) as [[[M F]|[M _]] U];[|specialize (U B);lia].
 pose proof (proj1 (pull _ _ _ _ (x+1) _ L Y Run ltac:(lia) V)) as T. rewrite Z.add_assoc in T.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H]. pose proof (fits d (cycle s a) H).
 pose proof (proj1 (NpcDeepJalIbQueue.history _ _ _ _ (slot (cycle s a) (pop (cycle s a)+x)) h L
   ltac:(unfold slot;pose proof (Z.mod_pos_bound (head (cycle s a)+(pop (cycle s a)+x)) 64 ltac:(lia));lia) F)).
 exact (IH (pop (cycle s a)+x) P ltac:(lia) D ltac:(lia) F T).
Qed.
End PipelineAdjacentBetween.
