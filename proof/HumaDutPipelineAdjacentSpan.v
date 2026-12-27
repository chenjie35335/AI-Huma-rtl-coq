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
From Huma Require Import HumaDutPipelineAdjacentLane HumaDutPipelineAdjacentRank HumaDutPipelineAdjacentOrigin
 HumaDutPipelineAdjacentRob HumaDutPipelineRetired HumaDutStqFastTypeQBSpan HumaDutStqFastTypeQBOrder
 HumaDutStqFastTypeQBDispatchOrder HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQNoA
 HumaDutNpcDeepJalIbAgePop HumaDutNpcDeepJalIbAgeTail HumaDutContNextGate.
Module PipelineAdjacentSpan.
Import NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext MatchFtqRead PipelineAdjacentRank.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Hypothesis L:DutTrace.legal init env s j.
Lemma birth i a m:FrontRetired.route env s j i ->
 MatchRobPath.retired env s j i=Some (a,m) ->
 exists h,span env s h a /\ MatchFtqOrigin.last_write s j (ftq (cycle s j) i) h.
Proof.
 intros (b&n&h&q&R&(N&Y&Z)&O&P&T) A.
 rewrite A in R. injection R as E F. subst b n.
 destruct (MatchRobPath.bounds _ _ _ _ _ _ A) as [M B].
 pose proof (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) as K.
 destruct (FrontRetired.select _ _ _ _ _ _ _ K M O N) as (l&H&G&V&W&C).
 rewrite C in Y. change (word (cycle s h) 255825=ftq (cycle s j) i) in Y.
 destruct (PipelineRetired.source _ _ _ _ _ _ _ L A) as (t&U&D&X).
 destruct (NpcDeepJalIbAgeOrigin.available _ _ _ t m a
   (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) D X) as (g&p&Q&J).
 rewrite O in Q. injection Q as E F. subst g p.
 exists h. split;[exact J|]. rewrite <-Y. split;[lia|exact (conj W T)].
Qed.
Lemma awake i a m b n:
 FrontRetired.route env s j i -> FrontRetired.route env s j (S i) ->
 ftq (cycle s j) i=ftq (cycle s j) (S i) ->
 MatchRobPath.retired env s j i=Some(a,m) -> MatchRobPath.retired env s j (S i)=Some(b,n) ->
 forall v,(a<=v<b)%nat -> running env s v=true.
Proof.
 intros R S0 F A B.
 destruct (birth _ _ _ R A) as (h&[X _]&H&W&T).
 destruct (birth _ _ _ S0 B) as (k&[_ Y]&K&V&U).
 rewrite F in W,T.
 assert (h=k).
 { destruct (Nat.lt_trichotomy h k) as [J|[J|J]];auto.
   - specialize (T k ltac:(lia)). congruence.
   - specialize (U h ltac:(lia)). congruence. }
 subst k. intros v G. apply Y. lia.
Qed.
Lemma safe a b t n:(t<=j)%nat -> (0<t)%nat -> RobEnqueue.active (cycle s t) n ->
 rename_time env s t=Some b -> (forall v,(a<=v<b)%nat -> running env s v=true) ->
 StqFastTypeQBNoKill.safe env s a t.
Proof.
 intros T J V B W v P.
 destruct (Nat.lt_ge_cases v b) as [D|D].
 - pose proof (andb_prop _ _ (W v ltac:(lia))) as [F C]. apply negb_true_iff in C.
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ v L ltac:(lia))) as [d H].
   exact (conj F (NpcDeepJalIbAgeTail.normal _ _ H C)).
 - exact (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L T) J V B v ltac:(lia)).
Qed.
Lemma move a b m:(a<b<=j)%nat ->
 (forall v,(a<=v<b)%nat -> running env s v=true) ->
 NpcDeepJalIbAgePop.pop (cycle s a)=Z.of_nat m+1 ->
 (forall v,(a<v<b)%nat -> NpcDeepJalIbAgePop.pop (cycle s v)=0) ->
 cursor s b O=(head (cycle s a)+Z.of_nat m+1) mod 64.
Proof.
 induction b as [|b IH];intros X R M V;[lia|].
 pose proof (proj1 (transition _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S b) L ltac:(lia)))) as H.
 fold (running env s b) in H. rewrite (R b ltac:(lia)) in H.
 unfold cursor. rewrite H,Z.add_0_r,Z.mod_mod by lia.
 destruct (Nat.eq_dec a b) as [->|E].
 - now rewrite M,Z.add_assoc.
 - rewrite (V b ltac:(lia)), Z.add_0_r.
   specialize (IH ltac:(lia) ltac:(intros v Y;apply R;lia) M ltac:(intros v Y;apply V;lia)).
   unfold cursor in IH. now rewrite Z.add_0_r in IH.
Qed.
End Trace.
Theorem pair init env s j i:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j -> (i<7)%nat -> ContGate.rst (cycle s j)=true ->
 ContGate.active (cycle s j) (S i)=true -> ftq (cycle s j) i=ftq (cycle s j) (S i) ->
 exists a m b n,FrontRetired.route env s j i /\ FrontRetired.route env s j (S i) /\
 MatchRobPath.retired env s j i=Some(a,m) /\ MatchRobPath.retired env s j (S i)=Some(b,n) /\
 cursor s b n=(head (cycle s a)+Z.of_nat m+1) mod 64.
Proof.
 intros L N I R A F.
 destruct (PipelineAdjacentRob.pair _ _ _ _ i L N ltac:(lia) R A) as (t&m&u&n&P&Q&O).
 destruct (PipelineAdjacentOrigin.from_slot _ _ _ _ L N i _ _ ltac:(lia) P) as [V (a&X&D)].
 destruct (PipelineAdjacentOrigin.from_slot _ _ _ _ L N (S i) _ _ ltac:(lia) Q) as [W (b&Y&E)].
 exists a,m,b,n. refine (conj V (conj W (conj D (conj E _)))).
 pose proof (proj1 (proj1 P)) as T. pose proof (proj1 (proj1 Q)) as U.
 pose proof (proj1 (StqFastTypeQBDispatchOrder.ordered _ _ _ _ (S t) m (S u) n _ _ L
   ltac:(lia) ltac:(lia) (proj1 (proj2 P)) (proj1 (proj2 Q)) X Y)
   ltac:(unfold StqFastTypeQBOrder.younger,PipelineAdjacentRob.relation in *;lia)) as Z.
 unfold StqFastTypeQBOrder.younger in Z.
 destruct (Nat.eq_dec a b) as [J|J].
 - subst b. pose proof (PipelineAdjacentLane.same _ _ _ _ _ _ _ _ _ _ _ L P Q O X Y) as G.
   unfold cursor. rewrite G,Nat2Z.inj_succ. f_equal. lia.
 - pose proof (awake _ _ _ _ L _ _ _ _ _ V W F D E) as H.
   pose proof (safe _ _ _ _ L a b (S u) n ltac:(lia) ltac:(lia) (proj1 (proj2 Q)) Y H) as S0.
   destruct (PipelineAdjacentLane.cross _ _ _ _ _ _ _ _ _ _ _ _ L P Q O X Y ltac:(lia) S0) as (C&G&->).
   pose proof (MatchRobPath.bounds _ _ _ _ _ _ E) as B.
   exact (move _ _ _ _ L a b m ltac:(lia) H C G).
Qed.
End PipelineAdjacentSpan.
