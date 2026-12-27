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
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutStqFastTypeQBNoKill.

From Huma Require Import HumaDutFrontFlow HumaDutFrontCarryValid HumaDutFrontCount HumaDutIqCount
 HumaDutMatchHold HumaDutMatchFront HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqHeld
 HumaDutNpcDeepJalIqTruncate HumaDutNpcDeepJalIbRank HumaDutNpcDeepJalIbQueue
 HumaDutNpcDeepJalIbAgeNext HumaDutNpcDeepJalIbAgeDepth HumaDutNpcDeepJalIbAgeTail
 HumaDutStqFastTypeQBPack.
Import MatchFront.

From Huma Require Import HumaDutPipelineWriteFront HumaDutFrontCountEdge HumaDutIqCountEdge
 HumaDutFrontValid HumaDutNpcDeepJalIbAgePop.
Import PipelineWriteFront.

From Huma Require Import HumaDutPipelineWriteEmpty.
Import PipelineWriteEmpty NpcDeepJalIbAgeDepth NpcDeepJalIbAgeNext.

Module PipelineWriteSilence.
Definition quiet st:=size st=0 /\ IqCount.size st=0 /\ FrontCount.size st=0 /\
 (forall i,(i<8)%nat -> NpcDeepJalIbRank.on st i=false).
Lemma next init env s j:DutTrace.legal init env s (S j) ->
 size (cycle s j)=0 -> (forall i,(i<8)%nat -> NpcDeepJalIbRank.on (cycle s j) i=false) ->
 IqCount.count (cycle s j)=0 -> FrontCount.count (cycle s j)=0 -> quiet (cycle s (S j)).
Proof.
 intros L S0 O A B. destruct (Frame.at_edge _ _ _ _ L) as [e H].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d D].
 pose proof (zero _ O) as Z. pose proof (NpcDeepJalIbAgePop.fits d (cycle s j) D) as W.
 rewrite S0,Z in W. pose proof (proj2 (proj2 (transition _ _ _ _ L))) as Y0.
 unfold depth in Y0. rewrite S0,Z,(Z.le_antisymm _ _ (proj2 W) (proj1 W)) in Y0.
 pose proof (proj1 (IqCountEdge.transition _ _ _ _ L)) as X.
 pose proof (proj1 (FrontCountEdge.transition _ _ _ _ L)) as Y.
 unfold cycle in A,B. rewrite A in X. rewrite B in Y.
 assert (U:IqCount.size (cycle s (S j))=0) by (unfold cycle;rewrite X;destruct (MatchDecodeBus.powered _);reflexivity).
 assert (V:FrontCount.size (cycle s (S j))=0) by (unfold cycle;rewrite Y;destruct (MatchDecodeBus.powered _);reflexivity).
 split;[rewrite Y0;destruct (MatchDecodeBus.powered _ && _);reflexivity|].
 split;[exact U|]. split;[exact V|]. intros i I.
 unfold NpcDeepJalIbRank.on. rewrite (NpcDeepJalIqHeld.choice _ (cycle s (S j)) (Z.of_nat i) H ltac:(lia)).
 destruct (MatchHold.ready _) eqn:R.
 - pose proof (proj1 (FrontFlow.transfer e (cycle s (S j)) H)) as E.
   unfold IqCount.take in E. rewrite U,Z.eqb_refl,andb_false_r in E.
   pose proof (proj1 (FrontFlow.split_send e (cycle s (S j)) H)) as F. rewrite <- E,andb_false_r in F.
   destruct (flag _ (NpcDeepJalIqStop.fresh (Z.of_nat i))) eqn:T;[|reflexivity].
   pose proof (NpcDeepJalIqTruncate.enabled _ _ H (Z.of_nat i) ltac:(lia) T) as T0.
   exact (False_rect _ (proj2 (FrontCarryValid.accepted _ _ H T0 F) V)).
 - destruct (flag (env j) 2) eqn:P.
   + rewrite (NpcDeepJalIqHeld.stored _ _ _ _ (Z.of_nat i) L ltac:(lia) P). exact (O i I).
   + rewrite (FrontValid.disconnected _ _ _ _ L P). apply Z.bits_0.
Qed.

Lemma restart init env s u:DutTrace.legal init env s (S(S u)) ->
 MatchDecodeBus.powered (env u)=true -> ~StqFastTypeQBNoKill.steady (cycle s u) ->
 quiet (cycle s (S(S u))).
Proof.
 intros L P F. pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ K)) as [e E].
 destruct (clear (cycle s u)) eqn:G;[|exfalso;exact (F (NpcDeepJalIbAgeTail.normal _ _ E G))].
 destruct (FrontCount.clear (cycle s (S u))) eqn:C;[|exfalso;exact (F (prior _ _ _ _ K P C))].
 pose proof (proj2 (proj2 (transition _ _ _ _ K))) as X. rewrite G,P in X.
 destruct (clean _ _ H C) as [A B]. exact (next _ _ _ _ L X (fun i=>inactive _ _ i H C) A B).
Qed.
Lemma step init env s j:DutTrace.legal init env s (S j) -> quiet (cycle s j) ->
 IqCount.push (cycle s j)=false -> quiet (cycle s (S j)).
Proof.
 intros L [S0 [U [V O]]] A.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (proj1 (FrontFlow.transfer d (cycle s j) H)) as E.
 unfold IqCount.take in E. rewrite U,Z.eqb_refl,andb_false_r in E.
 pose proof (proj2 (FrontFlow.split_send d (cycle s j) H)) as F. rewrite <- E in F.
 apply (next _ _ _ _ L S0 O).
 - unfold IqCount.count,IqCount.take. rewrite U,A,Z.eqb_refl,andb_false_r. destruct (IqCount.clear _);reflexivity.
 - unfold FrontCount.count,FrontCount.take. rewrite V,F,Z.eqb_refl,andb_false_r. destruct (FrontCount.clear _);reflexivity.
Qed.
Lemma prior_packet init env s u r i:DutTrace.legal init env s r ->
 MatchDecodeBus.powered (env u)=true -> ~StqFastTypeQBNoKill.steady (cycle s u) ->
 (u+2<=r /\ i<8)%nat -> StqFastTypeQBPack.lane (cycle s r) i=true ->
 exists a,(u+2<=a<r)%nat /\ IqCount.push (cycle s a)=true.
Proof.
 intros L P F [U I] V.
 assert (X: quiet (cycle s r) \/ exists a,(u+2<=a<r)%nat /\ IqCount.push (cycle s a)=true).
 { clear V. induction r as [|r IH];[lia|].
   destruct (Nat.eq_dec (S r) (S(S u))) as [E|E].
   { left. rewrite E in L |- *. exact (restart _ _ _ _ L P F). }
   destruct (IH (DutEdge.previous _ _ _ _ L) ltac:(lia)) as [Q|(a&T&A)].
   - destruct (IqCount.push (cycle s r)) eqn:G.
     + right. exists r. split;[lia|exact G].
     + left. exact (step _ _ _ _ L Q G).
   - right. exists a. split;[lia|exact A]. }
 destruct X as [[B [_ [_ O]]]|X];[|exact X].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (room d (cycle s r) H _ I V) as W.
 unfold real in W. rewrite B,(zero _ O) in W. destruct (NpcDeepJalIbQueue.bypass _) in W;lia.
Qed.
End PipelineWriteSilence.
