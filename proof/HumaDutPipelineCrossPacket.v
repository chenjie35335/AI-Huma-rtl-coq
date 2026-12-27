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
From Huma Require Import HumaDutPipelineAdjacentRepair HumaDutStqFastTypeQBTime HumaDutStqFastTypeQBPack.

From Huma Require Import HumaDutPipelineAdjacentCursor HumaDutPipelineAdjacentNeighbor HumaDutPipelineAdjacentSeam HumaDutPipelineAdjacentPosition
 HumaDutPipelineAdjacentPredecessor HumaDutPipelineAdjacentBoundary HumaDutStqFastTypeQBBirth
 HumaDutRobDonePhysical HumaDutWbRobGeneration HumaDutCsrIrq HumaDutReadRoute.

From Huma Require Import HumaDutFrontPacket HumaDutNpcDeepJalIbAgeCapacity HumaDutPipelineAdjacentBetween HumaDutPipelineAdjacentEnd HumaDutPipelineAdjacentFlow.

From Huma Require Import HumaDutPipelineAdjacentSequence HumaDutPipelineAdjacentSpan HumaDutPipelineFrontDirection
 HumaDutFrontRetirePc HumaDutMatchDiagJoint HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalRead
 HumaDutStq HumaDutContLast HumaDutWalkNextBareGroup.
Module PipelineCrossPacket.
Import NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext MatchFtqRead PipelineAdjacentRank NpcDeepJalIbAgePop ContGate.

Definition neighbors s a m b n :=
 ((a=b /\ n=S m) \/ ((a<b)%nat /\ n=O /\ exists x,(a<=x<b)%nat /\
 (forall k,(x<k<b)%nat -> pop (cycle s k)=0) /\
 ((x=a /\ pop (cycle s x)=Z.of_nat m+1) \/ clear (cycle s x)=true))).
Definition pair env s j t i :=
 exists a m b n,FrontRetired.route env s t i /\ FrontRetired.route env s j O /\
 MatchRobPath.retired env s t i=Some(a,m) /\ MatchRobPath.retired env s j O=Some(b,n) /\
 StqFastTypeQBPack.lane (cycle s a) m=true /\ StqFastTypeQBPack.lane (cycle s b) n=true /\ neighbors s a m b n.

Definition pair_info env s j t i :=
 exists a m b n,FrontRetired.route env s t i /\ FrontRetired.route env s j O /\
 MatchRobPath.retired env s t i=Some(a,m) /\ MatchRobPath.retired env s j O=Some(b,n) /\
 StqFastTypeQBPack.lane (cycle s a) m=true /\ StqFastTypeQBPack.lane (cycle s b) n=true /\
 ((a=b /\ n=S m) \/ ((a<b)%nat /\ n=O /\
 (((forall k,(a<=k<b)%nat -> running env s k=true) /\ pop (cycle s a)=Z.of_nat m+1 /\
 (forall k,(a<k<b)%nat -> pop (cycle s k)=0)) \/
 exists x,(a<x<b)%nat /\ clear (cycle s x)=true /\
 StqFastTypeQBBirth.slot (cycle s x)=RobPhysical.index (cycle s t) i /\
 forall k,(x<k<b)%nat -> running env s k=true /\ pop (cycle s k)=0))).
Lemma weak env s j t i:pair_info env s j t i -> pair env s j t i.
Proof.
 intros (a&m&b&n&U&V&D&E&Y&Z&G).
 exists a,m,b,n. refine (conj U (conj V (conj D (conj E (conj Y (conj Z _)))))).
 destruct G as [F|(J&M&[(_&P&Q)|(x&X&C&_&R)])].
 - now left.
 - right. split;[exact J|]. split;[exact M|]. exists a. split;[lia|]. split;[exact Q|now left].
 - right. split;[exact J|]. split;[exact M|]. exists x. split;[lia|]. split;[intros;apply R;lia|now right].
Qed.
Definition same_packet s j t i :=
 ftq (cycle s t) i=ftq (cycle s j) O /\
 lane (cycle s j) O=lane (cycle s t) i+1 /\
 cur (cycle s j) O=(cur (cycle s t) i+4) mod 2^32 /\
 NpcDeepJalRead.dir (cycle s t) (ftq (cycle s t) i) (lane (cycle s t) i)=false.

Lemma path init env s j q h : DutTrace.legal init env s j -> (0<h)%nat ->
 MatchFtqOrigin.last_write s j q h -> exists k t p,FrontPacket.path env s j q h k t p.
Proof.
 intros L H W.
 destruct (FrontPacket.origin init env s j q L (ex_intro _ h (conj (conj H (proj1 W)) (proj1 (proj2 W)))))
   as (r&k&t&p&P).
 assert (r=h).
 { pose proof (proj1 (proj2 (proj2 (proj2 P)))) as Y.
   destruct W as (T&D&Z). destruct Y as (T'&D'&Z').
   destruct (Nat.lt_trichotomy r h) as [O|[O|O]];auto.
   - rewrite (Z' h ltac:(lia)) in D. discriminate.
   - rewrite (Z r ltac:(lia)) in D'. discriminate. }
 subst r. now exists k,t,p.
Qed.
Lemma move init env s j a m b n : DutTrace.legal init env s j -> (b<=j)%nat ->
 neighbors s a m b n -> (forall v,(a<=v<b)%nat -> running env s v=true) ->
 cursor s b n=(NpcDeepJalIbAgeNext.head (cycle s a)+Z.of_nat m+1) mod 64.
Proof.
 intros L B [[-> ->]|(J&->&x&X&G&F)] R.
 - unfold cursor. rewrite Nat2Z.inj_succ. f_equal;lia.
 - destruct F as [[-> E]|C].
   + exact (PipelineAdjacentSpan.move _ _ _ _ L a b m ltac:(lia) R E G).
   + specialize (R x X). unfold running in R. rewrite C,andb_false_r in R;discriminate.
Qed.
Lemma interior init env s j t i a m b n h :
 DutTrace.legal init env s j -> (t<j)%nat -> (i<8)%nat ->
 source s t i a m h -> source s j O b n h ->
 MatchFtqOrigin.last_write s t (ftq (cycle s t) i) h ->
 MatchFtqOrigin.last_write s j (ftq (cycle s j) O) h ->
 cursor s b n=(NpcDeepJalIbAgeNext.head (cycle s a)+Z.of_nat m+1) mod 64 -> same_packet s j t i.
Proof.
 intros L J I (H&X&_&_&B&V&Y) (H'&X'&_&_&B'&V'&Y') W W' D.
 pose proof (WbRobRetained.prefix _ _ _ _ t L ltac:(lia)) as Lt.
 destruct (path _ _ _ _ _ _ Lt (proj1 H) W) as (k&u&p&P).
 destruct (path _ _ _ _ _ _ L (proj1 H') W') as (k'&u'&p'&Q).
 pose proof (FrontRetirePc.address _ _ _ _ _ _ _ _ _ Lt I P) as C.
 pose proof (FrontRetirePc.address _ _ _ _ O _ _ _ _ L ltac:(lia) Q) as C'.
 assert (U:u=u').
 { destruct P as (_&_&_&_&A&_&F&_). destruct Q as (_&_&_&_&A'&_&F'&_).
   rewrite A in A'. injection A' as <-. congruence. }
 subst u'.
 rewrite D,<-(Z.add_mod_idemp_l (NpcDeepJalIbAgeNext.head (cycle s a)+Z.of_nat m) 1 64) in Y' by lia. fold (cursor s a m) in Y'.
 rewrite <-Y,Z.add_mod_idemp_l in Y' by lia.
 rewrite (PipelineAdjacentCursor.packed _ _ _ _ _ _ _ _ _ (Z.to_nat (lane (cycle s t) i)) Lt P ltac:(lia) V) in Y'.
 rewrite (PipelineAdjacentCursor.packed _ _ _ _ _ _ _ _ _ (Z.to_nat (lane (cycle s j) O)) L Q ltac:(lia) V') in Y'.
 set (l:=lane (cycle s t) i) in *. set (l':=lane (cycle s j) O) in *.
 assert (E:l'=l+1).
 { pose proof (Z.div_mod (tail (cycle s h)+Z.of_nat (Z.to_nat l')) 64 ltac:(lia)) as R.
   pose proof (Z.div_mod (tail (cycle s h)+Z.of_nat (Z.to_nat l)+1) 64 ltac:(lia)) as R'.
   rewrite Y' in R. lia. }
 split;[congruence|]. split;[exact E|]. split.
 - change (MatchDiagJoint.pc_for (WalkGroup.source (cycle s u)) l=cur (cycle s t) i) in C.
   change (MatchDiagJoint.pc_for (WalkGroup.source (cycle s u)) l'=cur (cycle s j) O) in C'.
   rewrite <-C,<-C',E. unfold MatchDiagJoint.pc_for. rewrite Z.add_mod_idemp_l by lia. f_equal;lia.
 - destruct (Stq.on_trace _ _ _ _ Lt) as (d&G&Z).
   destruct (MatchFtqRead.read d (cycle s t) i G Z I) as (T&K&_).
   pose proof (proj1 (NpcDeepJalWriteHistory.latest _ _ _ _ _ _ _ Lt T K W)) as A.
   replace (Z.to_nat l') with (S (Z.to_nat l)) in V' by lia.
   pose proof (PipelineFrontDirection.earlier _ _ _ _ _ _ _ _ _ (Z.to_nat l) Lt ltac:(lia) P V') as F.
   rewrite Z2Nat.id in F by lia. exact (eq_trans A F).
Qed.
End PipelineCrossPacket.
