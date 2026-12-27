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
From Huma Require Import HumaDutPipelineAdjacentSpan HumaDutPipelineAdjacentFlow HumaDutPipelineAdjacentHit
 HumaDutPipelineAdjacentMiss HumaDutPipelineAdjacentCorrection HumaDutPipelineAdjacentCleared
 HumaDutPipelineAdjacentPredict HumaDutNpcDeepRecord HumaDutNpcNextOrigin HumaDutNpc
 HumaDutFrontPacket HumaDutNpcDeepJalIbAgeGate HumaDutNpcDeepJalIbAgeCapacity
 HumaDutNpcDeepJalIbAgeLaunch HumaDutNpcDeepJalIbEdge HumaDutEdge.
Module PipelineAdjacentRestart.
Import NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext NpcDeepJalIbAgeDepth NpcDeepJalIbAgePush
 NpcDeepJalIbAgePop NpcDeepJalIbAgeCapacity MatchFtqRead PipelineAdjacentPosition
 WbRobRetained PipelineAdjacentFlow ContGate.
Lemma blocked d st:observed d st -> flag st 236994=true -> push st=0.
Proof.
 intros H M. pose proof (NpcDeepJalIbAgePush.range st) as P.
 destruct (Z.eq_dec (push st) 0);[assumption|].
 pose proof (written d st 0 H ltac:(lia)) as D.
 assert (B:(address st 0<64)%nat) by (unfold address;pose proof (Z.mod_pos_bound (word st 249999+0) 64 ltac:(lia));lia).
 pose proof (proj2 (NpcDeepJalIbAgeGate.granted _ _ H
      (NpcDeepJalIbAgeTail.trigger _ _ _ H B D))) as V. congruence.
Qed.
Lemma empty init env s x:DutTrace.legal init env s (S x) ->
 clear (cycle s x)=true ->
 size (cycle s (S x))=0 /\ NpcDeepJalIbAgeNext.head (cycle s (S x))=0 /\ NpcDeepJalIbAgeNext.tail (cycle s (S x))=0.
Proof.
 intros L C. pose proof (transition _ _ _ _ L) as V. cbv zeta in V.
 rewrite C,andb_false_r in V. exact (conj (proj2 (proj2 V)) (conj (proj1 V) (proj1 (proj2 V)))).
Qed.
Lemma before init env s x b h v:
 DutTrace.legal init env s b -> (x<h<=b)%nat -> clear (cycle s x)=true ->
 (forall k,(x<k<b)%nat -> running env s k=true /\ pop (cycle s k)=0) ->
 PipelineAdjacentPosition.row s b 0=Some h ->
 (x<v<=h)%nat -> size (cycle s v)=0 /\ ((v<h)%nat -> push (cycle s v)=0).
Proof.
 induction v as [|v IH];intros L B C Run Row V;[lia|].
 pose proof (prefix _ _ _ _ (S v) L ltac:(lia)) as P.
 assert (Z:size (cycle s (S v))=0).
 { destruct (Nat.eq_dec x v) as [->|D];[exact (proj1 (empty _ _ _ _ P C))|].
   destruct (IH L B C Run Row ltac:(lia)) as [E G].
   destruct (Run v ltac:(lia)) as [Y Q].
   pose proof (proj2 (proj2 (transition _ _ _ _ P))) as T. cbv zeta in T.
   fold (running env s v) in T. unfold depth in T.
   rewrite Y,E,(G ltac:(lia)),Q in T. exact T. }
 split;[exact Z|]. intro T.
 destruct (Z.eq_dec (push (cycle s (S v))) 0);[assumption|].
 pose proof (NpcDeepJalIbAgePush.range (cycle s (S v))) as U.
 destruct (limits _ _ _ _ P ltac:(lia)) as (M&D&_).
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 assert (X:0<total (cycle s (S v))) by (unfold total;lia).
 assert (Y:PipelineAdjacentPosition.row s (S v) 0=Some (S v)).
 { unfold PipelineAdjacentPosition.row. cbn [NpcDeepJalIbQueue.last].
   rewrite (pushed (cycle s (S v)) d 0 H M ltac:(split;[rewrite Z;lia|exact X])). reflexivity. }
 pose proof (proj2 (Run (S v) ltac:(lia))) as G.
 destruct (PipelineAdjacentNeighbor.continuous _ _ _ (S v) b (S v) L ltac:(lia)
  ltac:(intros k K;apply Run;lia) ltac:(intros k K;apply Run;lia)
  ltac:(rewrite G;exact X) ltac:(rewrite G;exact Y)) as [_ Y0].
 rewrite Row in Y0. injection Y0. lia.
Qed.
Theorem first init env s j i x:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<7)%nat ->
 let st:=cycle s j in rst st=true -> active st (S i)=true -> redirect s j i=Some x ->
 clear (cycle s x)=true /\ push (cycle s x)=0 /\
 exists h k t p,FrontPacket.path env s j (ftq st (S i)) h k t p /\
 (x<h)%nat /\ 0<push (cycle s h) /\
 (forall v,(x<v<=h)%nat -> running env s v=true /\ size (cycle s v)=0) /\
 (forall v,(x<=v<h)%nat -> push (cycle s v)=0).
Proof.
 intros L N I st R A U.
 unfold redirect in U. cbv zeta in U. change (fst(s j)) with st in U.
 destruct (Npc.ctl st i) eqn:C;[|discriminate].
 destruct (NpcNextOrigin.origin _ _ _) as [[[|q] l]|] eqn:O;try discriminate.
 destruct (PipelineAdjacentPredict.miss _ _) eqn:M;[|discriminate].
 injection U as <-.
 change (NpcDeepRecord.source s j st i (S q) l) in O.
 destruct (PipelineAdjacentRob.pair _ _ _ _ i L N ltac:(lia) R A) as (r&m&u&n&P&Q&Ord).
 destruct (PipelineAdjacentOrigin.from_slot _ _ _ _ L N i _ _ ltac:(lia) P) as [V (a&X&D)].
 destruct (PipelineAdjacentOrigin.from_slot _ _ _ _ L N (S i) _ _ ltac:(lia) Q) as [W (b&Y&E)].
 pose proof (proj1 (proj1 Q)) as T. pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ Y) as B.
 pose proof (proj1 (proj1 P)) as T1. pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ X) as B1.
 destruct (PipelineAdjacentRepair.split_path _ _ _ _ _ _ _ _ _ _ _ _ L P Q Ord X Y) as [Safe|(z&Z&Clear&Slot&Run&Eq)].
 - exfalso.
   assert (G:forall a' m' b' n',MatchRobPath.retired env s j i=Some(a',m') ->
      MatchRobPath.retired env s j (S i)=Some(b',n') ->
      forall v,(a'<=v<b')%nat -> running env s v=true).
   { intros a' m' b' n' D' E'. rewrite D in D'. rewrite E in E'.
     injection D' as <- <-. injection E' as <- <-. intros v J.
     destruct (Safe v ltac:(lia)) as [G H].
     destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ v L ltac:(lia))) as [d Ob].
     unfold running,cycle. rewrite G,(NpcDeepJalIbAgeLaunch.normal _ _ Ob H). reflexivity. }
   destruct (PipelineAdjacentMiss.inversion_only _ _ _ _ L N i I R A (or_intror G) q l O M) as [Power Bad].
   pose proof (proj1 (NpcNextOrigin.source _ _ _ _ _ O)) as K.
   exact (PipelineAdjacentHit.ordered _ _ _ _ l (prefix _ _ _ _ (S q) L ltac:(lia))
      ltac:(intros p z P0;apply N;lia) Power Bad).
 - subst n.
   pose proof (PipelineAdjacentCleared.recovery _ _ _ _ i r m z L I P ltac:(lia) Clear Slot) as Mis.
   destruct (PipelineAdjacentCorrection.corrected _ _ _ _ i r m z L N I R A P ltac:(lia) Clear Slot)
    as (_&_&q'&l'&Time&O'&_).
   unfold NpcDeepRecord.source in O,O'. unfold st,cycle in O. rewrite O in O'. injection O' as <- <-.
   subst z. set (x:=S(S q)) in *.
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ x L ltac:(lia))) as [d H].
   pose proof (blocked d (cycle s x) H Mis) as No.
   split;[exact Clear|]. split;[exact No|].
   pose proof (prefix _ _ _ _ (S u) L ltac:(lia)) as L0.
   pose proof (proj2 (proj2 (proj2 (PipelineAdjacentLane.source _ _ _ _ _ _ L0 (proj1 (proj2 Q)) Y)))) as Valid.
   destruct (PipelineAdjacentSeam.chosen_at _ _ _ _ _ _ _ L W E Valid) as (h&Source&J&_&Row).
   destruct (PipelineAdjacentPredecessor.earlier _ _ _ _ _ _ _ _ L Source) as ((k&t&p&Path)&_&Push&_).
   destruct (PipelineAdjacentSpan.birth _ _ _ _ L _ _ _ W E) as (g&[Bound Idle]&Last).
   assert (Eq:h=g).
   { destruct Path as (_&_&_&(Limit&First&After)&_). destruct Last as (_&Second&After').
     destruct (Nat.lt_trichotomy h g) as [D0|[D0|D0]];[|exact D0|].
     - specialize (After g ltac:(lia)). congruence.
     - specialize (After' h ltac:(lia)). congruence. }
   subst g.
   assert (Later:(x<h)%nat).
   { destruct (Nat.lt_ge_cases x h) as [G|G];[exact G|].
     specialize (Idle x ltac:(lia)). unfold running,cycle in Idle. rewrite Clear,andb_false_r in Idle. discriminate. }
   assert (All:forall v,(x<v<=h)%nat -> size (cycle s v)=0 /\ ((v<h)%nat -> push (cycle s v)=0)).
   { intros v G. exact (before _ _ _ x b h v (prefix _ _ _ _ b L ltac:(lia)) (conj Later (proj2 J)) Clear Run Row G). }
   exists h,k,t,p. split;[exact Path|]. split;[exact Later|]. split.
   + pose proof (proj1 (proj2 (proj2 (proj2 (proj2 Source))))) as Range. lia.
   + split.
     * intros v G. split;[|exact (proj1 (All _ G))].
       destruct (Nat.eq_dec v b) as [->|D0];[|exact (proj1 (Run v ltac:(lia)))].
       destruct (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ L0 ltac:(lia) (proj1 (proj2 Q)) Y b ltac:(lia)) as [Power Clean].
       destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ b L ltac:(lia))) as [e Ob].
       unfold running,cycle. rewrite Power,(NpcDeepJalIbAgeLaunch.normal _ _ Ob Clean). reflexivity.
     * intros v G. destruct (Nat.eq_dec x v) as [<-|E0];[exact No|exact (proj2 (All v ltac:(lia)) (proj2 G))].
Qed.
End PipelineAdjacentRestart.
