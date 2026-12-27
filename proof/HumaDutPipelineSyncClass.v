From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutEdge HumaDutFrame HumaDutFrontRetired HumaDutLoadCore HumaDutNpcDeepLdBrLive HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqMemory HumaDutNpcDeepLdIqNoSc HumaDutNpcDeepLdIqRelease HumaDutNpcDeepLdIqReturn HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLdWindow HumaDutNpcDeepLoadTlbClass HumaDutNpcDeepPartSource HumaDutNpcDeepTagUnited HumaDutPipelineCoverage HumaDutPipelineJoint HumaDutPipelineLoadPfPort HumaDutPipelineSyncDrive HumaDutPipelineSyncOpcode HumaDutSqWbd HumaDutStq HumaDutStqFastTypeQAck HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQPeek HumaDutStqFastTypeQPendingHistory HumaDutStqFastTypeQPendingTools HumaDutStqFastTypeQPlain HumaDutStqFastTypeQPulse HumaDutStqFastTypeQRProof HumaDutStqFastTypeQRing HumaDutStqFastTypeQValid HumaDutStqFastTypeQWbPort HumaDutTrace HumaDutWbRobEnqueue HumaDutWbRobGeneration HumaDutWbRobLoadFire HumaDutWbRobRetained HumaDutStqFastTypeQFall HumaDutStqFastTypeQPulse HumaDutStqFastTypeQValid HumaDutStqFastTypeQSeen HumaDutStqFastTypeQBPayloadFault HumaDutStqFastTypeQAck HumaDutStqFastTypeQPendingTools HumaDutLoadCore.
Import LoadLogic.
Module PipelineSyncClass.
Import StqFastTypeQAck StqFastTypeQPendingTools.
Import StqFastTypeQFall StqFastTypeQPulse StqFastTypeQValid StqFastTypeQSeen.
Import StqFastTypeQBPayloadFault.
Lemma witness init env s k n i :
 DutTrace.legal init env s k -> (0<k)%nat -> (n<128)%nat ->
 (i<3)%nat -> flag (fst(s k)) (Stq.id (fst (StqFastTypeQPulse.gate i n)))=true ->
 exists q,0<=q<64 /\ StqFastTypeQIdentity.stored (fst(s k)) q=Z.of_nat n /\
   open_entry (fst(s k)) q.
Proof.
 intros L K N B W.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (select _ _ H i n B N W) as A. exists (target (fst (s k)) i).
 split;[exact (proj2 (scheduled _ _ H _ B (proj1 A)))|].
 split;[unfold StqFastTypeQIdentity.stored;rewrite <- (StqFastTypeQPeek.tag _ _ _ _ _ L B);exact (proj2 A)|].
 
 destruct (StqFastTypeQWbPort.selected _ _ H i B (proj1 (scheduled _ _ H _ B (proj1 A)))) as [X Y].
 split;[exact X|]. destruct (SqWbd.wbd (fst (s k)) (target (fst (s k)) i)) eqn:D;[|reflexivity].
 pose proof (StqFastTypeQPendingHistory.exclusive _ _ _ _ _ L ltac:(lia)
    (proj2 (scheduled _ _ H _ B (proj1 A))) D) as U.
 unfold StqFastTypeQPendingTools.pending in U. rewrite Y in U. discriminate.
Qed.
Lemma store_result init env s j k n t m i:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat -> (i<3)%nat ->
 flag (fst(s k)) (Stq.id (fst (StqFastTypeQPulse.gate i n)))=true ->
 StqFastTypeQOrigin.kind (fst(s(S t))) m=6.
Proof.
 intros P NA O K I F.
 destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (_&B&_).
 destruct (witness _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k P ltac:(lia)) ltac:(lia) B I F)
     as (q&Q&Z&A).
 destruct (NpcDeepTagUnited.shared _ _ _ _ P NA (FrontRetired.pending _ _ _ _ P NA)) as (D&C0&_).
 pose proof (proj1 (proj1 (proj2 (proj1 O)) k ltac:(lia))) as R.
 destruct (proj2 (StqFastTypeQRProof.maintained _ _ _ _ P D NA C0) k ltac:(lia) R q Q A)
     as (x&_&Req&Addr&_).
 unfold StqFastTypeQRing.store,StqFastTypeQRing.idx in Req. rewrite <-Addr,Z,Nat2Z.id in Req.
 rewrite (PipelineSyncOpcode.row _ _ _ _ _ _ _ P O k ltac:(lia)), Z.eqb_eq in Req. exact Req.
Qed.
Lemma load_result init env s h j n t m b:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 WbRobGeneration.origin env s h n t m -> (S t<j<h)%nat -> (6<=b<10)%nat ->
 PipelineSyncDrive.active (fst(s j)) n b ->
 StqFastTypeQOrigin.kind (fst(s(S t))) m=5 \/ StqFastTypeQOrigin.kind (fst(s(S t))) m=18.
Proof.
 intros Lh Nh Orig Time Lane Wr.
 pose proof (WbRobRetained.prefix _ _ _ _ (S j) Lh ltac:(lia)) as L.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (B:StqFastTypeQPlain.no_atomic s j) by (intros u k R;apply Nh;lia).
 assert (C:WbRobLoadFire.claims (fst(s j)) n).
 { exists (PipelineLoadPfPort.lane b). split;[|exact Wr].
   unfold PipelineLoadPfPort.lane. apply nth_In. change (b-6<4)%nat. lia. }
 pose proof (proj1 (proj1 (proj2 (proj1 Orig)) j ltac:(lia))) as R.
 destruct (NpcDeepPartSource.source _ _ _ _ _ P C) as [(r&q&I&X&_&G&Q&E)|Sc].
 - destruct (Frame.at_edge _ _ _ _ P) as [e Z].
   assert (O:NpcDeepLdIqUnique.isolated s j).
   { apply (NpcDeepLdIqActiveAge.reduce _ _ _ _ P B).
     apply NpcDeepLdIqRelease.reduce.
     exact (proj2 (NpcDeepLdIqReturn.maintained _ _ _ _ P B
       (PipelineJoint.sufficient _ _ _ _ P B (proj1 (PipelineCoverage.combined _ _ _ _ P B))))). }
   pose proof (NpcDeepLdIqActiveAge.maintained _ _ _ _ _ P B O Q) as W.
   pose proof (proj1 (andb_prop _ _ (NpcDeepLdIqMemory.sent _ _ _ _ Z I X G))) as M.
   destruct (NpcDeepLdBrLive.previous_generation _ _ _ _ q j n L ltac:(lia) Q W M E)
    as (k&K&_&J).
   destruct (NpcDeepLoadTlbClass.owned _ _ _ _ _ _ _ P Q (NpcDeepLdWindow.recent _ _ _ _ K) E)
    as (l&Target&Ty).
   destruct (WbRobGeneration.held _ _ _ _ _ _ Orig) as (_&N&_).
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ k P ltac:(pose proof (proj1 K);lia))) as [v D].
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) P ltac:(lia))) as [d H].
   assert (Age:k=S t).
   { pose proof (proj1 K) as K0.
     destruct (Nat.lt_trichotomy k (S t)) as [Z0|[Z0|Z0]];[|exact Z0|].
     - pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ H N (proj2 Orig))) as Y.
       rewrite (J (S t) ltac:(lia)) in Y. discriminate.
     - pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ D N Target)) as Y.
       rewrite (proj2 (proj2 (proj1 Orig)) k ltac:(lia)) in Y. discriminate. }
   subst k. rewrite (WbRobEnqueue.same _ _ _ _ _ H Target (proj2 Orig)) in Ty. exact Ty.
 - exact (False_rect _ (NpcDeepLdIqNoSc.excluded _ _ _ _ n P B ltac:(lia) R Sc)).
Qed.
End PipelineSyncClass.
