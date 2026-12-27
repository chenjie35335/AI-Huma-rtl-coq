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

From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutWbRobNonzero.
From Huma Require Import HumaDutStqDataVersion.

From Huma Require Import HumaDutRobDonePhysical.
From Huma Require Import HumaDutEdge HumaDutPriority.

From Huma Require Import HumaDutBus HumaDutLoadCore.
From Huma Require Import HumaDutWbRobCommit HumaDutStqFastTypeQBHeldTime
 HumaDutStqFastTypeQBHeldWideTime HumaDutPipelinePending HumaDutPipelineJoint.
From Huma Require Import HumaDutGuard HumaDutNpcDeepLdIqVersion HumaDutNpcDeepLdIqWakeHistory
 HumaDutStqFastTypeQBWakeStart HumaDutGprIqGrant HumaDutMatchExtract.
From Huma Require Import HumaDutStqFastTypeQBWakeVector HumaDutNpcDeepLdIqWakeLaunch
 HumaDutNpcDeepLdIqWakeAccount HumaDutNpcDeepLdIqFetch HumaDutNpcDeepLdIqNetworks
 HumaDutStqFastTypeQBWakeStart.
From Huma Require Import HumaDutPipelineHeldPort HumaDutNpcDeepLdIqAgAnswer
 HumaDutNpcDeepLdIqAgPressure HumaDutNpcDeepLdIqBruRelay HumaDutNpcDeepLdIqStdPressure HumaDutNpcDeepLdIqStaPressure
 HumaDutPipelineCarryHistory HumaDutPipelineWakeSurvive HumaDutStateNextLocal.
From Huma Require Import HumaDutNpcDeepStaTlbBusyRead HumaDutNpcDeepStaTlbBusyDispatch
 HumaDutStqFastTypeQBWidthHistory HumaDutStqStaStage HumaDutStqFastTypeQOrigin HumaDutNpcDeepLdIqWakeRules
 HumaDutPipelineWakeStore HumaDutPipelineWakeFind HumaDutPipelineWakeEarly HumaDutPipelineCarrySource
 HumaDutPipelineHeldAge HumaDutPipelineLoadPending HumaDutPipelineLoadUnique HumaDutPipelineWriteStall
 HumaDutStqDataProducer HumaDutAddMove HumaDutStateNextLocal.
From Huma Require Import HumaDutNpcDeepStaTlbBusyLaunch.
From Huma Require Import HumaDutPipelineLoadConsensus.
From Huma Require Import HumaDutNpcDeepLdIqLsuConsistent HumaDutStateNextProducer.
Module NpcDeepStaTlbBusyEffective.
Definition allowed env s p n := PipelineWriteStall.clear env s p n \/ PipelineLoadConsensus.agrees (fst(s p)) n.
Theorem permit init env s h p n v z:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat ->
 StateNextProducer.mem_result (fst(s p)) n v z -> allowed env s p n ->
 NpcDeepLdIqLsuConsistent.permitted (fst(s p)) n.
Proof.
 intros L N T M [A|A].
 - exact (PipelineLoadUnique.permitted _ _ _ _ _ _ _ _ L N T M
   (PipelineLoadPending.reduce _ _ _ _ L N p n ltac:(lia)
     (PipelineWriteStall.sufficient init env s h p n L N ltac:(lia) A))).
 - exact (proj2 (PipelineLoadConsensus.equivalent _ _ _ _ _ _ _ _ L N T M) A).
Qed.
Import Bus LoadLogic WbRobRetained StqDataVersion StqFastTypeQBHeldTime NpcDeepLdIqVersion PipelineWakeFind.
Definition inputs env s t v k :=
 forall p n u,(p<k /\ u<18)%nat -> pulse s t v p n u ->
 allowed env s (stamp p u) n.
Theorem shared init env s j i t m k r x :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 0<r<32 -> r=bitSlice x 15 20 ->
 (S t<k)%nat -> NpcDeepStaTlbBusyDispatch.exposed s t m k ->
 let v:=version (fst(s j)) j i r in
 (S k<j)%nat -> 0<snd v<128 ->
 word (fst(s(S t))) (NpcDeepLdIqWakeRules.source false m)=snd v ->
 inputs env s t (snd v) k ->
 NpcDeepLdIqNetworks.read (fst(s k)) (snd v)=fetch s v.
Proof.
 intros L E I N D R X K Exp v J V Tag A.
 pose proof (AddMove.bounded (fst(s j)) j i r) as Z. fold v in Z.
 assert (Time:(k<fst v<=j)%nat) by lia.
 pose proof (DutEdge.previous _ _ _ _ L) as Lj.
 pose proof (prefix _ _ _ _ _ Lj (proj2 Time)) as T.
 pose proof (generation init env s j i t m L E I N D) as O.
 assert (Ready:ready env s (S t) (fst v)).
 { intros y Q. destruct (proj1 (proj2 (proj1 O)) y ltac:(lia)) as [R0 [G0 _]]. exact (conj R0 G0). }
 destruct (probe s t (snd v) k) as [(p&Y&n&Bound&u&M&Pulse)|Empty].
 2:{ destruct (NpcDeepStaTlbBusyDispatch.common init env s j i t m k r L E I N D R K Exp (proj1 Time) V Tag)
      as (q&Q&Event).
     refine (NpcDeepStaTlbBusyRead.read init env s j i t m k r q L E I N D R Q
      (proj1 Time) V _ Event (PipelineWakeStore.absent _ _ _ _ _ Empty Q)).
     assert (H:AddMove.version (fst(s j)) j i x=v).
     { unfold AddMove.version. rewrite <-X, (proj2 (Z.eqb_neq r 0) ltac:(lia)). reflexivity. }
     pose proof (PipelineCarrySource.hold init env s j i t m k r L N E I O (conj K J) R ltac:(fold v;lia)) as Hold.
     fold v in Hold |- *. rewrite <-H in Time,V,Hold |- *.
     exact (PipelineHeldAge.locked init env s j k i x false Lj (PipelineJoint.plain s (S j) j N ltac:(lia))
       (proj1 (proj2 E)) ltac:(intros y B;destruct (proj1 (proj2 (proj1 O)) y ltac:(lia)) as [B1 [B2 _]];exact (conj B1 B2))
       J Time V ltac:(lia) Hold). }
 assert (Power:DutTrace.signal (env (S p)) reset_n_id 1 1).
 { destruct (lt_dec p t) as [Q|Q];[|exact (proj1 (Ready (S p) ltac:(lia)))].
   destruct Pulse as (_&_&_&_&_&Z0).
   exact (StateNextLocal.nonzero_running _ _ _ _ _ (prefix _ _ _ _ (S(S p)) L ltac:(lia))
     (proj1 (proj1 (Z0 (S(S p)) ltac:(lia))))). }
 destruct (selected init env s (S j) t (snd v) p n u L N ltac:(lia) Power M Pulse) as [Stamp [Hist [z Mem]]].
 pose proof (permit init env s (S j) (stamp p u) n (snd v) z L N ltac:(lia) Mem
   (A p n u (conj Y M) Pulse)) as Perm.
 pose proof (proj2 (PipelinePending.combined _ _ _ _ T (PipelineJoint.plain s (S j) (fst v) N ltac:(lia)))) as Cov.
 pose proof (quiet init env s j i t m L E I N D (S(S t)) r R ltac:(lia)) as Quiet.
 pose proof (prefix _ _ _ _ (S k) L ltac:(lia)) as Lk.
 unfold NpcDeepLdIqNetworks.read.
 rewrite <- StqDataProducer.forward_value,<- (StqDataProducer.edge _ _ _ _ (snd v) Lk (proj1 (Ready k ltac:(lia))) ltac:(lia)),
   (StqDataProducer.history _ _ _ _ _ Lk V).
 exact (PipelineWakeEarly.read init env s j i t m (stamp p u) n r z k L E I N D
    R ltac:(lia) V (proj1 Time) (or_intror Mem) Hist (fun _=>Perm) Cov Ready Quiet).
Qed.
Theorem read init env s j i t m k r l x :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 0<r<32 -> r=bitSlice x 15 20 ->
 StqStaStage.member_port l -> StqFastTypeQBWidthHistory.routed env s k l t m ->
 StqFastTypeQOrigin.kind (fst(s(S t))) m=6 ->
 let v:=version (fst(s j)) j i r in
 (S k<j)%nat -> 0<snd v<128 ->
 word (fst(s(S t))) (NpcDeepLdIqWakeRules.source false m)=snd v ->
 inputs env s t (snd v) k ->
 NpcDeepLdIqNetworks.read (fst(s k)) (snd v)=fetch s v.
Proof.
 intros L E I N D R X P G U v J V Tag A.
 pose proof G as [h [_ [_ A0]]]. pose proof (proj1 (StqFastTypeQBWidthHistory.earlier _ _ _ _ _ _ A0)) as K.
 exact (shared init env s j i t m k r x L E I N D R X ltac:(lia)
   (NpcDeepStaTlbBusyLaunch.exposed _ _ _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia)) P G U) J V Tag A).
Qed.
End NpcDeepStaTlbBusyEffective.
