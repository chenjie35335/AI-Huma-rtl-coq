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
From Huma Require Import HumaDutNpcDeepStaTlbBusyLaunch HumaDutStqFastTypeQBWidthHistory
 HumaDutStqStaStage HumaDutStqFastTypeQOrigin HumaDutNpcDeepLdIqWakeRules.
From Huma Require Import HumaDutStqFastTypeQBWakeDemand HumaDutStqFastTypeQBWakeBus HumaDutReadZero.
Module NpcDeepStaTlbBusyDispatch.
Import Bus LoadLogic WbRobRetained StqDataVersion StqFastTypeQBHeldTime NpcDeepLdIqVersion
 NpcDeepLdIqWakeAccount.
Definition exposed (s:nat->IFF) t m k:=
 let st:=fst(s(S t)) in let a:=word st (NpcDeepLdIqWakeRules.source false m) in
 ((StqFastTypeQBWakeDemand.old st (NpcDeepLdIqWakeRules.entry false m)=false /\
  (StqFastTypeQBWakeDemand.asleep st a=false \/ LoadLogic.flag st (ReadZero.id (StqFastTypeQBWakeDemand.pulse (NpcDeepLdIqWakeRules.entry false m)))=true)) \/
  exists q,(S t<=q<k)%nat /\ StqFastTypeQBWakeBus.awakened (fst(s q)) a=true).
Theorem common init env s j i t m k r :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 0<r<32 -> (S t<k)%nat -> exposed s t m k ->
 let v:=version (fst(s j)) j i r in
 (k<fst v)%nat -> 0<snd v<128 ->
 word (fst(s(S t))) (NpcDeepLdIqWakeRules.source false m)=snd v ->
 exists q,(S t<=q<k)%nat /\ forall n,StqFastTypeQBWakeStart.owner s (S q) (snd v) n -> issued s (S t) q (snd v) n.
Proof.
 intros L E I N D R K Z v Time V X.
 pose proof (bounded (fst(s j)) j i r) as J. fold v in J.
 pose proof (prefix _ _ _ _ _ (DutEdge.previous _ _ _ _ L) J) as T.
 pose proof (prefix _ _ _ _ k T ltac:(lia)) as Lk.
 pose proof (proj1 (proj1 (proj2 D))) as M.
 unfold exposed in Z;cbv zeta in Z. rewrite X in Z.
 pose proof (quiet init env s j i t m L E I N D (S(S t)) r R ltac:(lia)) as Quiet.
 destruct Z as [[B0 A]|(q&Q&B0)].
   - exists (S t). split;[lia|].
     intros n O. destruct A as [A|A].
     + left. split;[reflexivity|]. split;[|exact A].
       apply (StqFastTypeQBWakeStart.earlier init env s j (S t) _ _ L N ltac:(lia) O).
       exact (NpcDeepLdIqWakeLaunch.fresh init env s j i t m false r n L E I N D R B0 X (proj1 O)).
     + right. split;[|lia]. rewrite <-X.
       destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) T ltac:(lia))) as [d H1].
       exact (NpcDeepLdIqWakeAccount.event d _ false m H1 M A).
   - exists q. split;[lia|].
     intros n O. right. split.
     { destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ q T ltac:(lia))) as [d H1].
       exact (StqFastTypeQBWakeVector.source _ _ _ H1 V B0). }
     intro Z0.
     apply (StqFastTypeQBWakeStart.earlier init env s j q _ _ L N ltac:(lia) O).
     apply not_true_iff_false. intro Rep. exact (Quiet q ltac:(fold v;lia) n (proj1 (proj1 O)) Rep (proj2 (proj1 O))).
Qed.
Theorem event init env s j i t m k r p :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 0<r<32 -> StqStaStage.member_port p -> StqFastTypeQBWidthHistory.routed env s k p t m ->
 StqFastTypeQOrigin.kind (fst(s(S t))) m=6 ->
 let v:=version (fst(s j)) j i r in
 (k<fst v)%nat -> 0<snd v<128 ->
 word (fst(s(S t))) (NpcDeepLdIqWakeRules.source false m)=snd v ->
 exists q,(S t<=q<k)%nat /\ forall n,StqFastTypeQBWakeStart.owner s (S q) (snd v) n -> issued s (S t) q (snd v) n.
Proof.
 intros L E I N D R P G U v Time V X.
 pose proof G as [h [_ [_ A0]]]. pose proof (proj1 (StqFastTypeQBWidthHistory.earlier _ _ _ _ _ _ A0)) as K.
 pose proof (bounded (fst(s j)) j i r) as J. fold v in J.
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as Lk.
 exact (common init env s j i t m k r L E I N D R ltac:(lia)
   (NpcDeepStaTlbBusyLaunch.exposed _ _ _ _ _ _ _ Lk P G U) Time V X).
Qed.
End NpcDeepStaTlbBusyDispatch.
