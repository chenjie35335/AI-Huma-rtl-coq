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
Module NpcDeepLdIqWakeRead.
Import Bus LoadLogic WbRobRetained StqDataVersion StqFastTypeQBHeldTime NpcDeepLdIqVersion
 NpcDeepLdIqWakeAccount.
Theorem read init env s j i t m k r arg b :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 0<r<32 -> GprIqGrant.route s t m k arg ->
 MatchExtract.cut (word (fst(s k)) arg) (NpcDeepLdIqWakeHistory.en b) 1=1 ->
 let v:=version (fst(s j)) j i r in
 MatchExtract.cut (word (fst(s k)) arg) (NpcDeepLdIqWakeHistory.tagoff b) 7=snd v ->
 (k<fst v)%nat -> 0<snd v<128 ->
 StqFastTypeQBHeldWideTime.pressure s k (snd v) (fst v) ->
 (forall q,(S t<=q<k)%nat -> response s (S t) (snd v) q k) ->
 NpcDeepLdIqNetworks.read (fst(s k)) (snd v)=fetch s v.
Proof.
 intros L E I N D R G U v X P V W F.
 assert (K:(S t<k)%nat) by (destruct G as (?&?&?&[J _]&_);lia).
 pose proof (bounded (fst(s j)) j i r) as J. fold v in J.
 pose proof (prefix _ _ _ _ _ (DutEdge.previous _ _ _ _ L) J) as T.
 pose proof (prefix _ _ _ _ k T ltac:(lia)) as Lk.
 pose proof (proj1 (proj1 (proj2 D))) as M.
 pose proof (generation init env s j i t m L E I N D) as [C _].
 assert (Y:ready env s (S t) (fst v)).
 { intros q Q. destruct (proj1 (proj2 C) q ltac:(lia)) as [A [B _]]. exact (conj A B). }
 assert (Run:forall q,(S t<=q<k)%nat -> flag (fst(s q)) PhysicalGuard.running=true).
 { intros q Q. exact (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ q T ltac:(lia)) (proj1 (Y q ltac:(lia)))). }
 pose proof (NpcDeepLdIqWakeLaunch.exposed _ _ _ _ _ _ _ _ Lk M Run G U) as Z.
 cbv zeta in Z. rewrite X in Z. destruct Z as [Tag Z].
 destruct (timing init env s j i t m L E I N D k (fst v) ltac:(lia)) as [Ready Active].
 pose proof (quiet init env s j i t m L E I N D (S(S t)) r R ltac:(lia)) as Quiet.
 pose proof (proj2 (PipelinePending.combined _ _ _ _ T (PipelineJoint.plain s (S j) (fst v) N ltac:(lia)))) as Cov.
 assert (Once:once s k (snd v) (fst v)).
 { destruct Z as [[B A]|(q&Q&B)].
   - refine (reduce init env s (S t) k (snd v) (fst v) (S t) T Cov ltac:(lia) ltac:(lia) Y Quiet W ltac:(lia) _ (F (S t) ltac:(lia))).
     intros n O. destruct A as [A|A].
     + left. split;[reflexivity|]. split;[|exact A].
       apply (StqFastTypeQBWakeStart.earlier init env s j (S t) _ _ L N ltac:(lia) O).
       exact (NpcDeepLdIqWakeLaunch.fresh init env s j i t m b r n L E I N D R B (eq_sym Tag) (proj1 O)).
     + right. split;[|lia]. rewrite Tag.
       destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) T ltac:(lia))) as [d H].
       exact (event d _ b m H M A).
   - refine (reduce init env s (S t) k (snd v) (fst v) q T Cov ltac:(lia) ltac:(lia) Y Quiet W Q _ (F _ Q)).
     intros n O. right. split.
     { destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ q T ltac:(lia))) as [d H].
       exact (StqFastTypeQBWakeVector.source _ _ _ H V B). }
     intro Z0.
     apply (StqFastTypeQBWakeStart.earlier init env s j q _ _ L N ltac:(lia) O).
     apply not_true_iff_false. intro Rep. exact (Quiet q ltac:(fold v;lia) n (proj1 (proj1 O)) Rep (proj2 (proj1 O))). }
 unfold fetch. rewrite (proj2 (Z.eqb_neq (snd v) 0) ltac:(lia)).
 exact (NpcDeepLdIqFetch.effective init env s k (snd v) (fst v)
   (prefix _ _ _ _ (S (fst v)) L ltac:(lia)) ltac:(lia) V Active Ready Once W).
Qed.
End NpcDeepLdIqWakeRead.
