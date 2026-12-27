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
Module NpcDeepStaTlbBusyRead.
Import Bus LoadLogic WbRobRetained StqDataVersion StqFastTypeQBHeldTime NpcDeepLdIqVersion
 NpcDeepLdIqWakeAccount.
Theorem read init env s j i t m k r q :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 0<r<32 -> (S t<=q<k)%nat ->
 let v:=version (fst(s j)) j i r in
 (k<fst v)%nat -> 0<snd v<128 ->
 NpcDeepLdIqAgPressure.locked s k (snd v) (fst v) ->
 (forall n,StqFastTypeQBWakeStart.owner s (S q) (snd v) n -> issued s (S t) q (snd v) n) ->
 NpcDeepLdIqAgAnswer.stripped s q (snd v) k ->
 NpcDeepLdIqNetworks.read (fst(s k)) (snd v)=fetch s v.
Proof.
 intros L E I N D R Q v P V W O S0.
 pose proof (bounded (fst(s j)) j i r) as J. fold v in J.
 pose proof (prefix _ _ _ _ _ (DutEdge.previous _ _ _ _ L) J) as T.
 pose proof (prefix _ _ _ _ k T ltac:(lia)) as Lk.
 pose proof (proj1 (proj1 (proj2 D))) as M.
 pose proof (generation init env s j i t m L E I N D) as [C _].
 assert (Y:ready env s (S t) (fst v)).
 { intros z Z0. destruct (proj1 (proj2 C) z ltac:(lia)) as [A [B _]]. exact (conj A B). }
 destruct (timing init env s j i t m L E I N D k (fst v) ltac:(lia)) as [Ready Active].
 pose proof (quiet init env s j i t m L E I N D (S(S t)) r R ltac:(lia)) as Quiet.
 pose proof (proj2 (PipelinePending.combined _ _ _ _ T (PipelineJoint.plain s (S j) (fst v) N ltac:(lia)))) as Cov.
 assert (Req:NpcDeepLdIqAgAnswer.request s q (snd v) k).
 { refine (NpcDeepLdIqAgAnswer.discharge _ _ _ _ _ _ S0).
   - intros n [[Res Eq] _]. exact (PipelineWakeSurvive.after init env s j i t m L E I N D (S q) n r ltac:(lia) R Res Eq).
   - exact (PipelineCarryHistory.held init env s j i t m q k r L N E I
     (generation _ _ _ _ _ _ _ L E I N D) ltac:(lia) R ltac:(fold v;lia)). }
 assert (Wide:StqFastTypeQBHeldWideTime.pressure s k (snd v) (fst v)).
 { intros l I0 H D0.
 destruct (le_dec 16 l) as [Lo|Hi];[exact (W l ltac:(lia) H D0)|].
 exfalso.
 destruct (lt_dec l 12) as [B|B].
 { destruct k as [|k];[lia|].
   destruct (lt_dec l 6);[rewrite (NpcDeepLdIqBruRelay.excluded _ _ _ _ (snd v) l Lk ltac:(lia)) in H;discriminate|].
   destruct (lt_dec l 9);[rewrite (NpcDeepLdIqStdPressure.excluded _ _ _ _ (snd v) l Lk ltac:(lia)) in H;discriminate|].
   rewrite (NpcDeepLdIqStaPressure.excluded _ _ _ _ (snd v) l Lk (PipelineJoint.plain s (S j) (S k) N ltac:(lia)) ltac:(lia)) in H. discriminate. }
   rewrite (PipelineHeldPort.excludes init env s (fst v) (S t) k (snd v) q l T Cov
     ltac:(lia) V Y Quiet W O Req ltac:(lia)) in H. discriminate. }
 pose proof (NpcDeepLdIqAgAnswer.reduce init env s (fst v) (S t) q k (snd v) T Cov ltac:(lia) V Y Req) as Resp.
 pose proof (reduce init env s (S t) k (snd v) (fst v) q T Cov ltac:(lia) ltac:(lia) Y Quiet Wide Q O Resp) as Once.
 unfold fetch. rewrite (proj2 (Z.eqb_neq (snd v) 0) ltac:(lia)).
 exact (NpcDeepLdIqFetch.effective init env s k (snd v) (fst v)
   (prefix _ _ _ _ (S (fst v)) L ltac:(lia)) ltac:(lia) V Active Ready Once Wide).
Qed.
End NpcDeepStaTlbBusyRead.

