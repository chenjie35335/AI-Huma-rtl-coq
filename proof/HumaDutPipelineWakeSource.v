From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutWbRobNonzero.
From Huma Require Import HumaDutStqDataVersion.

From Huma Require Import HumaDutRobDonePhysical.
From Huma Require Import HumaDutEdge HumaDutPriority.

From Huma Require Import HumaDutStqFastTypeQBHeldTime HumaDutPipelinePending HumaDutPipelineJoint.
From Huma Require Import HumaDutNpcDeepLdIqVersion HumaDutStqFastTypeQBWakeStart.
From Huma Require Import HumaDutNpcDeepLdIqFetch HumaDutNpcDeepLdIqNetworks
 HumaDutStqFastTypeQBWakeStart.
From Huma Require Import HumaDutPipelineWake HumaDutStqDataForward HumaDutStqFastTypeQBWakeDemand
 HumaDutPipelineSourceValue HumaDutCsrPathIqOperandMap HumaDutPipelineRegisterReference
 HumaDutAddMove.
From Huma Require Import HumaDutNpcDeepLdIqBusyWindow.
Module PipelineWakeSource.
Import WbRobRetained StqDataVersion StqFastTypeQBHeldTime NpcDeepLdIqVersion.
Definition control (s:nat->IFF) a k v :=
 forall n, StqFastTypeQBWakeStart.owner s k v n ->
 StqDataForward.fast (fst(s k)) v=true \/
 (StqFastTypeQBWakeDemand.asleep (fst(s k)) v=false /\
  forall q,(a<=q<k)%nat -> NpcDeepLdIqBusyWindow.stripped s q v k).
Theorem physical init env s j i t m k r :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 0<r<32 -> (S t<k)%nat ->
 let v:=version (fst(s j)) j i r in
 (k<fst v)%nat -> 0<snd v<128 ->
 NpcDeepLdIqBusyWindow.control s k (snd v) (fst v) ->
 control s (S t) k (snd v) ->
 NpcDeepLdIqNetworks.read (fst(s k)) (snd v)=fetch s v.
Proof.
 intros L E I N D R K v P V W0 F.
 pose proof (bounded (fst(s j)) j i r) as J. fold v in J.
 pose proof (prefix _ _ _ _ _ (DutEdge.previous _ _ _ _ L) J) as T.
 pose proof (generation init env s j i t m L E I N D) as [C _].
 assert (Y:ready env s (S t) (fst v)).
 { intros q Q. destruct (proj1 (proj2 C) q ltac:(lia)) as [A [B _]]. exact (conj A B). }
 destruct (timing init env s j i t m L E I N D k (fst v) ltac:(lia)) as [Ready Active].
 pose proof (quiet init env s j i t m L E I N D (S(S t)) r R ltac:(lia)) as Quiet.
 pose proof (PipelineJoint.plain s (S j) (fst v) N ltac:(lia)) as Nv.
 pose proof (proj2 (PipelinePending.combined _ _ _ _ T Nv)) as Cov.
 pose proof (NpcDeepLdIqBusyWindow.checked init env s (fst v) k (fst v) (snd v) T Nv
   ltac:(lia) ltac:(lia) ltac:(intros u U;apply Y;lia) W0) as W.
 assert (Once:once s k (snd v) (fst v)).
 { refine (PipelineWake.once_at init env s (fst v) (S t) k (snd v) T Cov ltac:(lia) V Y Quiet W _).
   intros n O. destruct (F n O) as [Z|[Z G]];[now left|].
   right. split;[exact Z|]. intros q Q.
   exact (NpcDeepLdIqBusyWindow.response init env s (fst v) (S t) q k (snd v) T Nv ltac:(lia) V Y (NpcDeepLdIqBusyWindow.discharge init env s j i t m q k r L E N D
     ltac:(lia) R ltac:(change (snd v<>0);lia) (G q Q))). }
 unfold fetch. rewrite (proj2 (Z.eqb_neq (snd v) 0) ltac:(lia)).
 exact (NpcDeepLdIqFetch.effective init env s k (snd v) (fst v)
   (prefix _ _ _ _ (S (fst v)) L ltac:(lia)) ltac:(lia) V Active Ready Once W).
Qed.
Import WbRobNonzero PipelineRegisterReference.
Definition ready (s:nat->IFF) k i t q x b :=
 let v:=version (fst(s k)) k i x b in 0<snd v<128 ->
 StqFastTypeQPlain.no_atomic s (S k) /\
 NpcDeepLdIqBusyWindow.control s q (snd v) (fst v) /\
 control s (S t) q (snd v).
Lemma direct s k i t q x b : PipelineSourceValue.ready s k i q x b -> ready s k i t q x b.
Proof.
 intros D V. destruct (D V) as [N [P G]].
 split;[exact N|]. split;[left;exact P|]. intros n O. left. exact (G n (proj1 O)).
Qed.
Theorem read init env s k i t m q x b :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m ->
 (S t<q<Nat.pred k)%nat -> ready s k i t q x b ->
 let v:=version (fst(s k)) k i x b in 0<snd v<128 ->
 NpcDeepLdIqNetworks.read (fst(s q)) (snd v)=StqDataVersion.fetch s v.
Proof.
 intros L E A [T J] D v V. destruct (D V) as [N [W X]].
 pose (a:=CsrPathIqOperandMap.src x b).
 assert (B:0<=a<32).
 { unfold a,CsrPathIqOperandMap.src. destruct b;[exact (bitSlice_bounds 20 25 x)|exact (bitSlice_bounds 15 20 x)]. }
 assert (H:v=(if a=?0 then (k,0) else StqDataVersion.version (fst(s k)) k i a))
   by (destruct b;reflexivity).
 destruct (a=?0) eqn:Z;[rewrite H in V;cbn in V;lia|].
 apply Z.eqb_neq in Z. rewrite H in V |- *. fold v in W,X. rewrite H in W,X.
 pose proof (AddMove.bounded (fst(s k)) k i a) as Time.
 exact (physical init env s k i t m q a L E (proj1 (RobPhysical.event _ _ _ _ _ L E))
   N A ltac:(lia) T ltac:(lia) V W X).
Qed.
End PipelineWakeSource.
