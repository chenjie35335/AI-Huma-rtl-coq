From Huma Require Import HumaDutStqFastTypeQBWakeLaunch.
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

From Huma Require Import HumaDutStqFastTypeQBPayload.
From Huma Require Import HumaDutStqDataVersion.

From Huma Require Import HumaDutStqDataVersion.
From Huma Require Import HumaDutStqFastTypeQBDProducer.

From Huma Require Import HumaDutStqDataTag HumaDutPriority.

From Huma Require Import HumaDutPipelineJoint.
From Huma Require Import HumaDutEdge HumaDutStqFastTypeQBHeldQuiet.

From Huma Require Import HumaDutStqFastTypeQBWakeStart.

From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeQBDTag
 HumaDutStqFastTypeQBWakeDemand HumaDutFrame.
From Huma Require Import HumaDutWbRobNonzero HumaDutRobDonePhysical.
From Huma Require Import HumaDutPipelineCarryHistory HumaDutPipelineWakeSurvive
 HumaDutNpcDeepLdIqAgAnswer HumaDutNpcDeepLdIqWakeAccount HumaDutStqFastTypeQBWakeVector
 HumaDutStqFastTypeQBWakePulse2 HumaDutStqFastTypeQBWakeRelease HumaDutStqFastTypeQBWakeFree
 HumaDutStqFastTypeQBDDecoded HumaDutReadZero.
Module PipelineCarryWake.
Import StqFastTypeQBPayload StqDataVersion StqFastTypeQBDProducer StqFastTypeQBWakeStart
 StqFastTypeQBWakeDemand NpcDeepLdIqWakeAccount.
Lemma requested init env s j i a b k q x :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) -> span env s j i a b ->
 (0<a /\ a<=q /\ q<k<j)%nat -> let v:=snd (rs2 (fst(s j)) j i x) in v<>0 ->
 NpcDeepLdIqAgAnswer.stripped s q v k -> NpcDeepLdIqAgAnswer.request s q v k.
Proof.
 intros L E I N B T v NZ. destruct a as [|a];[lia|].
 pose proof (StqFastTypeQBPaidResident.location _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 B)) as O.
 assert (A:WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) a b).
 { exact (conj (conj (proj1 (proj1 O)) (conj (proj1 (proj2 (proj1 B))) (proj2 (proj2 (proj1 O))))) (proj2 O)). }
 unfold v,rs2 in *. cbv zeta in *. destruct (bitSlice x 20 25=?0) eqn:Z;[contradiction NZ;reflexivity|].
 apply Z.eqb_neq in Z. pose proof (bitSlice_bounds 20 25 x) as D. change (0<=bitSlice x 20 25<32) in D.
 apply NpcDeepLdIqAgAnswer.discharge.
 - intros n [[Res Eq] _]. exact (PipelineWakeSurvive.after init env s j i a b L E I N A (S q) n 
    (bitSlice x 20 25) ltac:(lia) ltac:(lia) Res Eq).
 - exact (PipelineCarryHistory.held init env s j i a b q k (bitSlice x 20 25) L N E I O ltac:(lia) ltac:(lia) NZ).
Qed.

Theorem event init env s j i a b k x :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) -> span env s j i a b ->
 (0<a /\ a<k /\ S k<j)%nat -> StqFastTypeQBWakeLaunch.accepted s a b k ->
 let v:=rs2 (fst(s j)) j i x in StqFastTypeQBDTag.tag s a b=snd v -> 0<snd v<128 ->
 exists q,(a<=q<k)%nat /\ forall n,owner s (S q) (snd v) n -> NpcDeepLdIqWakeAccount.issued s a q (snd v) n.
Proof.
 intros L E I N B T A v X V.
 pose proof (DutEdge.previous _ _ _ _ L) as Lj.
 pose proof (PipelineJoint.plain s _ j N ltac:(lia)) as Nj.
 pose proof (proj1 (proj1 (proj2 (proj2 (proj1 B))))) as H.
 destruct A as [F|(q&Q&F)].
 - exists a. split;[lia|]. intros n R.
   pose proof (StqFastTypeQBDDecoded.kind _ _ _ _ _ _ _ Lj Nj B) as G.
   destruct a as [|a];[lia|].
   pose proof (StqDataTag.prefix _ _ _ _ (S a) L ltac:(lia)) as La.
   destruct (StqFastTypeQBWakeRelease.reason init env s a b La H G F) as [J W].
   rewrite X in W. destruct W as [Y|Y].
   + left. split;[reflexivity|]. split;[|exact Y].
     exact (earlier init env s j (S a) _ _ L N ltac:(lia) R
        (StqFastTypeQBWakeFree.fresh init env s j i (S a) b (S(S a)) n x L E I N B ltac:(lia) J X (proj1 R))).
   + right. split;[|lia]. rewrite <-X.
     assert (P:StqFastTypeQBWakePulse2.pin b=ReadZero.id (pulse (entry b))) by
        (do 8 (destruct b;[reflexivity|]);lia).
     destruct (Frame.at_edge _ _ _ _ La) as [d H0].
     rewrite <-P in Y. exact (StqFastTypeQBWakePulse2.source _ _ _ H0 H Y).
 - exists q. split;[exact Q|]. intros n R. right. split.
   + rewrite X in F. destruct (Frame.at_edge _ _ _ _ (StqDataTag.prefix _ _ _ _ q L ltac:(lia))) as [d H0].
     exact (StqFastTypeQBWakeVector.source _ _ _ H0 V F).
   + intro Y. apply (earlier init env s j q _ _ L N ltac:(lia) R). apply not_true_iff_false. intro Rep.
     exact (StqFastTypeQBHeldQuiet.quiet init env s j i a b (S a) x L E I N B ltac:(lia)
      q ltac:(pose proof (time (fst(s j)) j i x);lia) n (proj1 (proj1 R)) Rep (proj2 (proj1 R))).
Qed.
End PipelineCarryWake.
