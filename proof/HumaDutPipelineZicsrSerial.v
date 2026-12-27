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
From Huma Require Import HumaDutRobDoneBase.

From Huma Require Import HumaDutStateNextTag.
From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical HumaDutRobDoneCursor.
From Huma Require Import HumaDutStateNextProducer HumaDutWbRobEdge.
From Huma Require Import HumaDutStateNextLocal HumaDutRobDoneSurvivor.

From Huma Require Import HumaDutWbRobNonzero.

From Huma Require Import HumaDutCsrPathLink.

From Huma Require Import HumaDutCsrPathWindow HumaDutCsrNormalSlotHistory.

From Huma Require Import HumaDutCsrPathRowHistory.
From Huma Require Import HumaDutRobDoneRecovery.

From Huma Require Import HumaDutSpecCommit.
From Huma Require Import HumaDutStqFastMap HumaDutStqDataArch HumaDutCsrPathIqVersionQuiet
 HumaDutCsrPathIqByAccount HumaDutStqDataForward.
From Huma Require Import HumaDutCsrPathIqPoolCount HumaDutStqFastTypeQBFwdFree.
From Huma Require Import HumaDutCsrPathIqPool HumaDutCsrPathIqRatExact HumaDutCsrPathIqRatAlign HumaDutStateNextCounterPort.
From Huma Require Import HumaDutCsrPathIqLimitReach HumaDutFrontRetired HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutCsrPathIqLiveFinish HumaDutCsrPathIqOncePool HumaDutCsrPathIqPtrFinish.
From Huma Require Import HumaDutCsrPathIqLoadMatch.
From Huma Require Import HumaDutPipelineZicsrSelected HumaDutCsrPathIqReserved HumaDutPipelineJoint
 HumaDutCsrNormalHistory HumaDutCsrPathHandoff HumaDutCsrPathIqVersionCsr.
Module PipelineZicsrSerial.
Import WbRobRetained CsrPathIqReserved.
Lemma serial init env s k h r :
 DutTrace.legal init env s k -> DutTrace.signal (env k) reset_n_id 1 1 ->
 CsrPathWindow.live s h k -> CsrPathLink.unflushed s h k -> 0<r<32 ->
 StqFastTypeQPlain.no_atomic s k ->
 let a:=StqDataArch.tag_at (fst(s k)) r in let j:=CsrNormalSlotHistory.last_load s h in
 a<>0 -> CsrPathIqReserved.serial env s j k r a.
Proof.
 intros L U V W B No a j N.
 destruct (CsrPathIqVersionQuiet.interval _ _ _ _ _ L U V W) as (J&t&m&D&T&E&R&Stall&Q).
 fold j in J,T. split;[left;right;exact No|]. split;[left;exact No|].
 pose proof (sufficient _ _ _ j _ a L J ltac:(intros;apply R;lia) No) as C0.
 assert (Pos:CsrPathIqPoolCount.positive env s j k a).
 { destruct C0 as [G0 Y]. split;[|exact Y].
   destruct G0 as [G0|G0];[exact G0|].
   refine (CsrPathIqRatExact.nonzero _ _ _ _ _ L ltac:(lia) B _ N).
   destruct G0 as [[Align Wrap]|[No0 Sep]].
   - exact (CsrPathIqRatAlign.history _ _ _ _ L Align Wrap).
   - exact (CsrPathIqLimitReach.history _ _ _ _ L No0 (FrontRetired.pending _ _ _ _ L No0) Sep). }
 refine (PipelineZicsrSelected.selected init env s j a (prefix _ _ _ _ (S j) L ltac:(lia))
   (PipelineJoint.plain s k (S j) No ltac:(lia)) (proj1 J)
   (proj2 (proj2 (R j ltac:(lia)))) N _).
 exact (CsrPathIqPoolCount.absent _ _ _ j _ a L J ltac:(intros;apply Stall;lia)
     ltac:(intros;apply R;lia) Pos j ltac:(lia)).
Qed.
Theorem provenance init env s k x :
 DutTrace.legal init env s k -> DutTrace.signal (env k) reset_n_id 1 1 ->
 let h:=CsrNormalHistory.last s k in let old:=fst(s k) in
 CsrPathWindow.live s h k -> CsrPathLink.unflushed s h k -> bitSlice x 15 20<>0 ->
 StqFastTypeQPlain.no_atomic s k -> CsrPathIqVersionCsr.provenance env s k old x.
Proof.
 intros L U h old V W N No. split;[left;exact No|]. intro G. left.
 assert (B:0<bitSlice x 15 20<32) by (pose proof (bitSlice_bounds 15 20 x) as A;change (0<=bitSlice x 15 20<32) in A;lia).
 unfold CsrPathHandoff.arch in G |- *. rewrite (proj2 (Z.eqb_neq _ _) N) in G |- *.
 exact (serial _ _ _ _ _ _ L U V W B No G).
Qed.
End PipelineZicsrSerial.
