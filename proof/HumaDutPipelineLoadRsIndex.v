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
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutBus HumaDutMatchExtract HumaDutMatchDecodeBus HumaDutMatchLatch
 HumaDutMatchPipeEdge HumaDutStqFastTypeQBDSample HumaDutStqFastTypeQBDVersion
 HumaDutStqFastTypeQBDTag HumaDutStqFastTypeFault HumaDutWbRobOrdinary HumaDutWbRobRetained
 HumaDutGprOriginMatch HumaDutMoveFlow HumaDutGprIqGrant HumaDutCsrPathIqOperandOne
 HumaDutCsrPathIqOperandTwo HumaDutCsrPathIqByIssue HumaDutCsrPathIqByVersion HumaDutCsrPathIqFpFlow
 HumaDutCsrPathIqSrcRead HumaDutGprIqLayout HumaDutRobDoneEnqueue HumaDutGuard.
Import Bus MatchExtract MatchDecodeBus StqFastTypeQBDSample WbRobRetained.
From Huma Require Import HumaDutCsrPathIqOperandMap HumaDutEdge HumaDutCapture HumaDutCsrPathIqRs1
 HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeReplay HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQIssue.
From Huma Require Import HumaDutStqWrite HumaDutPc HumaDutFrame.
Module PipelineLoadRsIndex.
Theorem address init env s t m :
 DutTrace.legal init env s (S t) -> RobEnqueue.active (fst(s(S t))) m ->
 GprOriginMatch.insn (WbRobOrdinary.packet s t m) mod 128=3 -> cut (WbRobOrdinary.packet s t m) 8 1=0 ->
 exists r p, sampling env s (S t) m r p /\
 CsrPathIqRs1.wb (fst(s t)) m=
 StqFastTypeQBDVersion.read_at (fst(s p)) m (bitSlice (GprOriginMatch.insn (WbRobOrdinary.packet s t m)) 15 20).
Proof.
 intros U A O B. pose proof (proj1 A) as I.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ U ltac:(lia) A) as (r&D&_).
 destruct (held _ _ _ _ _ _ U I D) as (p&W&_).
 exists r,p. split;[exact W|].
 pose proof (proj1 W) as T. destruct p as [|p];[lia|].
 pose proof (prefix _ _ _ _ (S p) U ltac:(lia)) as P.
 destruct (DutEdge.at_edge _ _ _ _ U) as [d [H Up]].
 assert (Eq:word (fst(s(S t))) (CsrPathIqRs1.ren m)=CsrPathIqRs1.db (fst(s(S p))) m).
 { exact (eq_trans (Capture.capture _ _ _ H Up _ _ _ (proj2 (proj2 (CsrPathIqRs1.layout _ I))))
     (proj1 (CsrPathIqByIssue.held _ _ _ _ _ _ _ U I W))). }
 rewrite <- (CsrPathIqRs1.latchR _ _ _ _ _ U I).
 change (CsrPathIqRs1.rb (fst(s(S t))) m) with (StqWrite.cut (word (fst(s(S t))) (CsrPathIqRs1.ren m)) 0 7).
 rewrite StqWrite.cut_zero by lia. rewrite Z.mod_small.
 2:{ destruct (Frame.at_edge _ _ _ _ U) as [d1 H1]. exact (proj1 (PhysicalPc.get d1 _ H1 (CsrPathIqRs1.ren m) 7 848 (886+35*m)
   ltac:(do 8 (destruct m;[vm_compute;auto|]);lia))). }
 rewrite Eq,(CsrPathIqByVersion.version _ _ _ _ _ _ _ U A W),
 (CsrPathIqOperandMap.address _ _ _ _ _ _ _ U I W ltac:(lia) B).
 unfold CsrPathIqByVersion.floating.
 pose proof (CsrPathIqFpFlow.decoded _ _ _ _ _ CsrPathIqFpFlow.A P I) as No.
 cbn [CsrPathIqFpFlow.dec] in No. rewrite No. reflexivity.
Qed.
End PipelineLoadRsIndex.
