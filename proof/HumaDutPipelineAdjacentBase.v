From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutContNextSame HumaDutMatchSource HumaDutMatchFront
 HumaDutMatchFtqRead HumaDutPclenShared HumaDutMatchDiagJoint HumaDutMatchDiagVa
 HumaDutMatchDiagField HumaDutMatchDiagTrace HumaDutMatchDiagAll HumaDutStq HumaDutEnvironment.
From Huma Require Import HumaDutPipelineExtend HumaDutPipelineLanes
 HumaDutStqFastTypeQNoA HumaDutContAdjacent HumaDutFrontRetired HumaDutFrontPacket
 HumaDutFrontOrigin HumaDutFrontSweep HumaDutMatchFtqEdge HumaDutMatchDiag.
From Huma Require Import HumaDutPipelineAdjacent HumaDutPipelineAdjacentControl
 HumaDutPipelineAdjacentPredict HumaDutNpcDeepRecord HumaDutNpcNextOrigin HumaDutNpcNextBru
 HumaDutRobDoneGrant HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineAdjacentResolution HumaDutPipelineAdjacentSpan
 HumaDutPipelineAdjacentCursor.
From Huma Require Import HumaDutPipelineAdjacentPacket HumaDutPipelineAdjacentDirection
 HumaDutPipelineFrontDirection HumaDutPipelineAdjacentRank HumaDutNpcDeepJalWriteHistory
 HumaDutNpcDeepJalRead HumaDutMatchFtqOrigin.
From Huma Require Import HumaDutPipelineAdjacentBlock HumaDutPipelineAdjacentSeam HumaDutNpcDeepPorts.
Module PipelineAdjacentBase.
Import MatchFtqRead PipelineAdjacentPredict PipelineAdjacentResolution.
Definition base st i:=NpcDeepJalRead.pc_at st (ftq st (S i)) 0.
Definition seq st i:=ftq st i<>ftq st (S i) -> base st i=(cur st i+4) mod 2^32.
Definition jump st i ex l:=
 if taken ex l then
   if ftq st i=?ftq st (S i) then
     miss ex l=true -> (cur st i+4) mod 2^32=actual ex l
   else base st i=(if miss ex l then actual ex l else NpcDeepJalRead.target st (ftq st i))
 else seq st i.
Definition check (s:nat->IFF) j i:=let st:=fst(s j) in
 rst st=true -> active st (S i)=true ->
 if Npc.ctl st i then forall k l,NpcDeepRecord.source s j st i (S k) l ->
   jump st i (fst(s(S k))) l
 else seq st i.
Section Base.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Variable i:nat.
Hypothesis I:(i<7)%nat.
Hypothesis R:rst st=true.
Hypothesis A:active st (S i)=true.
Lemma first:ftq st i<>ftq st (S i) -> cur st (S i)=base st i.
Proof.
 intro F. destruct (Stq.on_trace _ _ _ _ L) as (d&H&U).
 unfold cur. rewrite (NpcDeepPorts.retiring d st (S i) H U ltac:(lia)).
 change (NpcDeepJalRead.pc_at st (ftq st (S i)) (lane st (S i))=base st i).
 pose proof (PipelineAdjacentSeam.first _ _ _ _ _ L N I R A F) as Z.
 change (lane st (S i)=0) in Z. now rewrite Z.
Qed.
Lemma plain:PipelineAdjacentPacket.boundary st i <-> seq st i.
Proof. split;intros D F;specialize (D F);rewrite (first F) in *;exact D. Qed.
Lemma branch k l:Npc.ctl st i=true -> NpcDeepRecord.source s j st i (S k) l ->
 PipelineAdjacentPacket.follow st i (fst(s(S k))) l <-> jump st i (fst(s(S k))) l.
Proof.
 intros C O. unfold PipelineAdjacentPacket.follow,jump.
 destruct (taken _ _) eqn:T;[|exact plain].
 destruct (ftq st i=?ftq st (S i)) eqn:E.
 - apply Z.eqb_eq in E.
   rewrite (PipelineAdjacentBlock.interior _ _ _ _ L N i I R A k l C O E T). tauto.
 - apply Z.eqb_neq in E. rewrite (first E).
   pose proof (proj2 (PipelineAdjacentDirection.read _ _ _ _ _ _ _ L N I R A C O)) as D.
   fold st in D. now rewrite D.
Qed.
End Base.
Theorem reduce init env s j i:DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 (i<7)%nat -> (PipelineAdjacent.link s j i <-> check s j i).
Proof.
 intros L N I. rewrite (PipelineAdjacentPacket.reduce _ _ _ _ i L N I).
 unfold PipelineAdjacentPacket.check,check. cbv zeta.
 split;intros H R A;specialize (H R A);destruct (Npc.ctl _ _) eqn:C.
 - intros k l O. apply (proj1 (branch _ _ _ _ L N i I R A k l C O)). exact (H _ _ O).
 - exact (proj1 (plain _ _ _ _ L N i I R A) H).
 - intros k l O. apply (proj2 (branch _ _ _ _ L N i I R A k l C O)). exact (H _ _ O).
 - exact (proj2 (plain _ _ _ _ L N i I R A) H).
Qed.
End PipelineAdjacentBase.
