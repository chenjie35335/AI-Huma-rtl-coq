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
Module PipelineAdjacentPacket.
Import MatchFtqRead PipelineAdjacentPredict PipelineAdjacentResolution.
(* A straight-line successor needs a new base PC only across FTQ packets. *)
Definition boundary st i:=
 ftq st i<>ftq st (S i) -> cur st (S i)=(cur st i+4) mod 2^32.
Definition follow st i ex l:=
 if taken ex l then
  (if ftq st i=?ftq st (S i) then (cur st i+4) mod 2^32 else cur st (S i))=
  (if miss ex l then actual ex l else destination ex l)
 else boundary st i.
Definition check (s:nat->IFF) j i:=let st:=fst(s j) in
 rst st=true -> active st (S i)=true ->
 if Npc.ctl st i then forall k l,NpcDeepRecord.source s j st i (S k) l ->
   follow st i (fst(s(S k))) l
 else boundary st i.
Section Packet.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Variable i:nat.
Hypothesis I:(i<7)%nat.
Hypothesis R:rst st=true.
Hypothesis A:active st (S i)=true.
Theorem lanes:ftq st i=ftq st (S i) -> lane st (S i)=lane st i+1.
Proof.
 intro F. destruct (PipelineAdjacentSpan.pair _ _ _ _ i L N I R A F)
   as (a&m&b&n&X&Y&B&C&D).
 exact (PipelineAdjacentCursor.step _ _ _ _ _ _ _ _ _ L X Y F B C D).
Qed.
Theorem interior_pc:ftq st i=ftq st (S i) -> cur st (S i)=(cur st i+4) mod 2^32.
Proof.
 intro F. apply (proj2 (plain _ _ _ _ L N i I R A)).
 fold st. unfold straight. rewrite F,Z.eqb_refl. exact (lanes F).
Qed.
Lemma straight_iff:straight st i <-> boundary st i.
Proof.
 unfold straight,boundary. destruct (ftq st i=?ftq st (S i)) eqn:E.
 - apply Z.eqb_eq in E. split;[intros _ H;contradiction|intro;exact (lanes E)].
 - apply Z.eqb_neq in E. tauto.
Qed.
Lemma follow_iff ex l:branch st i ex l <-> follow st i ex l.
Proof.
 unfold branch,follow. destruct (taken ex l);[|exact straight_iff].
 destruct (ftq st i=?ftq st (S i)) eqn:E;[|reflexivity].
 apply Z.eqb_eq in E. now rewrite (interior_pc E).
Qed.
End Packet.
Theorem reduce init env s j i:DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 (i<7)%nat -> (PipelineAdjacent.link s j i <-> check s j i).
Proof.
 intros L N I. rewrite (PipelineAdjacentResolution.reduce _ _ _ _ i L N I).
 unfold link,check. cbv zeta.
 split;intros H R A;specialize (H R A);destruct (Npc.ctl _ _).
 - intros k l O. apply (proj1 (follow_iff _ _ _ _ L N i I R A _ _)). exact (H _ _ O).
 - exact (proj1 (straight_iff _ _ _ _ L N i I R A) H).
 - intros k l O. apply (proj2 (follow_iff _ _ _ _ L N i I R A _ _)). exact (H _ _ O).
 - exact (proj2 (straight_iff _ _ _ _ L N i I R A) H).
Qed.
End PipelineAdjacentPacket.
