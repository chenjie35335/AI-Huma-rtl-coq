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
From Huma Require Import HumaDutPipelineAdjacentBase HumaDutPipelineAdjacentHit.
Module PipelineAdjacentAcross.
Import MatchFtqRead PipelineAdjacentPredict PipelineAdjacentResolution PipelineAdjacentBase.
(* No obligation at all remains within a packet, including control flow. *)
Definition next st i ex l:=
 if taken ex l then (if miss ex l then actual ex l else NpcDeepJalRead.target st (ftq st i))
 else (cur st i+4) mod 2^32.
Definition check (s:nat->IFF) j i:=let st:=fst(s j) in
 rst st=true -> active st (S i)=true -> ftq st i<>ftq st (S i) ->
 if Npc.ctl st i then forall k l,NpcDeepRecord.source s j st i (S k) l ->
   base st i=next st i (fst(s(S k))) l
 else base st i=(cur st i+4) mod 2^32.
Section Across.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Variable i:nat.
Hypothesis I:(i<7)%nat.
Lemma interior_pass:ftq st i=ftq st (S i) -> PipelineAdjacentBase.check s j i.
Proof.
 intro F. intros R A. fold st. destruct (Npc.ctl st i).
 - intros k l O. unfold jump. destruct (taken _ _);[|intros D;contradiction].
   rewrite F,Z.eqb_refl. rewrite (PipelineAdjacentHit.hit _ _ _ _ _ _ _ L N I R A F O). discriminate.
 - intros D;contradiction.
Qed.
Lemma boundary:ftq st i<>ftq st (S i) ->
 (PipelineAdjacentBase.check s j i <-> check s j i).
Proof.
 intro F. assert (D:(ftq st i=?ftq st (S i))=false) by (apply Z.eqb_neq;exact F).
 unfold PipelineAdjacentBase.check,check. cbv zeta. fold st.
 split.
 - intros H R A _. specialize (H R A). destruct (Npc.ctl st i);[|exact (H F)].
   intros k l O. specialize (H k l O). unfold jump in H. unfold next.
   rewrite D in H. destruct (taken _ _);[exact H|exact (H F)].
 - intros H R A. specialize (H R A F). destruct (Npc.ctl st i);[|intros _;exact H].
   intros k l O. specialize (H k l O). unfold jump. unfold next in H.
   rewrite D. destruct (taken _ _);[exact H|intro;exact H].
Qed.
Theorem reduce:PipelineAdjacent.link s j i <-> check s j i.
Proof.
 rewrite (PipelineAdjacentBase.reduce _ _ _ _ i L N I).
 destruct (Z.eq_dec (ftq st i) (ftq st (S i))) as [F|F];[|exact (boundary F)].
 split;[intros _ _ _ D;contradiction|intro;exact (interior_pass F)].
Qed.
Theorem packet:ftq st i=ftq st (S i) -> diagnostic st (73+i).
Proof.
 intro F. apply (proj2 (PipelineAdjacent.ports _ _ _ _ L N i I)).
 exact (proj2 reduce (fun _ _ D=>False_rect _ (D F))).
Qed.
End Across.
End PipelineAdjacentAcross.
