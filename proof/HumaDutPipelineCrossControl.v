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
From Huma Require Import HumaDutPipelineAdjacentAcross HumaDutPipelineAdjacentOrigin
 HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalIbRank HumaDutNpcDeepJalIbOrigin.
From Huma Require Import HumaDutPipelineAdjacentForecast HumaDutPipelineAdjacentEnd
 HumaDutPipelineAdjacentPlain HumaDutPipelineAdjacentCorrection HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcDeepLifeWait HumaDutPipelineAdjacentFlow.
Module PipelineCrossControl.
Import MatchFtqRead PipelineAdjacentPredict PipelineAdjacentResolution PipelineAdjacentFlow.
Section Cycle.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat) (i:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis I:(i<8)%nat.
Hypothesis R:rst st=true.
Hypothesis A:active st i=true.
Hypothesis Z0:word st 89879=0.
Lemma valid:EdgeRetire.rob_valid st i=1.
Proof. exact (proj1 (Z.eqb_eq _ _) A). Qed.
Lemma resolved : Npc.ctl st i=true ->
 exists k l, (S k<j)%nat /\ NpcDeepRecord.source s j st i (S k) l /\
 let ex:=fst(s(S k)) in
 Npc.target st i=(if taken ex l then (if miss ex l then actual ex l else destination ex l)
                  else (cur st i+4) mod 2^32) /\
 (miss ex l=false -> predicted ex l=taken ex l).
Proof.
 intro C. pose proof valid as X.
 assert (T:CsrIrq.taken st=false).
 { destruct (Frame.at_edge _ _ _ _ L) as [d H].
   apply (NpcDeepLifeWait.no_irq d st H). unfold flag. now rewrite Z0. }
 destruct (PipelineExtend.extend _ _ _ _ i L N ltac:(lia) R X) as (e&u&K&M&E&B&D).
 pose proof (PipelineAdjacentControl.source_at _ _ _ _ K M) as H.
 cbv zeta in H. rewrite B in H. specialize (H E).
 rewrite (proj1 (D j (le_n j))) in H. destruct (H C T) as (k&l&J&O&P&F&Z).
 unfold NpcDeepRecord.source in O.
 rewrite (PipelineAdjacentResolution.same s u j _ ltac:(intros;apply D;lia)) in O.
 rewrite (proj1 (D (S k) ltac:(lia))) in P,F,Z.
 destruct (PipelineAdjacent.issued _ _ _ _ L N i ltac:(lia) R X) as [a G].
 rewrite (PclenShared.fixed _ _ _ _ i a L ltac:(lia) G) in F.
 clear H. destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia))) as [d H].
 exists k,l. refine (conj J (conj O _)). cbv zeta.
 destruct (PipelineAdjacentPredict.both _ _ H l) as [Diag Miss].
 unfold sequential in Diag. rewrite P,F in Diag. unfold st,actual.
 rewrite Z,Diag,Miss. destruct (taken _ _).
 - destruct (predicted _ _);cbn [andb];[|split;[reflexivity|discriminate]].
   destruct (destination _ _ =? _) eqn:Eq;[apply Z.eqb_eq in Eq;rewrite Eq|];split;reflexivity.
 - split;[reflexivity|trivial].
Qed.
Lemma read k l:Npc.ctl st i=true ->
 NpcDeepRecord.source s j st i (S k) l ->
 let ex:=fst(s(S k)) in
 predicted ex l=NpcDeepJalRead.dir st (ftq st i) (lane st i) /\
 destination ex l=NpcDeepJalRead.target st (ftq st i).
Proof.
 intros C O. pose proof valid as X.
 destruct (PipelineExtend.extend _ _ _ _ i L N ltac:(lia) R X) as (e&u&K&M&E&B&D).
 pose proof (PipelineAdjacentDirection.event _ _ _ _ k l K M) as H. cbv zeta in H. rewrite B in H.
 specialize (H E). rewrite (proj1 (D j (le_n j))) in H. specialize (H C).
 unfold NpcDeepRecord.source in H.
 rewrite (PipelineAdjacentResolution.same s u j _ ltac:(intros;apply D;lia)) in H.
 pose proof (proj1 (NpcNextOrigin.source _ _ _ _ _ O)) as J.
 rewrite (proj1 (D (S k) ltac:(lia))) in H. exact (H O).
Qed.
Lemma correct:Npc.ctl st i=true -> redirect s j i=None ->
 Npc.target st i=(if dir st i then NpcDeepJalRead.target st (ftq st i) else (cur st i+4) mod 2^32).
Proof.
 intros C U. destruct (resolved C) as (k&l&_&O&T&B).
 destruct (read _ _ C O) as [E D].
 unfold redirect in U. cbv zeta in U. fold st in U. unfold NpcDeepRecord.source in O.
 rewrite C,O in U. destruct (miss (fst(s(S k))) l) eqn:M;[discriminate|].
 unfold dir. rewrite <-E,(B eq_refl),T,D. reflexivity.
Qed.
End Cycle.
End PipelineCrossControl.
