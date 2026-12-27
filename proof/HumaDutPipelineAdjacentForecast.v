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
From Huma Require Import HumaDutMatchRobPath.
Module PipelineAdjacentForecast.
Import MatchFtqRead PipelineAdjacentPredict PipelineAdjacentResolution.
Section Forecast.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Variable i:nat.
Theorem from_lane a m:(i<8)%nat ->
 FrontRetired.route env s j i -> MatchRobPath.retired env s j i=Some(a,m) ->
 exists h k t p x,FrontPacket.path env s j (ftq st i) h k t p /\
 lane st i=Z.of_nat x /\ (x<8)%nat /\ NpcDeepJalIbRank.on (fst(s h)) x=true /\
 NpcDeepJalRead.dir st (ftq st i) (lane st i)=NpcDeepJalWriteHistory.taken (fst(s h)) (Z.of_nat x) /\
 NpcDeepJalRead.target st (ftq st i)=word (fst(s k)) 277363.
Proof.
 intros Bound U B.
 destruct (PipelineAdjacentRank.get _ _ _ _ _ _ _ L U B) as (h&H&X&W&T&M&V&_).
 change (word (fst(s h)) 255825=ftq st i) in X.
 assert (Y:MatchFtqOrigin.last_write s j (ftq st i) h).
 { rewrite <-X. exact (conj (proj2 H) (conj W T)). }
 destruct (FrontPacket.origin _ _ _ _ _ L (ex_intro _ h (conj H (proj1 (proj2 Y))))) as (r&k&t&p&P).
 assert (r=h).
 { pose proof (proj1 (proj2 (proj2 (proj2 P)))) as Z.
   destruct Y as (J&D&E). destruct Z as (J'&D'&E').
   destruct (Nat.lt_trichotomy r h) as [F|[F|F]];auto.
   - rewrite (E' h ltac:(lia)) in D. discriminate.
   - rewrite (E r ltac:(lia)) in D'. discriminate. }
 subst r. destruct (Stq.on_trace _ _ _ _ L) as (d&G&Z).
 destruct (MatchFtqRead.read d st i G Z Bound) as (Q&K&_).
 destruct (NpcDeepJalWriteHistory.latest _ _ _ _ _ _ _ L Q K Y) as (D&E&_).
 exists h,k,t,p,(Z.to_nat (lane st i)). refine (conj P (conj _ (conj _ (conj V (conj _ _)))));try lia.
 - rewrite Z2Nat.id by lia. exact D.
 - refine (eq_trans E _).
   exact (proj2 (NpcDeepJalFifoTrace.origin _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ h L ltac:(lia))
     K (proj1 (proj2 (proj2 (proj2 (proj2 P))))))).
Qed.
Hypothesis I:(i<7)%nat.
Hypothesis R:rst st=true.
Hypothesis A:active st (S i)=true.
Theorem packet:
 exists h k t p x,FrontPacket.path env s j (ftq st i) h k t p /\
 lane st i=Z.of_nat x /\ (x<8)%nat /\ NpcDeepJalIbRank.on (fst(s h)) x=true /\
 NpcDeepJalRead.dir st (ftq st i) (lane st i)=NpcDeepJalWriteHistory.taken (fst(s h)) (Z.of_nat x) /\
 NpcDeepJalRead.target st (ftq st i)=word (fst(s k)) 277363.
Proof.
 destruct (PipelineAdjacentOrigin.pair _ _ _ _ L N i I R A) as [U [_ (a&m&b&n&B&_)]].
 exact (from_lane a m ltac:(lia) U B).
Qed.
Lemma direction k l:Npc.ctl st i=true -> NpcDeepRecord.source s j st i (S k) l ->
 miss (fst(s(S k))) l=false ->
 NpcDeepJalRead.dir st (ftq st i) (lane st i)=taken (fst(s(S k))) l.
Proof.
 intros C O M.
 destruct (PipelineAdjacentDirection.resolved _ _ _ _ _ L N I R A C) as (u&v&_&U&_&B&D&_).
 unfold NpcDeepRecord.source in O,U. unfold st in O. rewrite O in U. injection U as <- <-.
 exact (eq_trans (eq_sym D) (B M)).
Qed.
End Forecast.
End PipelineAdjacentForecast.
