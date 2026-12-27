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
Module PipelineAdjacentFlow.
Import MatchFtqRead PipelineAdjacentPredict PipelineAdjacentResolution PipelineAdjacentBase.
Definition redirect (s:nat->IFF) j i:=
 let st:=fst(s j) in
 if Npc.ctl st i then
  match NpcNextOrigin.origin s j (RobPhysical.index st i) with
  | Some (S k,l) => if miss (fst(s(S k))) l then Some (S(S k)) else None
  | _ => None
  end
 else None.
Definition dir st i:=NpcDeepJalRead.dir st (ftq st i) (lane st i).
Definition expected (s:nat->IFF) j i:=
 let st:=fst(s j) in
 match redirect s j i with
 | Some x => word (fst(s x)) 158389
 | None => if dir st i then NpcDeepJalRead.target st (ftq st i) else (cur st i+4) mod 2^32
 end.
Section Flow.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Variable i:nat.
Hypothesis I:(i<7)%nat.
Hypothesis R:rst st=true.
Hypothesis A:active st (S i)=true.
Lemma repair a b:PipelineAdjacentEnd.flushed env s j i a b ->
 exists x,redirect s j i=Some x /\ word (fst(s x)) 158389=Npc.target st i.
Proof.
 intros (x&t&m&_&B&X&F&Q&_).
 destruct (PipelineAdjacentCorrection.corrected _ _ _ _ _ _ _ _ L N I R A B X F Q)
   as (C&_&k&l&Y&O&M&_).
 exists x. split;[|exact (PipelineAdjacentCorrection.redirect _ _ _ _ _ _ _ _ L N I R A B X F Q)].
 unfold redirect,NpcDeepRecord.source in *. cbv zeta. now rewrite C,O,M,Y.
Qed.
Lemma target: (if Npc.ctl st i then Npc.target st i else (cur st i+4) mod 2^32)=expected s j i.
Proof.
 unfold expected. cbv zeta. fold st.
 destruct (Npc.ctl st i) eqn:C.
 - destruct (PipelineAdjacentDirection.resolved _ _ _ _ _ L N I R A C) as (k&l&_&O&T&_&D&E).
   destruct (miss (fst(s(S k))) l) eqn:M.
   + destruct (PipelineAdjacentHit.redirect _ _ _ _ _ _ _ L N I R A O M) as (a&b&B).
     destruct (repair _ _ B) as (x&X&Y). now rewrite X,Y.
   + pose proof (PipelineAdjacentForecast.direction _ _ _ _ L N i I R A k l C O M) as V.
     unfold redirect,dir. cbv zeta. fold st in T,E,V |- *. unfold NpcDeepRecord.source in O. fold st in O.
     rewrite C,O,M,V,T,E. reflexivity.
 - pose proof (PipelineAdjacentPlain.ordinary _ _ _ _ _ L N I R A C) as P.
   unfold redirect,dir. cbv zeta. fold st in P |- *. now rewrite C,P.
Qed.
Lemma terminal h:ftq st i<>ftq st (S i) -> redirect s j i=None ->
 MatchFtqOrigin.last_write s j (ftq st i) h ->
 (Z.to_nat (lane st i)<7)%nat ->
 NpcDeepJalIbRank.on (fst(s h)) (S (Z.to_nat (lane st i)))=false.
Proof.
 intros F U B X.
 destruct (PipelineAdjacentEnd.terminal _ _ _ _ _ L N I R A F h B)
  as [Z|[Z|(a&m&b&_&_&G)]].
 - change (lane st i=7) in Z. lia.
 - exact Z.
 - destruct (repair _ _ G) as (x&Y&_). congruence.
Qed.
End Flow.
End PipelineAdjacentFlow.
