From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutWalkNextBareTrace HumaDutWalkNextBareGroup HumaDutMatchSource HumaDutMatchDiagField
 HumaDutWalkNextBarePhase HumaDutNpcDeepJalIqNop HumaDutMatchDiagLive HumaDutMatchFront
 HumaDutIqWordTrace HumaDutNpcDeepJalIqOrigin HumaDutWalkNextIqOrigin.
From Huma Require Import HumaDutIqWordGroup HumaDutNpcDeepJalIqFirst
 HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqAbsent HumaDutNpcDeepJalIqGroup
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqCode HumaDutNpcDeepJalIqInstr
 HumaDutWbRobRetained HumaDutFrontPacket HumaDutMatchDiagTrace.
Module FrontLane.
Import MatchFront MatchDiagField MatchDiagTrace.
Local Opaque ArbBus.val NpcDeepJalIqGroup.group StqWrite.cut word.
Lemma source_enable d st l:observed d st -> 0<=l<8 ->
 StqWrite.cut (NpcDeepJalIqGroup.source st) (264+l) 1=1 ->
 MatchDiagLive.lane_bit (view (WalkGroup.source st) Valid) l=1.
Proof.
 intros H B E. apply (IqWordGroup.enable d st H _ B).
 assert (D:ArbBus.width NpcDeepJalIqGroup.group=617) by reflexivity.
 pose proof (ArbBus.slice d st _ (264+l) 1 _ H
      NpcDeepJalIqGroup.group_valid ltac:(lia) ltac:(lia) ltac:(rewrite D;lia)
      (NpcDeepJalIqAbsent.field_en _ B)) as G.
 unfold NpcDeepJalIqGroup.source in E. rewrite G in E. exact E.
Qed.
Theorem packet init env s j q h k t p l : DutTrace.legal init env s j -> 0<=l<8 ->
 FrontPacket.path env s j q h k t p ->
 word (cycle s h) (NpcDeepJalIqInstr.stage l)=MatchSource.instruction (word (cycle s k) 177195) l /\
 (NpcDeepJalIqHeld.valid (cycle s h) l ->
  MatchDiagLive.lane_bit (view (WalkGroup.source (WalkIqOrigin.cycle s t)) Valid) l=1).
Proof.
 intros L B (T&J&_&_&A&_&O&_).
 pose proof (WbRobRetained.prefix _ _ _ _ h L ltac:(lia)) as P.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as K.
 split.
 - rewrite (IqWordGroup.consistent _ _ _ _ _ _ K O B).
   exact (NpcDeepJalIqCode.origin _ _ _ _ _ _ P B A).
 - intro V. pose proof (NpcDeepJalIqFirst.live _ _ _ _ _ _ P B A V) as E.
   rewrite (NpcDeepJalIqTrace.recovered _ _ _ _ _ _ _ K O) in E by lia.
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as [d H].
   exact (source_enable d (WalkIqOrigin.cycle s t) l H B E).
Qed.
End FrontLane.
