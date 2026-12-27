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
From Huma Require Import HumaDutNpcDeepJalIqOffset HumaDutNpcDeepJalIqOrigin
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqGroup HumaDutMatchFront HumaDutWalkNextIqOrigin HumaDutWbRobRetained
 HumaDutNpcDeepJalPdControl HumaDutNpcDeepJalPdKind HumaDutNpcDeepJalPdVote HumaDutNpcDeepJalPdTarget HumaDutNpcDeepJalPdFirst
 HumaDutNpcDeepJalFifoBase HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract HumaDutMatchSource HumaDutStq HumaDutMatchDecodeBus.
Import MatchFront NpcDeepJalIqOrigin.
From Huma Require Import HumaDutNpcDeepJalIqClass HumaDutNpcDeepJalPdVector HumaDutReadRoute
 HumaDutNpcNextCond HumaDutRobDoneGrant HumaDutReclaim.
From Huma Require Import HumaDutNpcDeepJalFifoMux HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge
 HumaDutPclenFifoRead HumaDutMatchHold HumaDutPclenFifoBus HumaDutPclenFifoData HumaDutFrontValidPins.


From Huma Require Import HumaDutNpcDeepJalIqTruncate HumaDutNpcDeepJalIqHeld HumaDutFrontPacket.
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqKeep HumaDutFrontStage HumaDutNpcDeepJalIqForward.
Module NpcDeepJalIqFirst.
Import NpcDeepJalIqStop NpcDeepJalIqKeep NpcDeepJalIqHeld.
Lemma fresh_at init env s j u b l : DutTrace.legal init env s j -> 0<=l<8 ->
 FrontStage.window env s j u b -> valid (cycle s j) l ->
 flag (cycle s b) (fresh l)=true.
Proof.
 intros L B W V. unfold valid in V.
 rewrite (FrontStage.replay _ _ _ _ _ _ (fun a=>flag (cycle s a) (lane l)) L W) in V.
 - destruct W as (J&R&_). destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ b L J)) as [d H].
   rewrite (choice d (cycle s b) l H B),R in V. exact V.
 - intros a P [Y R]. destruct (Frame.at_edge _ _ _ _ P) as [d H].
   rewrite (choice d (cycle s (S a)) l H B),R. exact (stored _ _ _ _ _ P B Y).
Qed.
Lemma live init env s j u l : DutTrace.legal init env s j -> 0<=l<8 ->
 allocation env s j=Sent u -> valid (cycle s j) l ->
 StqWrite.cut (word (cycle s u) 160399) (264+l) 1=1.
Proof.
 intros L B A V. destruct (FrontStage.locate _ _ _ _ A) as [b W].
 pose proof (fresh_at _ _ _ _ _ _ _ L B W V) as F.
 destruct W as (J&R&T&_). pose proof (WbRobRetained.prefix _ _ _ _ b L J) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 rewrite <- (NpcDeepJalIqForward.accepted _ _ _ _ _ _ P B T).
 exact (proj2 (NpcDeepJalIqTruncate.delivered_bit d _ H _ B F)).
Qed.
Lemma current init env s j u r l: DutTrace.legal init env s j -> 0<=l<8 ->
 allocation env s j=Sent u -> WalkIqOrigin.source s u=Some r ->
 valid (cycle s j) l -> NpcDeepJalPdFirst.first (cycle s u) l.
Proof.
 intros L B A O V. destruct (FrontStage.locate _ _ _ _ A) as [b W].
 pose proof (fresh_at _ _ _ _ _ _ _ L B W V) as F.
 destruct W as (J&R&T&_).
 exact (NpcDeepJalIqTruncate.first _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ b L J) B T O F).
Qed.
Theorem first init env s k q h u r p l : DutTrace.legal init env s k -> 0<=l<8 ->
 FrontPacket.path env s k q h u r p ->
 valid (cycle s h) l -> NpcDeepJalPdFirst.first (cycle s u) l.
Proof.
 intros L B (_&J&_&_&A&_&O&_) V.
 exact (current _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ h L ltac:(lia)) B A O V).
Qed.
End NpcDeepJalIqFirst.
