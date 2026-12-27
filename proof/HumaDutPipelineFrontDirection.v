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

From Huma Require Import HumaDutNpcDeepJalIqFirst HumaDutNpcDeepJalIbRank
 HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalWriteBus HumaDutPclenRead.
Module PipelineFrontDirection.
Lemma corrected d st l : observed d st -> 0<=l<8 ->
 Z.testbit (word st (277467-3*l)) 0=NpcDeepJalPdKind.taken st l.
Proof.
 intros H B. destruct (NpcDeepJalPdKind.wires _ B) as (_&_&_&_&_&_&_&D).
 assert (T:located 318 (Z.to_nat (858-l)) (277467-3*l) 1).
 { unfold located. rewrite D. split;reflexivity. }
 destruct (Frame.typed _ _ H _ _ _ _ T) as [_ [v [W V]]].
 unfold NpcDeepJalPdKind.taken,flag,word. rewrite V.
 destruct (bool1 _ W) as [[] ->];reflexivity.
Qed.
Theorem earlier init env s j q h k t p x :
 DutTrace.legal init env s j -> (x<7)%nat -> FrontPacket.path env s j q h k t p ->
 NpcDeepJalIbRank.on (cycle s h) (S x)=true ->
 NpcDeepJalWriteHistory.taken (cycle s h) (Z.of_nat x)=false.
Proof.
 intros L X P V.
 pose proof (NpcDeepJalIqFirst.first _ _ _ _ _ _ _ _ _ (Z.of_nat (S x)) L ltac:(lia) P V
   (Z.of_nat x) ltac:(lia)) as F.
 destruct P as (_&J&_&_&A&_).
 pose proof (WbRobRetained.prefix _ _ _ _ h L ltac:(lia)) as R.
 destruct (NpcDeepJalFifoTrace.origin _ _ _ _ _ (Z.of_nat x) R ltac:(lia) A) as [Y _].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia))) as [d H].
 unfold NpcDeepJalWriteHistory.taken,PclenRead.lane_bit.
 change ((Z.shiftr (NpcDeepJalWriteBus.payload (cycle s h)) (Z.of_nat x) mod 2^1=?1)=false).
 rewrite <-Z.bit0_mod,Z.shiftr_spec,Z.add_0_l,Y,(corrected d (cycle s k) _ H),F by lia. reflexivity.
Qed.
End PipelineFrontDirection.
