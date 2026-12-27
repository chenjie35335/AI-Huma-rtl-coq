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
From Huma Require Import HumaDutNpcDeepJalIqAbsent HumaDutIqWordGroup HumaDutSequential
 HumaDutMatchFtqRead HumaDutPipelineAdjacentOrigin HumaDutPipelineAdjacentRank
 HumaDutPipelineFrontDirection HumaDutNpcDeepJalRead HumaDutFrontRetired
 HumaDutStqFastTypeQNoA HumaDutMatchFtqOrigin HumaDutContNextGate HumaDutFrontSweep HumaDutMatchFtqEdge.
From Huma Require Import HumaDutPipelineAdjacentOpcode.
Module PipelineAdjacentPlain.
Definition plain x := let op:=x mod 128 in op<>99 /\ op<>103 /\ op<>111.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma gate l x y c : 0<=l<8 -> NpcDeepJalIqPins.active st l -> raw st l mod 128<>c -> 0<=c<128 ->
 drives x 1 (compare (pin (inst l)) c) -> drives y 1 (la (op (en (path l))) (op x)) ->
 PhysicalGuard.read d st (id y) false.
Proof.
 intros L V J C X Y. destruct (taps _ L) as [E T].
 pose proof (LoadLogic.tap_bit d st H _ _ _ E) as P. unfold NpcDeepJalIqPins.active in V. rewrite V in P.
 pose proof (good_tap d st H 7 (t (pin (inst l)) 32 0) ltac:(lia) ltac:(unfold proper;split;[exact T|cbn [t Bus.offset Bus.size];lia])) as K.
 change (good d st 7 (tap_expr 7 (t (pin (inst l)) 32 0)) (StqWrite.cut (raw st l) 0 7)) in K.
 rewrite StqWrite.cut_zero in K by lia.
 pose proof (NpcDeepIqBranch.equal d st H _ 7 _ _ _ c X K ltac:(split;[exact C|reflexivity])) as N.
 change (raw st l mod 2^7<>c) in J. rewrite (proj2 (Z.eqb_neq _ _) J) in N.
 exact (ReadZero.logical d st H _ _ _ true false Y P N).
Qed.
Lemma zero l:0<=l<8 -> plain (raw st l) -> word st (key (cls l))=0.
Proof.
 intros L [B [I J]]. destruct (flag st (id (en (path l)))) eqn:V.
 2: exact (NpcDeepJalIqAbsent.inactive _ _ _ H L V).
 destruct (proj1 (check _ L)) as (A&D&C&F&R&S&X&M&O).
 pose proof (gate _ _ _ 111 L V J ltac:(lia) A D) as U.
 pose proof (gate _ _ _ 99 L V B ltac:(lia) C F) as Y.
 pose proof (gate _ _ _ 103 L V I ltac:(lia) R S) as Z.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false 3 0 X ltac:(lia) U
    ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as G.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false 1 0 M ltac:(lia) Y
    ltac:(split;[lia|reflexivity]) G) as Q.
 exact (MatchFtqBus.same d st _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false 2 0 O ltac:(lia) Z
    ltac:(split;[lia|reflexivity]) Q)).
Qed.
End Run.
Import MatchFtqRead.
Lemma from_packet init env s j i :
 DutTrace.legal init env s j -> (i<8)%nat ->
 let st:=cycle s j in FrontSweep.known s j (ftq st i) ->
 plain (Sequential.fetch env s j i) ->
 NpcDeepJalRead.dir st (ftq st i) (lane st i)=false.
Proof.
 intros L I st Known C.
 destruct (FrontPacket.origin _ _ _ _ _ L Known) as (h&k&t&p&T&K&_&Last&Alloc&Sent&Src&_).
 destruct (Stq.on_trace _ _ _ _ L) as (d&G&Z).
 destruct (MatchFtqRead.read d st i G Z ltac:(lia)) as (Q&M&_).
 pose proof (proj1 (NpcDeepJalWriteHistory.latest _ _ _ _ _ _ _ L Q M Last)) as D.
 refine (eq_trans D _).
 set (l:=lane st i) in *.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as P.
 destruct (Stq.on_trace _ _ _ _ P) as (g&H&V).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as [e F].
 destruct (linked _ _ _ _ _ _ P Src M) as [Y [_ X]].
 unfold Sequential.fetch,MatchSource.group,MatchSource.provenance_at in C.
 change (plain (MatchSource.instruction (MatchFront.decode s (MatchSource.trace env s j (ftq st i))) l)) in C.
 rewrite Sent in C.
 change (plain (MatchSource.instruction (word (cycle s k) 177195) l)) in C.
 rewrite (IqWordGroup.consistent _ _ _ _ _ _ P Src M),X in C.
 pose proof (NpcDeepJalIqAbsent.clear g (cycle s k) l H V M (eq_trans Y (zero e (cycle s t) F l M C))) as Clear.
 destruct (NpcDeepJalFifoTrace.origin _ _ _ _ _ l (WbRobRetained.prefix _ _ _ _ h L ltac:(lia)) M Alloc) as [Dir _].
 unfold NpcDeepJalWriteHistory.taken,PclenRead.lane_bit.
 change ((Z.shiftr (NpcDeepJalWriteBus.payload (cycle s h)) l mod 2^1=?1)=false).
 rewrite <-Z.bit0_mod,Z.shiftr_spec,Z.add_0_l,Dir,(PipelineFrontDirection.corrected g (cycle s k) _ H),Clear by lia. reflexivity.
Qed.
Theorem direction init env s j i :
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<7)%nat ->
 let st:=cycle s j in ContGate.rst st=true -> ContGate.active st (S i)=true ->
 plain (Sequential.fetch env s j i) ->
 NpcDeepJalRead.dir st (ftq st i) (lane st i)=false.
Proof.
 intros L N I st R A C.
 destruct (PipelineAdjacentOrigin.pair _ _ _ _ L N i I R A) as (U&_&a&m&b&n&B&_).
 destruct (PipelineAdjacentRank.get _ _ _ _ _ _ _ L U B) as (u&J&E&W&_).
 assert (Known:FrontSweep.known s j (ftq st i)).
 { exists u. split;[lia|unfold st;rewrite <- E;exact W]. }
 exact (from_packet _ _ _ _ i L ltac:(lia) Known C).
Qed.
Theorem ordinary init env s j i :
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<7)%nat ->
 let st:=fst(s j) in ContGate.rst st=true -> ContGate.active st (S i)=true -> Npc.ctl st i=false ->
 NpcDeepJalRead.dir st (ftq st i) (lane st i)=false.
Proof.
 intros L N I st R A C.
 exact (direction _ _ _ _ i L N I R A (PipelineAdjacentOpcode.ordinary _ _ _ _ i L N I R A C)).
Qed.
End PipelineAdjacentPlain.
