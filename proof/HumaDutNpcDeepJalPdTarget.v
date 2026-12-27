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
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqEdge.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutArbBus HumaDutStqWrite.
Import ArbBus.
From Huma Require Import HumaDutPclenFifoData.
Import PclenFifoData.
From Huma Require Import HumaDutPclenFifoRead HumaDutPclenFifoMask.
Import PclenFifoRead PclenFifoMask.
From Huma Require Import HumaDutStq HumaDutNpc HumaDutPclenRead HumaDutPclenFifoBus HumaDutPclenFront HumaDutPclenHold HumaDutMatchFtqRead HumaDutMatchReplay.
Import PclenFifoBus MatchReplay.

From Huma Require Import HumaDutPclenFifoEdge HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BEdge
 HumaDutMatchF2BRead HumaDutMatchF2BMask HumaDutMatchHold HumaDutMatchSource HumaDutNpcDeepJalWriteBus
 HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalWritePc.

From Huma Require Import HumaDutNpcDeepJalFifoBits HumaDutMatchDecodeBus HumaDutWbRobRetained
 HumaDutNpcDeepJalWriteControl HumaDutNpcNextDirect HumaDutMatchFtqOrigin.

From Huma Require Import HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment
 HumaDutRobDoneExecute HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract.

From Huma Require Import HumaDutNpcNextCond HumaDutNpcDeepIqBranch HumaDutCsrIrq HumaDutReadRoute
 HumaDutExMulMask HumaDutArbGate HumaDutStqUpdate HumaDutNpcDeepBackActive.

From Huma Require Import HumaDutNpcDeepJalPdKind HumaDutStqFastTypeQBBlocked HumaDutStateNextOnehot
 HumaDutNpcDeepBackLeast HumaDutPtwNextOneHot HumaDutReclaim.

From Huma Require Import HumaDutNpcDeepJalPdVector HumaDutNpcDeepJalPdFirst HumaDutArb.

Module NpcDeepJalPdTarget.
Import NpcDeepJalPdFirst.
Definition out i:=ReadZero.L (nth (Z.to_nat i) [172990;172991;172993;172995;172998;173000;173002;173004] 0)
 338 (Z.to_nat i).
Definition target i:=ExMulMask.sub 160399 105 690 617 (288+32*i) 32.
Definition address st i:=ExMulMask.data st (target i).
Definition trigger i:=Tap 172987 8 (Some i) 332 0.
Lemma checked i : 0<=i<8 ->
 proper 1 (trigger i) /\ ExMulMask.stage 32 Arb.fill (out i) (target i) (tap_expr 1 (trigger i)).
Proof.
 intro L. assert (E:i=Z.of_nat (Z.to_nat i)) by lia. rewrite E. remember (Z.to_nat i) as n.
 do 8 (destruct n;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation V:=(good d st 32).
Lemma one l i : 0<=i<8 -> chosen st i=(i=?l) ->
 V (op (out i)) (if i=?l then address st i else 0).
Proof.
 intros I Y. destruct (checked _ I) as [P T].
 apply (ExMulMask.masked d st H 32 Arb.fill _ _ _ (i=?l) ltac:(lia)
    (ArbGate.expand d st) T).
 pose proof (good_tap d st H 1 (trigger i) ltac:(lia) P) as [B E].
 rewrite E,<-Y. unfold chosen. rewrite <-Reclaim.extract by lia.
 change (0<=bitSlice (word st 172987) i (i+1)<2) in B.
 change (value 1 (bitSlice (word st 172987) i (i+1))=
   value 1 (Z.b2z (bitSlice (word st 172987) i (i+1)=?1))).
 destruct B as [B C]. assert (bitSlice (word st 172987) i (i+1)=0 \/ bitSlice (word st 172987) i (i+1)=1) as [->| ->] by lia;reflexivity.
Qed.
Lemma merge k p n a b x y :
 row_at cells p n=Some (assignment k 32 (VExprBinOp VBinBOr (node a) (node b))) ->
 V (node a) x -> V (node b) y -> V (node k) (Z.lor x y).
Proof.
 intros C X Y. exact (wiring _ _ H _ _ _ _ _ _ C ltac:(lia) (set_bits d st 32 ltac:(lia) _ _ _ _ X Y)).
Qed.
Theorem selected l : 0<=l<8 -> (forall i,0<=i<8 -> chosen st i=(i=?l)) ->
 V (node 173005) (address st l).
Proof.
 intros L C.
 pose proof (one l 0 ltac:(lia) (C 0 ltac:(lia))) as X0.
 pose proof (one l 1 ltac:(lia) (C 1 ltac:(lia))) as X1.
 pose proof (one l 2 ltac:(lia) (C 2 ltac:(lia))) as X2.
 pose proof (one l 3 ltac:(lia) (C 3 ltac:(lia))) as X3.
 pose proof (one l 4 ltac:(lia) (C 4 ltac:(lia))) as X4.
 pose proof (one l 5 ltac:(lia) (C 5 ltac:(lia))) as X5.
 pose proof (one l 6 ltac:(lia) (C 6 ltac:(lia))) as X6.
 pose proof (one l 7 ltac:(lia) (C 7 ltac:(lia))) as X7.
 pose proof (merge 172992 342 0 172990 172991 _ _ ltac:(vm_compute;reflexivity) X0 X1) as Y1.
 pose proof (merge 172994 345 0 172992 172993 _ _ ltac:(vm_compute;reflexivity) Y1 X2) as Y2.
 pose proof (merge 172996 348 0 172994 172995 _ _ ltac:(vm_compute;reflexivity) Y2 X3) as Y3.
 pose proof (merge 172999 351 0 172996 172998 _ _ ltac:(vm_compute;reflexivity) Y3 X4) as Y4.
 pose proof (merge 173001 355 0 172999 173000 _ _ ltac:(vm_compute;reflexivity) Y4 X5) as Y5.
 pose proof (merge 173003 355 596 173001 173002 _ _ ltac:(vm_compute;reflexivity) Y5 X6) as Y6.
 pose proof (merge 173005 357 1 173003 173004 _ _ ltac:(vm_compute;reflexivity) Y6 X7) as Y7.

 assert (E:l=Z.of_nat (Z.to_nat l)) by lia. rewrite E in Y7|-*. remember (Z.to_nat l) as m.
 do 8 (destruct m;[cbn [Z.eqb Pos.eqb Z.of_nat Pos.of_succ_nat Pos.succ] in Y7;
  rewrite ?Z.lor_0_l,?Z.lor_0_r in Y7;exact Y7|]);lia.
Qed.
End Run.
End NpcDeepJalPdTarget.
