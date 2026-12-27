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
From Huma Require Import HumaDutIqWordGroup HumaDutMatchDiagTrace.
Module PipelineTrapStepNop.
Import MatchFront MatchDiagField MatchDiagTrace.
Lemma gate d st l:observed d st -> 0<=l<8 ->
 view (WalkGroup.source st) Fault=1 ->
 MatchSource.instruction (WalkGroup.source st) l=19.
Proof.
 intros H B F. rewrite (IqWordGroup.word_at _ _ H _ B).
 destruct (Z.eq_dec (raw st l) 19) as [D|D];[exact D|].
 pose proof (proj2 (NpcDeepJalIqNop.nop _ _ H _ B D)) as A.
 change (StqWrite.cut (WalkGroup.source st) 394 1=1) in F.
 rewrite (proj1 (proj2 (proj2 (WalkGroup.fields _ _ H)))) in F.
 pose proof (tap_bit d st H 159122 482 381 ltac:(vm_compute;auto)) as P.
 unfold LoadLogic.flag in P. rewrite F in P.
 assert (G:rd d st 160212=value 1 0).
 { apply (compute _ _ H 160212 1 483 719 (VExprUniOp VUniNot (node 159122)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in P. rewrite P. reflexivity. }
 pose proof (tap_bit d st H 160212 483 719 ltac:(vm_compute;auto)) as T.
 rewrite A in T. unfold PhysicalGuard.read in T. change (rd d st 160212=value 1 1) in T. rewrite G in T. discriminate.
Qed.
End PipelineTrapStepNop.
