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

From Huma Require Import HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge HumaDutNpcDeepJalFifoMux
 HumaDutMatchDecodeBus HumaDutWbRobRetained HumaDutNpcDeepJalWriteControl HumaDutNpcNextDirect HumaDutMatchFtqOrigin.

From Huma Require Import HumaDutNpcDeepJalFifoLane HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBase
 HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract.

From Huma Require Import HumaDutNpcDeepJalFifoControl HumaDutNpcNextCond HumaDutNpcDeepIqBranch
 HumaDutCsrIrq HumaDutReadRoute HumaDutExMulMask HumaDutArbGate HumaDutStqUpdate HumaDutNpcDeepBackActive.

From Huma Require Import HumaDutNpcDeepJalPdKind HumaDutStqFastTypeQBBlocked HumaDutStateNextOnehot
 HumaDutNpcDeepBackLeast HumaDutPtwNextOneHot HumaDutReclaim.

From Huma Require Import HumaDutNpcDeepJalPdVector HumaDutNpcDeepJalPdFirst HumaDutArb.

From Huma Require Import HumaDutNpcDeepJalPdTarget.
Module NpcDeepJalPdVote.
Import NpcDeepJalPdKind NpcDeepJalPdFirst NpcDeepJalPdTarget.
Definition direct st l x:= kind st l=3 /\ first st l /\
 address st l=(NpcDeepJalFifoBase.fetch st+4*l+NpcNextDirect.offset_j x) mod 2^32.
Theorem corrected d st l x : observed d st -> routed d st -> 0<=l<8 ->
 direct st l x -> NpcDeepJalFifoControl.corrected st l x.
Proof.
 intros H U L [J [F A]].
 destruct (jal _ _ _ H U L J) as [T R].
 pose proof (least _ _ _ H L F T) as Y.
 destruct (active _ _ _ H L T R (eq_trans (Y l L) (Z.eqb_refl l))) as [K B].
 split.
 - apply Z.eqb_eq in T. rewrite T. reflexivity.
 - pose proof (selected d st H l L Y) as S0.
   pose proof (LoadLogic.mux d st H 277360 357 425 32 173008 (node 173005)
     (tap_expr 32 (Tap 172939 846 (Some 0) 310 114)) _ _ _ ltac:(vm_compute;reflexivity)
      ltac:(lia) B S0 (good_tap d st H 32 (Tap 172939 846 (Some 0) 310 114) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))) as V.
   change (good d st 32 (node 277360) (address st l)) in V.
   destruct (U 366584 1%nat 1980%nat ltac:(vm_compute;auto)) as [v G].
   assert (W:good d st 32 (node 277362) (address st l)).
   { destruct V as [Z E]. split;[exact Z|].
     apply (compute d st H 277362 32 358 411 (VExprCond (node 172988) (node 277360) (node 366584))
       _ ltac:(vm_compute;reflexivity)). apply Pack.resize_same;[lia|exact Z|].
     unfold ev,node. cbn [evalExpr]. unfold ev,node in E. cbn [evalExpr] in E.
     unfold PhysicalGuard.read in K. unfold rd in G. rewrite K,E,G. reflexivity. }
   rewrite <-A. exact (same d st _ _ _ (LoadLogic.mux d st H 277363 359 174 32 172988 (node 277362)
     (tap_expr 32 (Tap 160399 617 (Some 544) 105 690)) _ _ _ ltac:(vm_compute;reflexivity)
      ltac:(lia) K W (good_tap d st H 32 (Tap 160399 617 (Some 544) 105 690) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)))).
Qed.
End NpcDeepJalPdVote.
