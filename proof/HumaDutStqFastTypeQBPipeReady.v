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
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack HumaDutStqFastTypeQBValid.
From Huma Require Import HumaDutStqFastTypeQBAlive HumaDutStqFastTypeQBLaneDrop HumaDutStqFastTypeQBFireRoute HumaDutReadRoute HumaDutRobDoneBase.
From Huma Require Import HumaDutStqFastTypeQBPipeDecode HumaDutRobDoneTally HumaDutRobDoneGrant HumaDutRobDoneSend HumaDutCsrIrq HumaDutStqFastTypeQBNoKill HumaDutResetOffers HumaDutResetRename HumaDutStateNextOnce HumaDutRobDoneHead HumaDutNpcNextCache.
From Huma Require Import HumaDutStqFastTypeQBPipeOffer .
From Huma Require Import HumaDutStqFastTypeQBPipeStop HumaDutRobDoneEnqueue.
Module StqFastTypeQBPipeReady.
Import RobTally StqFastTypeQBPipeStop.
Section Ready.
Context {d st} (H:observed d st).
Lemma ready i : (i<8)%nat -> take_rename st=true -> offer st i=true -> RobEnqueue.active st i.
Proof.
 intros I R O. apply (proj2 (RobSend.accept _ _ H _ I)).
 pose proof (drive H _ I R O) as Y.
 apply (ReadRoute.bit_value d st).
 pose proof (low H 0 ltac:(lia) R) as X0.
 pose proof (low H 1 ltac:(lia) R) as X1.
 pose proof (low H 2 ltac:(lia) R) as X2.
 pose proof (low H 3 ltac:(lia) R) as X3.
 pose proof (low H 4 ltac:(lia) R) as X4.
 pose proof (low H 5 ltac:(lia) R) as X5.
 pose proof (low H 6 ltac:(lia) R) as X6.

 unfold PhysicalGuard.read in X0,X1,X2,X3,X4,X5,X6. cbn [id stop nth] in X0,X1,X2,X3,X4,X5,X6.
 do 8 (destruct i;[shelve|]);lia. Unshelve.
 - exact Y.
 - pose proof (RobGrant.logical_not _ _ H 223728 451 928 223710 _ ltac:(vm_compute;reflexivity) X0) as P.
   exact (CsrIrq.land _ _ H 223729 453 8 223721 223728 true true ltac:(vm_compute;reflexivity) Y P).
 - assert (U:PhysicalGuard.read d st 223746 false).
   { apply (compute _ _ H 223746 1 451 929 (VExprUniOp VUniOr (join 8 2 (RV.lit 6 0) (join 2 1 (node 223727) (node 223710)))) _ ltac:(vm_compute;reflexivity)).
     unfold ev,RV.resize,RV.cast,join,node. cbn [evalExpr]. try (unfold RV.resize,RV.cast;cbn [evalExpr]). rewrite X1,X0. reflexivity. }
   pose proof (RobGrant.logical_not _ _ H 223747 453 9 223746 _ ltac:(vm_compute;reflexivity) U) as P.
   exact (CsrIrq.land _ _ H 223748 455 297 223741 223747 true true ltac:(vm_compute;reflexivity) Y P).
 - assert (U:PhysicalGuard.read d st 223765 false).
   { apply (compute _ _ H 223765 1 451 930 (VExprUniOp VUniOr (join 8 2 (join 6 1 (RV.lit 5 0) (node 223745)) (join 2 1 (node 223727) (node 223710)))) _ ltac:(vm_compute;reflexivity)).
     unfold ev,RV.resize,RV.cast,join,node. cbn [evalExpr]. try (unfold RV.resize,RV.cast;cbn [evalExpr]). rewrite X2,X1,X0. reflexivity. }
   pose proof (RobGrant.logical_not _ _ H 223766 453 10 223765 _ ltac:(vm_compute;reflexivity) U) as P.
   exact (CsrIrq.land _ _ H 223767 455 298 223760 223766 true true ltac:(vm_compute;reflexivity) Y P).
 - assert (U:PhysicalGuard.read d st 223784 false).
   { apply (compute _ _ H 223784 1 451 931 (VExprUniOp VUniOr (join 8 4 (RV.lit 4 0) (join 4 2 (join 2 1 (node 223764) (node 223745)) (join 2 1 (node 223727) (node 223710))))) _ ltac:(vm_compute;reflexivity)).
     unfold ev,RV.resize,RV.cast,join,node. cbn [evalExpr]. try (unfold RV.resize,RV.cast;cbn [evalExpr]). rewrite X3,X2,X1,X0. reflexivity. }
   pose proof (RobGrant.logical_not _ _ H 223785 453 11 223784 _ ltac:(vm_compute;reflexivity) U) as P.
   exact (CsrIrq.land _ _ H 223786 455 299 223779 223785 true true ltac:(vm_compute;reflexivity) Y P).
 - assert (U:PhysicalGuard.read d st 223803 false).
   { apply (compute _ _ H 223803 1 451 932 (VExprUniOp VUniOr (join 8 4 (join 4 1 (RV.lit 3 0) (node 223783)) (join 4 2 (join 2 1 (node 223764) (node 223745)) (join 2 1 (node 223727) (node 223710))))) _ ltac:(vm_compute;reflexivity)).
     unfold ev,RV.resize,RV.cast,join,node. cbn [evalExpr]. try (unfold RV.resize,RV.cast;cbn [evalExpr]). rewrite X4,X3,X2,X1,X0. reflexivity. }
   pose proof (RobGrant.logical_not _ _ H 223806 453 12 223803 _ ltac:(vm_compute;reflexivity) U) as P.
   exact (CsrIrq.land _ _ H 223807 455 300 223798 223806 true true ltac:(vm_compute;reflexivity) Y P).
 - assert (U:PhysicalGuard.read d st 223824 false).
   { apply (compute _ _ H 223824 1 451 933 (VExprUniOp VUniOr (join 8 4 (join 4 2 (RV.lit 2 0) (join 2 1 (node 223802) (node 223783))) (join 4 2 (join 2 1 (node 223764) (node 223745)) (join 2 1 (node 223727) (node 223710))))) _ ltac:(vm_compute;reflexivity)).
     unfold ev,RV.resize,RV.cast,join,node. cbn [evalExpr]. try (unfold RV.resize,RV.cast;cbn [evalExpr]). rewrite X5,X4,X3,X2,X1,X0. reflexivity. }
   pose proof (RobGrant.logical_not _ _ H 223825 453 13 223824 _ ltac:(vm_compute;reflexivity) U) as P.
   exact (CsrIrq.land _ _ H 223826 455 301 223818 223825 true true ltac:(vm_compute;reflexivity) Y P).
 - assert (U:PhysicalGuard.read d st 223845 false).
   { apply (compute _ _ H 223845 1 451 934 (VExprUniOp VUniOr (join 8 4 (join 4 2 (join 2 1 (RV.lit 1 0) (node 223823)) (join 2 1 (node 223802) (node 223783))) (join 4 2 (join 2 1 (node 223764) (node 223745)) (join 2 1 (node 223727) (node 223710))))) _ ltac:(vm_compute;reflexivity)).
     unfold ev,RV.resize,RV.cast,join,node. cbn [evalExpr]. try (unfold RV.resize,RV.cast;cbn [evalExpr]). rewrite X6,X5,X4,X3,X2,X1,X0. reflexivity. }
   pose proof (RobGrant.logical_not _ _ H 223846 453 14 223845 _ ltac:(vm_compute;reflexivity) U) as P.
   exact (CsrIrq.land _ _ H 223847 455 302 223840 223846 true true ltac:(vm_compute;reflexivity) Y P).
Qed.
End Ready.
End StqFastTypeQBPipeReady.
