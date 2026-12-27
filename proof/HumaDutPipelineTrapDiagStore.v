From Huma Require Import HumaDutPipelineTrapDiagLoad.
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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartTable.
From Huma Require Import HumaDutPipelineTrapDiagPorts.
From Huma Require Import HumaDutNpcNextPort.
From Huma Require Import HumaDutStqFastTypeQFall HumaDutNpcNextCarry.
Module PipelineTrapDiagStore.
Import ReadZero NpcNextGates PipelineTrapDiagPorts.
Lemma fired st n:(n<128)%nat -> StqFastTypeQFall.memory st n=true -> drive st n<>None.
Proof.
 intros N M. destruct (NpcNextLowTable.lookup _ N) as [p [D _]].
 assert (Q:nth_error WbRobEdge.tails n = Some (WbRobEdge.entry n)).
 { exact (nth_error_nth' WbRobEdge.tails WbRobEdge.dummy N). }
 apply existsb_exists in M as [x [I W]].
 pose proof (NpcNextGates.entry _ _ _ _ _ _ _ _ _ _ (proj1 NpcNextGates.tables) Q D) as J.
 rewrite J in I. unfold memories in I. apply in_map_iff in I as [r [<- A]].
 apply filter_In in A as [I F].
 assert (T:In r (NpcNextOther.nodes p)) by (rewrite <- (firstn_skipn 10 (NpcNextOther.nodes p));apply in_or_app;now right).
 unfold drive. rewrite D. unfold ports,branch.
 destruct (NpcNextPort.hit st true (Z.of_nat n) && flag st (id (NpcNextPort.branch true)));[discriminate|]. destruct (NpcNextPort.hit st false (Z.of_nat n) && flag st (id (NpcNextPort.branch false)));[discriminate|].
 intro B. pose proof (proj2 (PipelineTrapDiagLoad.filled _ _ _ B) r T) as X.
 unfold NpcNextOrigin.writes in X. rewrite W in X.
 unfold unconditional in F. destruct (NpcNextOther.ctrl r);discriminate.
Qed.
End PipelineTrapDiagStore.
