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
From Huma Require Import HumaDutNpcDeepRelay HumaDutNpcNextRead HumaDutNpcNextTable
 HumaDutNpcNextStage HumaDutNpcNextCapture HumaDutNpcNextReplay HumaDutNpcNextPorts
 HumaDutNpcNextPending HumaDutPrfEdge HumaDutRobDonePhysical HumaDutRobDoneProgress HumaDutStq HumaDutNpc.
From Huma Require Import HumaDutNpcDeepRecord HumaDutNpcNextImm HumaDutNpcNextField HumaDutNpcNextControl
 HumaDutPclenDecode HumaDutLoadHistory HumaDutSeqTotal HumaDutSeqCompare.
From Huma Require Import HumaDutNpcDeepDecision HumaDutPclenQueue HumaDutMatchReplay HumaDutMatchRobPath
 HumaDutPclenSharedNext HumaDutModeNextPolicy HumaDutChecker HumaDutNoWrite HumaDutFetchLine HumaDutRdStep
 HumaDutIrqExact HumaDutIrqPolicy HumaDutSlotsBank0 HumaDutCapture0 HumaDutEdgeRetire HumaDutMemStep HumaDutLdEnable HumaDutRedirect.
From Huma Require Import HumaDutNpcDeepPulse HumaDutNpcDeepQuiet HumaDutNpcDeepQueue.
From Huma Require Import HumaDutNpcDeepProtect.
From Huma Require Import HumaDutNpcDeepAgree HumaDutNpcDeepExposed.
From Huma Require Import HumaDutNpcDeepFtq HumaDutNpcDeepRob HumaDutNpcDeepRaw HumaDutStqFastTypeLink.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutStqWrite HumaDutNpcDeepIqTree HumaDutNpcDeepIqFf HumaDutNpcDeepIqEdge HumaDutGprOpIqPacket HumaDutNpcDeepIndex HumaDutNpcDeepPorts.
Module NpcDeepIqPayload.
Import MatchTree MatchExtract NpcDeepIqTree NpcDeepIqFf NpcDeepRelay.
Definition wires_at st l u m :=
 NpcDeepDecision.is_branch st l=(cut (word u (branch m)) 0 1=?1) /\
 imm st l=cut (word u (235514+35*Z.of_nat m)) 0 32 /\
 func st l=cut (word u (235511+35*Z.of_nat m)) 0 3 /\
 NpcDeepIndex.addr (NpcDeepPorts.issue l) st 6=cut (word u (235508+35*Z.of_nat m)) 0 6 /\
 NpcDeepIndex.addr (NpcDeepPorts.issue l) st 3=cut (word u (235510+35*Z.of_nat m)) 0 3.
Lemma transfer st l u m : (m<8)%nat ->
 NpcDeepIqEdge.same (word st (RobIssueData.channel l)) (GprOpIqPacket.payload (contents u (bus m))) ->
 wires_at st l u m.
Proof.
 intros M D. destruct (wires _ M) as (W & B & I & F & Q & R).
 pose proof (well_bus _ M) as V.
 pose proof (D Op) as O. pose proof (D Imm) as A. pose proof (D F3) as H.
 pose proof (D Ftq) as G. pose proof (D Lane) as T.
 cbn [start width] in O,A,H,G,T.
 rewrite GprOpIqPacket.low in O,A,H by lia. rewrite GprOpIqPacket.high in G,T by lia.
 unfold wires_at. repeat apply conj.
 - unfold NpcDeepDecision.is_branch,NpcDeepLaunch.opcode,NpcDeepLaunch.field.
   change StqWrite.cut with cut. rewrite O,<-Reclaim.extract by lia.
   change ((cut (bitSlice (contents u (bus m)) 0 (0+5)) 1 1=?1)=(cut (word u (branch m)) 0 1=?1)).
   rewrite (nested _ 0 5 1 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
   exact (f_equal (fun x=>x=?1) (extract u _ 1 1 _ _ V ltac:(lia) ltac:(lia) ltac:(lia) B)).
 - exact (eq_trans A (extract u _ 75 32 _ _ V ltac:(lia) ltac:(lia) ltac:(lia) I)).
 - exact (eq_trans H (extract u _ 114 3 _ _ V ltac:(lia) ltac:(lia) ltac:(lia) F)).
 - exact (eq_trans G (extract u _ 134 6 _ _ V ltac:(lia) ltac:(lia) ltac:(lia) Q)).
 - exact (eq_trans T (extract u _ 131 3 _ _ V ltac:(lia) ltac:(lia) ltac:(lia) R)).
Qed.
End NpcDeepIqPayload.
