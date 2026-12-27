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
From Huma Require Import HumaDutNpcDeepIqPayload HumaDutNpcDeepIqBranch HumaDutNpcDeepIqHistory HumaDutNpcDeepFlow HumaDutNpcDeepInverse HumaDutMatchDecodeBus HumaDutMatchPipeEdge HumaDutMatchLatch HumaDutMatchPipe.
Module NpcDeepIqPull.
Import NpcDeepFlow NpcDeepRelay MatchDecodeBus MatchExtract.
Definition fields st l z :=
 NpcDeepDecision.is_branch st l=(StqFastTypeLink.kind z=?4) /\
 imm st l=cut z 58 32 /\ func st l=cut z 97 3 /\
 NpcDeepIndex.addr (NpcDeepPorts.issue l) st 6=cut z 118 6 /\
 NpcDeepIndex.addr (NpcDeepPorts.issue l) st 3=cut z 115 3.
Lemma canonical x : NpcDeepInverse.branch x=true -> negb ((x=?1)||(x=?2))=(x=?4).
Proof.
 unfold NpcDeepInverse.branch. rewrite !orb_true_iff,!Z.eqb_eq.
 intros [[->| ->]| ->];reflexivity.
Qed.
Theorem trace init env s t m k l :
 DutTrace.legal init env s k ->
 (forall q,(S t<=q<k)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 NpcDeepIqHistory.path s t m k l ->
 let z:=word (fst (s t)) (in_key m) in
 NpcDeepInverse.branch (StqFastTypeLink.kind z)=true ->
 fields (fst(s k)) l z.
Proof.
 intros L P A z C.
 pose proof (NpcDeepIqHistory.arrived _ _ _ _ _ _ _ L P A) as E.
 destruct A as (i&p&[T _]&M&_).
 destruct (NpcDeepIqPayload.transfer _ _ _ _ M E) as (B&I&F&Q&R).
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as U.
 destruct (Frame.at_edge _ _ _ _ U) as [d H].
 pose proof (MatchPipeEdge.rename _ _ _ _ _ U M) as V.
 change ((cut (word (fst (s (S t))) (rkey m)) 0 32,cut (word (fst (s (S t))) (rkey m+2)) 0 6,cut (word (fst (s (S t))) (rkey m+4)) 0 3)=
   (cut z 180 32,cut z 118 6,cut z 115 3)) in V.
 injection V as _ G D.
 unfold fields. repeat apply conj.
 - rewrite B,(NpcDeepIqBranch.signal _ _ _ H M),(latchR _ _ _ _ _ Kind U M).
   exact (canonical _ C).
 - rewrite I. replace (235514+35*Z.of_nat m) with (ren Imm m) by (unfold ren,rkey;lia).
   exact (latchR _ _ _ _ _ Imm U M).
 - rewrite F. replace (235511+35*Z.of_nat m) with (ren Fn3 m) by (unfold ren,rkey;lia).
   exact (latchR _ _ _ _ _ Fn3 U M).
 - rewrite Q. replace (235508+35*Z.of_nat m) with (rkey m+2) by (unfold rkey;lia). exact G.
 - rewrite R. replace (235510+35*Z.of_nat m) with (rkey m+4) by (unfold rkey;lia). exact D.
Qed.
End NpcDeepIqPull.
