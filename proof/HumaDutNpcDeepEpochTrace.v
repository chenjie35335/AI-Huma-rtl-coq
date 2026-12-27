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
From Huma Require Import HumaDutNpcDeepDispatch HumaDutNpcDeepIqTag HumaDutNpcDeepIqTagCert HumaDutNpcDeepIqPull HumaDutNpcDeepIqHistory HumaDutNpcDeepIqLatest HumaDutNpcDeepStable HumaDutMatchFtqRead HumaDutGprOrigin HumaDutRobDonePhysical HumaDutNpcDeepInverse HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepIqNext HumaDutNpcDeepSrcIssue.
From Huma Require Import HumaDutNpcDeepSrcNext HumaDutNpcDeepPickAssignment HumaDutWbRobLatest
 HumaDutRobDonePort HumaDutMatchRobPath HumaDutNpcDeepFlow.
From Huma Require Import HumaDutNpcDeepBackTag HumaDutNpcDeepIqStage HumaDutNpcDeepIqLayout HumaDutNpcDeepIqActive HumaDutNpcDeepPickOrder HumaDutNpcDeepPickUnique HumaDutNpcDeepPickCapacity HumaDutNpcDeepPickCircuit
 HumaDutWbRobEnqueue HumaDutWbRobEdge HumaDutRobDoneDispatch HumaDutRobDoneEnqueue HumaDutMatchPipeEdge HumaDutNpcDeepPickNext.
From Huma Require Import HumaDutNpcDeepBackOwner HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeRow
 HumaDutNpcDeepBackRead HumaDutNpcDeepLifeBudget HumaDutNpcDeepLifeShort.
From Huma Require Import HumaDutNpcDeepLifeCarry HumaDutNpcDeepLifeGiven.
From Huma Require Import HumaDutNpcDeepEpochOnce HumaDutNpcDeepEpochPut HumaDutNpcDeepPickRequest
 HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeArrival HumaDutNpcNextPort HumaDutNpcNextPacket HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepEpochUnique.
From Huma Require Import HumaDutNpcDeepEpochEarlier.
Module NpcDeepEpochTrace.
Import NpcDeepIqHistory WbRobRetained NpcDeepLifeWindow NpcDeepEpochUnique NpcDeepEpochEarlier.
Definition local (s:nat->IFF) n k l :=
 forall t m, WbRobEnqueue.targets (fst(s(S t))) n m ->
  NpcDeepLifeGiven.branch (fst(s(S t))) m ->
  NpcDeepPickAssignment.path s t m k l ->
  guarded s (S t) k n \/
  (NpcDeepLifeShort.short s (S t) k \/
   NpcDeepLifeBudget.bounded s (S t) k (RobEnqueue.rank (fst(s(S t))) m)) \/
  (forall q,(S t<q<k)%nat -> holds (fst(s q)) n).
Definition policy env s n k :=
 forall p b,(p<=k)%nat -> seen s n p b ->
 (forall q,(p<=q<k)%nat -> running env s q) ->
 local s n p b.
Theorem recover init env s n k l :
 DutTrace.legal init env s (S k) -> (n<128)%nat ->
 seen s n k l -> policy env s n k -> owned s n k l.
Proof.
 revert l. induction k as [k IH] using lt_wf_ind. intros l L N I R.
 destruct (launch _ _ _ _ _ _ L I) as (K&K0&A&X).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (NpcDeepLifeGiven.issued _ _ _ _ _ P K A) as (t&m&(i&H&M&Y)&D&Br&B&E).
 pose proof (proj1 H) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d G].
 assert (V:WbRobEnqueue.targets (fst(s(S t))) n m) by exact (conj B (eq_trans (eq_sym E) X)).
 destruct (WbRobEnqueue.selected _ _ _ _ G N V) as [Z C].
 exists t,m. split;[|exact D].
 split;[|exact (proj1 B)]. split;[|exact C].
 split;[lia|]. split;[exact Z|].
 destruct (Frame.at_edge _ _ _ _ P) as [e J].
 pose proof (NpcDeepLifeRow.duration _ _ _ _ _ _ P H
  (NpcDeepBackRead.current _ _ l _ J (proj1 (proj2 H)) Y)) as Run.
 destruct (R k l ltac:(lia) I ltac:(intros;lia) t m V Br D) as [U|[U|U]].
 - refine (NpcDeepEpochEarlier.segment _ _ _ _ _ _ _ _ L T N V Br D Run K0 _ U).
   intros p b Q Hit. refine (IH p (proj2 Q) b (prefix _ _ _ _ (S p) L ltac:(lia)) N Hit _).
   intros u h B0 Seen Chain. apply (R u h ltac:(lia) Seen).
   intros r F. destruct (Nat.lt_ge_cases r p);[apply Chain|apply Run];lia.
 - destruct (RobEnqueue.position _ _ G _ B) as [Rank A1].
   destruct U as [Delay|U];[pose proof (NpcDeepLifeShort.below _ _ _ _ _ _ P Run Rank Delay) as U|];
   exact (NpcDeepLifeBudget.protect _ _ _ _ _ _ _ L N
     (eq_trans (eq_sym A1) (proj2 V)) Run U).
 - exact (proj2 (NpcDeepLifeWindow.segment _ _ _ _ _ _ L T N Z Run U)).
Qed.
End NpcDeepEpochTrace.
