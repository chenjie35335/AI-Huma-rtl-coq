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
Module NpcDeepBackOwner.
Import NpcDeepIqHistory WbRobRetained.
(* A retained BRU queue row must not launch into a reused ROB slot.
   The ROB id is taken directly from the BRU, without a commit witness. *)
Definition fresh (s:nat->IFF) k l :=
 let n:=Z.to_nat (RobIssueData.source (fst(s k)) l) in
 forall t i, bound s t k i ->
  NpcDeepIqStage.active (fst(s(S t))) i=true ->
  pick (fst(s k)) 1 (NpcDeepIqLayout.take (idx l) i)=1 ->
  unallocated s (S(S t)) (S k) n.
Lemma edge init env s j n k l :
 DutTrace.legal init env s (S j) ->
 NpcNextOrigin.origin s j n=Some (S k,l) -> (0<k)%nat.
Proof.
 intros L O. destruct (NpcNextOrigin.source _ _ _ _ _ O) as (K&_&A&_).
 destruct (proj1 (andb_true_iff _ _) A) as [U _].
 destruct (NpcDeepLaunch.recent _ _ _ _ _ (prefix _ _ _ _ (S k) L ltac:(lia)) U) as [[_ H] _].
 destruct k;[|lia]. pose proof (MatchPipeEdge.begin_reset _ _ _ _ L) as R.
 change (sfind 2 (env 0%nat)=value 1 1) in H.
 unfold MatchDecodeBus.powered,flag,word in R. rewrite H in R. discriminate R.
Qed.
Theorem identify init env s j n k l :
 DutTrace.legal init env s (S j) -> (n<128)%nat ->
 NpcNextOrigin.origin s j n=Some (S k,l) ->
 flag (fst(s k)) (RobExecute.issued l)=true ->
 RobIssueData.source (fst(s k)) l=Z.of_nat n ->
 fresh s k l ->
 exists t m, NpcDeepPickUnique.allocated s j n t m /\ NpcDeepPickAssignment.path s t m k l.
Proof.
 intros L N O A X R.
 destruct (NpcNextOrigin.source _ _ _ _ _ O) as (K&U&_).
 destruct (NpcDeepBackTag.issued _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))
    (edge _ _ _ _ _ _ _ L O) A) as (t&m&(i&H&M&Y)&D&B&E).
 pose proof (proj1 H) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d G].
 assert (V:WbRobEnqueue.targets (fst(s(S t))) n m) by exact (conj B (eq_trans (eq_sym E) X)).
 destruct (WbRobEnqueue.selected _ _ _ _ G N V) as [Z C].
 exists t,m. split;[|exact D].
 split;[|exact (proj1 B)]. split;[|exact C].
 split;[lia|]. split;[exact Z|].
 specialize (R t i H M Y). rewrite X,Nat2Z.id in R.
 intros p J. destruct (Nat.lt_ge_cases p (S k));[apply R|apply U];lia.
Qed.
End NpcDeepBackOwner.
