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
Module NpcDeepLifeArrival.
Import NpcDeepIqHistory WbRobRetained NpcDeepLifeWindow.
Definition safe (s:nat->IFF) k l :=
 let n:=Z.to_nat (RobIssueData.source (fst(s k)) l) in
 forall t m i, bound s t k i ->
  NpcDeepIqStage.active (fst(s(S t))) i=true ->
  pick (fst(s k)) 1 (NpcDeepIqLayout.take (idx l) i)=1 ->
  NpcDeepPickAssignment.path s t m k l ->
  RobEnqueue.active (fst(s(S t))) m ->
  RobIssueData.source (fst(s k)) l=RobDispatch.index (fst(s(S t))) m ->
  NpcDeepLifeGiven.branch (fst(s(S t))) m ->
  NpcDeepLifeCarry.orderly s (S t) k n \/
  (NpcDeepLifeShort.short s (S t) k \/
   NpcDeepLifeBudget.bounded s (S t) k (RobEnqueue.rank (fst(s(S t))) m)) \/
  (forall q,(S t<q<k)%nat -> holds (fst(s q)) n).
Theorem identify init env s j n k l :
 DutTrace.legal init env s (S j) -> (n<128)%nat ->
 NpcNextOrigin.origin s j n=Some (S k,l) ->
 flag (fst(s k)) (RobExecute.issued l)=true ->
 RobIssueData.source (fst(s k)) l=Z.of_nat n ->
 safe s k l ->
 exists t m, NpcDeepPickUnique.allocated s j n t m /\ NpcDeepPickAssignment.path s t m k l.
Proof.
 intros L N O A X R.
 destruct (NpcNextOrigin.source _ _ _ _ _ O) as (K&U&I&_).
 pose proof (prefix _ _ _ _ (S k) L ltac:(lia)) as Lk.
 pose proof (DutEdge.previous _ _ _ _ Lk) as P.
 destruct (NpcDeepLifeGiven.issued _ _ _ _ _ P
    (NpcDeepBackOwner.edge _ _ _ _ _ _ _ L O) A) as (t&m&(i&H&M&Y)&D&Br&B&E).
 pose proof (proj1 H) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d G].
 assert (V:WbRobEnqueue.targets (fst(s(S t))) n m) by exact (conj B (eq_trans (eq_sym E) X)).
 destruct (WbRobEnqueue.selected _ _ _ _ G N V) as [Z C].
 exists t,m. split;[|exact D].
 split;[|exact (proj1 B)]. split;[|exact C].
 split;[lia|]. split;[exact Z|].
 specialize (R t m i H M Y D B E Br). rewrite X,Nat2Z.id in R.
 destruct (Frame.at_edge _ _ _ _ P) as [e J].
 pose proof (NpcDeepLifeRow.duration _ _ _ _ _ _ P H
  (NpcDeepBackRead.current _ _ l _ J (proj1 (proj2 H)) Y)) as Run.
 assert (W:unallocated s (S(S t)) (S k) n).
 { destruct R as [R|[R|R]].
   - destruct (proj1 (andb_true_iff _ _) I) as [I0 _].
     destruct (NpcDeepLaunch.recent _ _ _ _ _ Lk I0) as [[_ J0] _].
     assert (K0:MatchDecodeBus.powered (env k)=true).
     { change (sfind 2 (env k)=value 1 1) in J0.
       unfold MatchDecodeBus.powered,flag,word. rewrite J0. reflexivity. }
     exact (NpcDeepLifeCarry.segment _ _ _ _ _ _ _ Lk T N V Br Run K0 R).
   - destruct (RobEnqueue.position _ _ G _ B) as [Rank A1].
     destruct R as [Delay|R];[pose proof (NpcDeepLifeShort.below _ _ _ _ _ _ P Run Rank Delay) as R|];
     exact (NpcDeepLifeBudget.protect _ _ _ _ _ _ _ Lk N
       (eq_trans (eq_sym A1) (proj2 V)) Run R).
   - exact (proj2 (segment _ _ _ _ _ _ Lk T N Z Run R)). }
 intros p Q. destruct (Nat.lt_ge_cases p (S k));[apply W|apply U];lia.
Qed.
End NpcDeepLifeArrival.
