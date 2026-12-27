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
From Huma Require Import HumaDutNpcDeepIndex HumaDutNpcDeepPorts HumaDutNpcDeepStable HumaDutNpcDeepLength
  HumaDutPclenRead HumaDutMatchFtqRead HumaDutPclenFifoOrigin HumaDutPclenShared HumaDutMatchSource HumaDutMatchFront.
Module NpcDeepAgree.
Import NpcDeepPorts NpcDeepStable MatchFtqRead.
Definition pointer (snapshots:nat->IFF) k l j i :=
  let issued:=fst (snapshots k) in let old:=fst (snapshots j) in
  NpcDeepIndex.addr (issue l) issued 6 = ftq old i /\
  NpcDeepIndex.addr (issue l) issued 3 = lane old i /\
  retained snapshots k j (ftq old i).
Lemma selected seed env snapshots j i k l :
  DutTrace.legal seed env snapshots j -> (i<8)%nat -> (k<=j)%nat ->
  pointer snapshots k l j i ->
  let issued:=fst (snapshots k) in let old:=fst (snapshots j) in
  NpcDeepRelay.pc issued l = Capture.prior old i HumaDutSlotsBank0.pc pc_in /\
  NpcDeepRelay.short issued l = (word old (Npc.rvc i) =? 1).
Proof.
  intros L I K (Q & A & R) issued old.
  destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  destruct (Stq.on_trace _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L K)) as [g [G V]].
  destruct (PclenRead.read d old i H U I) as (F & O & M).
  destruct (unchanged _ _ _ _ _ _ _ L K F O R) as [P T].
  unfold old,issued. rewrite (issuing _ _ _ G V), (retiring _ _ _ H U I).
  change (entry (fst (snapshots k)) (NpcDeepIndex.addr (issue l) (fst (snapshots k)) 6)
    (NpcDeepIndex.addr (issue l) (fst (snapshots k)) 3) =
    entry (fst (snapshots j)) (ftq old i) (lane old i) /\
    NpcDeepRelay.short (fst (snapshots k)) l = (word (fst (snapshots j)) (Npc.rvc i) =? 1)).
  unfold old in *. rewrite Q,A,P. split;[reflexivity|].
  rewrite (proj2 (proj2 (NpcDeepLength.issue_bit _ _ l G V))),Q,A,M,T. reflexivity.
Qed.
Lemma length32 seed env snapshots j i : DutTrace.legal seed env snapshots j -> (i<8)%nat ->
  PclenSharedNext.fallback env snapshots j i -> word (fst (snapshots j)) (Npc.rvc i) = 0.
Proof.
  intros L I. unfold PclenSharedNext.fallback.
  destruct (MatchSource.provenance_at env snapshots j i) eqn:E;intro W.
  - exact (PclenFifoOrigin.fixed _ _ _ _ _ L I W).
  - exact (PclenShared.fixed _ _ _ _ _ _ L I E).
Qed.
Import NpcDeepDecision NpcDeepRelay.
Definition from_ftq env snapshots j i k l st ins :=
  let issued:=fst (snapshots k) in
  let offset:=imm issued l=NpcNextImm.immediate ins in
  is_branch issued l=NpcNextField.br ins /\
  if NpcNextField.br ins then
    let f:=LoadHistory.funct3 ins in
    func issued l=f /\ pointer snapshots k l j i /\
    test f (x issued l) (y issued l)=test f (SeqCompare.a st) (SeqCompare.b st) /\
    (if SeqTotal.redirect st ins then offset else PclenSharedNext.fallback env snapshots j i)
  else if NpcNextField.jalr ins then
    src issued l=true /\ x issued l=SeqCompare.a st /\ offset
  else NpcNextField.jal ins=true /\ src issued l=false /\ pointer snapshots k l j i /\ offset.
Lemma derive seed env snapshots j i k l st ins :
  DutTrace.legal seed env snapshots j -> (i<8)%nat -> (k<=j)%nat ->
  from_ftq env snapshots j i k l st ins ->
  agrees (fst (snapshots k)) l st ins (Capture.prior (fst (snapshots j)) i HumaDutSlotsBank0.pc pc_in).
Proof.
  intros L I K [B D]. split;[exact B|].
  destruct (NpcNextField.br ins) eqn:E.
  - destruct D as (F & P & T & Y). destruct (selected _ _ _ _ _ _ _ L I K P) as [W R].
    refine (conj F (conj W (conj T _))). destruct (SeqTotal.redirect st ins);[exact Y|].
    rewrite R,(length32 _ _ _ _ _ L I Y). reflexivity.
  - destruct (NpcNextField.jalr ins);[exact D|].
    destruct D as (J & X & P & Y).
    exact (conj J (conj X (conj (proj1 (selected _ _ _ _ _ _ _ L I K P)) Y))).
Qed.
End NpcDeepAgree.
