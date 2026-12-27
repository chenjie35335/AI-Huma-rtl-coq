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
Module NpcDeepDecision.
Import NpcDeepLaunch NpcDeepRelay.
(* For an RV32 conditional branch, only equality or the relevant ordering
   matters. Two independent operand equalities are unnecessary. *)
Definition test f a b :=
  if (f =? 0) || (f =? 1) then a =? b
  else if (f =? 4) || (f =? 5) then SeqCompare.signed a <? SeqCompare.signed b
  else a <? b.
Lemma compare f a b u v :
  test f a b = test f u v -> NpcNextCond.condition f a b = NpcNextCond.condition f u v.
Proof.
  unfold test,NpcNextCond.condition.
  destruct (f =? 0);[auto|]. destruct (f =? 1);[simpl;congruence|].
  destruct (f =? 4);[auto|]. destruct (f =? 5);[simpl;congruence|].
  destruct (f =? 6);[auto|]. destruct (f =? 7);[simpl;congruence|auto].
Qed.
Definition is_branch st l := Z.testbit (opcode st l) 1.
Definition agrees issue l st ins p :=
  let offset := imm issue l = NpcNextImm.immediate ins in
  is_branch issue l = NpcNextField.br ins /\
  if NpcNextField.br ins then
    let f := LoadHistory.funct3 ins in
    func issue l = f /\ pc issue l = p /\
    test f (x issue l) (y issue l) = test f (SeqCompare.a st) (SeqCompare.b st) /\
    (if SeqTotal.redirect st ins then offset else short issue l = false)
  else if NpcNextField.jalr ins then
    src issue l = true /\ x issue l = SeqCompare.a st /\ offset
  else NpcNextField.jal ins = true /\ src issue l = false /\ pc issue l = p /\ offset.
Theorem refine issue ex l st ins p :
  (opcode issue l=0 \/ opcode issue l=2) -> forwarded issue ex l ->
  agrees issue l st ins p ->
  NpcNextBru.result ex l =
    if SeqTotal.redirect st ins then NpcNextControl.target st ins p else (p+4) mod 2^32.
Proof.
  intros V (O & S0 & F & I & A & R & X & Y & _).
  unfold agrees,is_branch. destruct (NpcNextField.br ins) eqn:B.
  - intros (K & G & P & Z0 & D).
    assert (W:opcode issue l = 2) by (destruct V as [V|V];[rewrite V in K;discriminate|exact V]).
    destruct (NpcNextHistory.branch st ins B) as (M & S & J & E).
    rewrite (PclenDecode.code _ B) in E.
    unfold NpcNextBru.result,NpcNextControl.target.
    rewrite M,S,J,O,W,F,G,X,Y,A,P,R,I,(compare _ _ _ _ _ Z0),<- E.
    destruct (SeqTotal.redirect st ins);cbn [orb andb Z.eqb];rewrite D;[rewrite Z.add_comm|];reflexivity.
  - intros [K D]. assert (W:opcode issue l = 0)
      by (destruct V as [V|V];[exact V|rewrite V in K;discriminate]).
    apply NpcNextHistory.same. unfold NpcNextHistory.inputs_match.
    rewrite B,O,W,S0,X,I,A. unfold NpcNextField.jalr,NpcNextField.jal in D.
    destruct (103 =? LoadHistory.key ins);tauto.
Qed.
Lemma relaxed issue ex l st ins p :
  forwarded issue ex l -> NpcNextHistory.inputs_match ex l st ins p ->
  agrees issue l st ins p.
Proof.
  intros (O & S0 & F & I & A & R & X & Y & _).
  unfold NpcNextHistory.inputs_match,agrees,is_branch,NpcNextField.jalr,NpcNextField.jal.
  rewrite O,S0,F,I,A,R,X,Y. destruct (NpcNextField.br ins) eqn:B.
  - intros (K & G & U & V & P & Z0). rewrite K,(PclenDecode.code _ B) in *.
    rewrite U,V. repeat split;auto.
  - destruct (103 =? LoadHistory.key ins);[intros [K D]|intros [J [K D]]];rewrite K;split;[reflexivity|exact D|reflexivity|auto].
Qed.
End NpcDeepDecision.
