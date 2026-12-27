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
Module NpcDeepRecord.
Import NpcNextOrigin NpcDeepLaunch NpcDeepRelay.
(* The BRU observation at edge S k comes from the accepted channel at k.
   Ties at the two ROB write ports use the second BRU. *)
Definition source snapshots j old i k l :=
  origin snapshots j (RobPhysical.index old i) = Some (k,l).
Lemma positive start env snapshots j i k l :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in
  Priority.event (env j) (env (S j)) old i -> Npc.ctl old i = true ->
  source snapshots j old i k l -> (0<k<j)%nat.
Proof.
  intros L old E C O.
  destruct (NpcNextOrigin.source _ _ _ _ _ O) as (K & U & _).
  split;[|exact K]. destruct k;[|lia].
  pose proof (NpcNextLife.active _ _ _ _ _ _ L E C U 0%nat ltac:(lia)) as Z0.
  destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & R & _).
  discriminate (Retire.unique _ _ _ _ _ Z0 R).
Qed.
Theorem retired start env snapshots j i k l :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st:=fst (snapshots k) in let ex:=fst (snapshots (S k)) in
  Priority.event (env j) (env (S j)) old i -> Npc.ctl old i = true ->
  source snapshots j old i (S k) l ->
  flag st (RobExecute.issued l) = true /\
  RobIssueData.source st l = RobProgress.address old (Z.of_nat i) /\
  (opcode st l=0 \/ opcode st l=2) /\ forwarded st ex l /\
  Npc.target old i = NpcNextBru.result ex l.
Proof.
  intros L old st ex E C O.
  destruct (NpcNextOrigin.source _ _ _ _ _ O) as (K & U & B & W & Q).
  destruct (proj1 (andb_true_iff _ _) B) as [I A].
  pose proof (NpcNextHistory.earlier _ _ _ _ (S k) L ltac:(lia)) as T.
  destruct (NpcDeepLaunch.recent _ _ _ _ _ T I) as [_ Sent].
  destruct (NpcDeepRelay.issue _ _ _ _ _ T I) as [Valid X].
  refine (conj Sent (conj _ (conj Valid (conj X _)))).
  - destruct X as (_ & _ & _ & _ & _ & _ & _ & _ & Tag).
    exact (eq_trans (eq_sym Tag) (eq_trans (proj1 (Z.eqb_eq _ _) A) (RobProgress.index old i))).
  - destruct (RobPhysical.event _ _ _ _ i L E) as (I0 & C0 & _ & P).
    pose proof (proj1 (P i ltac:(lia))) as N.
    destruct (NpcNextTable.lookup _ N) as [r [D V]].
    pose proof (NpcNextLife.active _ _ _ _ _ _ L E C U) as R.
    pose proof (fun m H => NpcNextLife.preserved _ _ _ N D (U m H)) as F.
    destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
    destruct (Stq.on_trace _ _ _ _ T) as (g & G & Y).
    assert (Head:NpcNextPort.control ex l).
    { unfold NpcNextPort.control. destruct X as [X _].
      change (NpcNextBru.op ex l = opcode st l) in X. now rewrite X. }
    refine (eq_trans (NpcNextRead.target _ _ _ H C0 I0)
      (eq_trans (NpcNextReplay.retain _ _ _ _ _ _ (S k) L V N K _)
        (eq_trans (NpcNextCapture.write _ _ _ _ _
          (PrfEdge.running _ _ _ _ (NpcNextHistory.earlier _ _ _ _ (S (S k)) L ltac:(lia)) (R (S k) ltac:(lia)))
          V (F (S k) ltac:(lia)) N (conj B (conj Head W))) (NpcNextBru.both _ _ G Y l)))).
    intros m M. split;[apply R;lia|].
    destruct (Stq.on_trace _ _ _ _ (NpcNextHistory.earlier _ _ _ _ m L ltac:(lia))) as (g0 & G0 & Y0).
    exact (NpcNextPorts.quiet _ _ _ _ G0 Y0 N D (F m ltac:(lia)) (Q m M)).
Qed.
End NpcDeepRecord.
