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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutNpcNextMux HumaDutIrqPolicy HumaDutIrqExact
 HumaDutCsrIrq HumaDutLdStep HumaDutRdStep HumaDutRedirect HumaDutDirectTrap
 HumaDutRedirectStep.
From Huma Require Import HumaDutNpcNextImm HumaDutNpcNextField HumaDutNpcNextStep.
From Huma Require Import HumaDutNpcNextControl HumaDutNpcNextBru HumaDutNpcNextCond HumaDutStq.
From Huma Require Import HumaDutNpcNextHistory HumaDutNpcNextRead HumaDutNpcNextTable
  HumaDutNpcNextPacket HumaDutNpcNextPort HumaDutNpcNextStage HumaDutNpcNextCapture
  HumaDutPrfEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcNextReplay HumaDutNpcNextOther HumaDutNpcNextLowTable HumaDutReadZero.
From Huma Require Import HumaDutPipelineTrapDiagPorts HumaDutNpcNextLife HumaDutNpcNextOrigin
 HumaDutWbRobEdge HumaDutRobDoneIndex HumaDutGprOrigin HumaDutGprOriginMatch HumaDutWbRobOrigin
 HumaDutSqNextUpdate HumaDutSqNextEntries HumaDutSqNextAlloc HumaDutSqNextDispatch
 HumaDutMatchWrite HumaDutMatchPath HumaDutMatchDispatch HumaDutMatchLatch HumaDutMatchHistory
 HumaDutMatchMux HumaDutMatchReplay HumaDutStqWrite.
Module PipelineTrapDiagHistory.
Import PipelineTrapDiagPorts ReadZero.
Definition keep (st:State) n:=SqNextUpdate.running st && negb (WbRobEdge.replaced st n).
Fixpoint last (s:nat->IFF) j n:option Z:=
 match j with
 | O=>None
 | S t=>let d:=fst(s t) in
    if keep d n then match drive d n with Some y=>Some y|None=>last s t n end
    else None
 end.
Lemma allocated init env s j n:DutTrace.legal init env s (S j) -> (n<128)%nat ->
 StqWrite.cut (SqNextUpdate.packet (fst(s(S j))) (SqNextAlloc.route (n mod 8) (n/8))) 114 32=
 GprOriginMatch.insn (GprOrigin.packet_at s j n).
Proof.
 intros L N.
 assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (U:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 destruct (nth_error MatchHistory.rows n) as [r|] eqn:R;
   [|apply nth_error_None in R;rewrite MatchReplay.sized in R;lia].
 unfold SqNextUpdate.packet. rewrite (SqNextDispatch.located _ _ B U).
 change (StqWrite.cut (word (fst(s(S j))) (MatchPath.headbank (MatchPath.route n))) 114 32=GprOriginMatch.insn (GprOrigin.packet_at s j n)).
 rewrite <-(proj1 (MatchPath.lookup _ _ R)).
 pose proof (f_equal (fun x:Z*Z*Z=>fst(fst x)) (MatchPath.packet_at_write _ _ _ _ _ _ L R)) as W.
 unfold GprOrigin.packet_at,WbRobOrigin.choice.
 destruct (MatchMux.chosen (fst(s(S j))) (MatchPath.route n));exact W.
Qed.
Lemma reset_or_new init env s j n:DutTrace.legal init env s (S j) -> (n<128)%nat ->
 keep (fst(s j)) n=false -> NpcNextCapture.diag (fst(s(S j))) n=
 GprOriginMatch.insn (GprOrigin.replay s (S j) n).
Proof.
 intros L N.
 assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (U:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 pose proof (proj2 (proj2 (SqNextUpdate.on_trace _ _ _ _ _ _ L B U))) as W.
 unfold NpcNextCapture.diag,NpcNextCapture.physical,RobIndex.phy_idx.
 replace (256620 + 464 * Z.of_nat (n mod 8) + 29 * RobIndex.rank (n/8) - 14)
    with (SqNextEntries.start (n mod 8) (n/8)+5)
    by (change (256601 + 464 * Z.of_nat (n mod 8) + 29 * RobIndex.rank (n/8) + 5 =
      256620 + 464 * Z.of_nat (n mod 8) + 29 * RobIndex.rank (n/8) - 14);lia).
 rewrite W. unfold SqNextUpdate.next,keep,SqNextUpdate.running.
 rewrite (NpcNextLife.fire _ _ N).
 destruct j as [|j];[rewrite (GprOrigin.first _ _ _ (DutEdge.previous _ _ _ _ L));reflexivity|].
 cbn [GprOrigin.replay].
 destruct (flag _ PhysicalGuard.running);[|reflexivity].
 destruct (WbRobEdge.replaced _ _);[|discriminate].
 intros _. exact (allocated _ _ _ _ _ (DutEdge.previous _ _ _ _ L) N).
Qed.
Lemma reconstructed init env s j n:DutTrace.legal init env s (S j) -> (n<128)%nat ->
 NpcNextCapture.diag (fst(s(S j))) n=
 get_or (last s (S j) n) (GprOriginMatch.insn (GprOrigin.replay s (S j) n)).
Proof.
 induction j as [|j IH];intros L N;cbn [last];destruct (keep _ _) eqn:K;
 try exact (reset_or_new _ _ _ _ _ L N K).
 - unfold keep,SqNextUpdate.running in K.
   rewrite (GprOrigin.first _ _ _ (DutEdge.previous _ _ _ _ L)) in K. discriminate.
 - apply andb_true_iff in K as [Run Free]. apply negb_true_iff in Free.
   pose proof (DutEdge.previous _ _ _ _ L) as P.
   pose proof (PrfEdge.running _ _ _ _ L (NpcNextLife.live _ _ _ _ P Run)) as Time.
   destruct (NpcNextTable.lookup n N) as (r&R&Valid).
   rewrite (NpcNextCapture.clock _ _ _ _ Time Valid (NpcNextLife.preserved _ _ _ N R Free)).
   destruct Time as (d&a&H&U&_).
   rewrite (PipelineTrapDiagPorts.replay _ _ H U n r N R Valid),(IH P N).
   unfold SqNextUpdate.running in Run.
   change (GprOrigin.replay s (S(S j)) n) with
     (if flag (fst(s(S j))) PhysicalGuard.running then
      if WbRobEdge.replaced (fst(s(S j))) n then GprOrigin.packet_at s j n else GprOrigin.replay s (S j) n else 0).
   rewrite Run,Free. destruct (drive _ _);reflexivity.
Qed.
End PipelineTrapDiagHistory.
