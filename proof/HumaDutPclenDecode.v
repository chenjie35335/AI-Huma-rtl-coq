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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutPriority HumaDutEdge
 HumaDutCsrIrq HumaDutIrqPolicy HumaDutRedirect HumaDutNpcNextControl
 HumaDutSeqTotal HumaDutNpc HumaDutNpcNextOrigin HumaDutPclenHold HumaDutPclenNext HumaDutPclenFifoOrigin.
Import Bus.
From Huma Require Import HumaDutNpcNextProducer HumaDutPclenFifoNext.
From Huma Require Import HumaDutPclenShared HumaDutNpcNextFifo HumaDutMatchFront HumaDutMatchSource.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutLoadCore HumaDutLoadHistory
 HumaDutNpcNextChain HumaDutNpcNextImm HumaDutNpcNextField HumaDutNpcNextCond
 HumaDutNpcNextHistory HumaDutSeqCompare HumaDutSeqFetch HumaDutNoWrite
 HumaDutModeNextPolicy HumaDutModeNextFlush HumaDutEdgeRetire HumaDutChecker
 HumaDutFetchLine HumaDutRdStep HumaDutIrqExact HumaDutPclenSharedNext.
Module PclenDecode.
Import LoadHistory.
(* Reduce the sequential case to the committed opcode and funct3.  The
   second alternative keeps even a not-taken conditional branch whose
   ROB type was not one of the three normal control-flow types. *)
Definition untaken st x :=
  NpcNextField.br x = true /\
  NpcNextCond.condition (funct3 x) (SeqCompare.a st) (SeqCompare.b st) = false.
Definition sequential st x := NpcNextImm.enabled x = false \/ untaken st x.
Lemma ordinary st x : ~ NpcNextChain.control x -> sequential st x.
Proof.
  intro O. left. destruct (NpcNextImm.enabled x) eqn:E;[|reflexivity].
  contradiction (O (NpcNextImm.control _ E)).
Qed.
Lemma upper x : Z.shiftr (key x) 12 = funct3 x.
Proof.
  unfold key. rewrite Z.shiftr_lor,Z.shiftr_shiftl_l by lia.
  rewrite Z.sub_diag,Z.shiftl_0_r.
  assert (B:0<=opcode x<128) by exact (bitSlice_bounds 0 7 x).
  rewrite Z.shiftr_div_pow2,Z.div_small,Z.lor_0_r by lia. reflexivity.
Qed.
Lemma code x : NpcNextField.br x = true ->
  NpcNextHistory.code (key x) = funct3 x.
Proof.
  unfold NpcNextField.br. rewrite <- upper. generalize (key x). intros k B.
  repeat rewrite orb_true_iff in B.
  destruct B as [B|[B|[B|[B|[B|B]]]]];apply Z.eqb_eq in B;subst k;reflexivity.
Qed.
Lemma classify st x : (0x30200073 =? x) = false -> (0x10200073 =? x) = false ->
  (SeqTotal.redirect st x = false <-> sequential st x).
Proof.
  intros M S. unfold sequential,untaken. destruct (NpcNextField.br x) eqn:B.
  - rewrite (proj2 (proj2 (proj2 (NpcNextHistory.branch st x B)))),(code x B).
    unfold NpcNextImm.enabled. rewrite B. cbn [orb]. intuition discriminate.
  - unfold SeqTotal.redirect,NpcNextImm.enabled. rewrite M,S,B.
    unfold NpcNextField.br in B. repeat rewrite orb_false_iff in B.
    destruct B as (A&C&D&E&F&G). rewrite A,C,D,E,F,G.
    unfold NpcNextField.jalr,NpcNextField.jal.
    destruct (103 =? key x),(111 =? opcode x);cbn [orb];intuition discriminate.
Qed.
Lemma no_return d old i x :
  Frame.observed d old -> EdgeRetire.rob_valid old i = 1 ->
  ModeNextPolicy.decoded old i x -> word old 89879 = 0 ->
  (0x30200073 =? x) = false /\ (0x10200073 =? x) = false.
Proof.
  intros H V [M S] Z0.
  assert (N : ModeNextPolicy.role old i <> 14 /\ ModeNextPolicy.role old i <> 15).
  { unfold ModeNextPolicy.role. destruct (Nat.eqb i 0);[|split;discriminate].
    split;intro R.
    - pose proof (ModeNextFlush.flush d old H i V (or_introl R)) as P.
      unfold LoadLogic.flag in P. rewrite Z0 in P. discriminate.
    - pose proof (ModeNextFlush.flush d old H i V (or_intror R)) as P.
      unfold LoadLogic.flag in P. rewrite Z0 in P. discriminate. }
  split;apply Z.eqb_neq;intro Q.
  - exact (proj1 N (proj2 M (eq_sym Q))).
  - exact (proj2 N (proj2 S (eq_sym Q))).
Qed.
Theorem decoded seed env snapshots j :
  DutTrace.legal seed env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  IrqPolicy.arbitration old st -> ModeNextPolicy.route old st i ->
  (CsrIrq.taken old = false -> PhysicalChecker.matching old st i) ->
  CsrIrq.taken old = false -> CsrIrq.synchronous old = false -> word old 89879 = 0 ->
  (SeqTotal.taken old st i = false <-> sequential st (NoWrite.insn old i)).
Proof.
  intros L st old i E A R I T S Z0.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [u U].
  unfold ModeNextPolicy.route in R. rewrite T,S in R.
  destruct (no_return u old i _ U (proj2 (proj2 E)) R Z0) as [M N].
  assert (C:CsrIrq.arbitration old st) by
    exact (conj (proj2 (IrqExact.presence_iff _ _ _ _ i L E) (proj1 A)) (proj2 A)).
  pose proof (RdStep.accepted d st old H (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) C T S) as B.
  pose proof (I T (or_intror B)) as X.
  change (NoWrite.insn old i = FetchLine.instruction old i) in X.
  unfold SeqTotal.taken. rewrite <- X. exact (classify _ _ M N).
Qed.
End PclenDecode.
