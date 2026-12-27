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
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutGrant HumaDutSqNormal HumaDutSeqTotal HumaDutUpstream
  HumaDutChecker HumaDutPriority HumaDutLdStep HumaDutRobWrite HumaDutWalkTrace
  HumaDutFence HumaDutSafety.
From Huma Require Import HumaDutIrqFront HumaDutFetchValid HumaDutTransactions
  HumaDutWalkBank0 HumaDutWalkBank1 HumaDutWalkBank2 HumaDutReadTrace HumaDutTrapEffects.
From Huma Require Import HumaDutRdStep HumaDutUStep HumaDutPrfStep HumaDutMemStep.
From Huma Require Import HumaDutRetirement HumaDutModeStep HumaDutModePolicy HumaDutNoWrite HumaDutRedirectStep HumaDutDirectTrap HumaDutIrqPolicy.
From Huma Require Import HumaDutIrqSources HumaDutCauseStep HumaDutTvalStep HumaDutEpcStep HumaDutFtqPcRead.
From Huma Require Import HumaDutSeip HumaDutIrqMasks.
From Huma Require Import HumaDutStatusStep HumaDutIrqCoverage.
From Huma Require HumaDutGprData HumaDutGprCommit.
From Huma Require Import HumaDutNpcNextHistory HumaDutNpcNextPorts.
From Huma Require Import HumaDutCsrNormalAligned HumaDutCsrNormalBank
  HumaDutWalkNextMode HumaDutMemTimeline HumaDutModeNextPolicy HumaDutFenceNextFetch
  HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutRobDonePhysical HumaDutWalkNextBareTrace
  HumaDutWalkNextBare HumaDutWalkNextBareMissTrace.
From Huma Require Import HumaDutCsrNormalHistory HumaDutCsrNormalExecute HumaDutNpcNextReplay
 HumaDutTrapNextReplay HumaDutContNextSame HumaDutStateNextTable HumaDutStateNext.
From Huma Require Import HumaDutContNextGate HumaDutContNextHistory HumaDutRobDoneProgress.
From Huma Require Import HumaDutGprDispatch HumaDutStqFastOrigin HumaDutNpcNextOrigin
  HumaDutStateNextAge HumaDutWalkNextBareReply HumaDutTrapNextIrq
  HumaDutTrapNextAdmits HumaDutTrapNextVector.
From Huma Require Import HumaDutCsrNormalMisaLink HumaDutMatchDiagAll HumaDutMemReady HumaDutMemReadyFinal.
From Huma Require Import HumaDutCsrPathBank HumaDutCsrPathBundle HumaDutCsrPathPacket HumaDutCsrPathCommit HumaDutSharedIssue HumaDutNpcDeepJalRecNext HumaDutTrapNextEpc HumaDutWalkNextBareFtq
 HumaDutRobDoneRetention HumaDutWbRobEdge.
From Huma Require Import HumaDutPtwNextRecords HumaDutWalkNextIqOrigin
 HumaDutMatchRobPath HumaDutMatchSource HumaDutStateNextTimeline.
From Huma Require Import HumaDutPtwNextDReady HumaDutPtwNextDCached HumaDutPtwNextDrecords HumaDutPtwNextLineRecords HumaDutPtwNextRefRecords HumaDutPtwNextIwalk HumaDutPtwNextLookupRecords HumaDutPtwNextItlb HumaDutPtwNextRetire HumaDutWalkNextIqRoute HumaDutGprPacket.
From Huma Require Import HumaDutEnvironment HumaDutExistence HumaDutContAdjacent HumaDutContLast.
From Huma Require Import HumaDutFrontIq HumaDutFrontWalk HumaDutCsrPathGpr.
From Huma Require Import HumaDutStatusRoute.
From Huma Require Import HumaDutCommitNoFlush HumaDutSqNextGeneration.
Module Refinement.
Definition cause old n :=
  (n=40%nat \/ n=45%nat) /\ CsrIrq.taken old = true /\ IrqSources.domain old = true.
Lemma cause_dec old n : {cause old n} + {~cause old n}.
Proof.
  unfold cause. destruct (CsrIrq.taken old),(IrqSources.domain old);
    try (right;intros [_ [T D]];discriminate).
  destruct (Nat.eq_dec n 40),(Nat.eq_dec n 45);intuition.
Qed.
Definition tval old n :=
  (n=41%nat \/ n=48%nat) /\ CsrIrq.taken old = true.
Lemma tval_dec old n : {tval old n} + {~tval old n}.
Proof.
  unfold tval. destruct (CsrIrq.taken old);[|right;intros [_ T];discriminate].
  destruct (Nat.eq_dec n 41),(Nat.eq_dec n 48);intuition.
Qed.
Definition epc old n :=
  CsrIrq.taken old = true /\
  ((n=39%nat /\ EpcStep.covered old true) \/ (n=47%nat /\ EpcStep.covered old false)).
Lemma epc_dec old n : {epc old n} + {~epc old n}.
Proof.
  unfold epc,EpcStep.covered,EpcStep.even.
  destruct (CsrIrq.taken old);[|right;intros [T _];discriminate].
  destruct (Nat.eq_dec n 39),(Nat.eq_dec n 47),
    (Z.eq_dec (FtqPcRead.pc old mod 2) 0),(flag old 57020);intuition congruence.
Qed.
Import Transactions.
Definition masks pins old n :=
  CsrIrq.taken old = true /\ (n=38%nat \/ (n=37%nat /\ Seip.stable pins old)).
Lemma masks_dec pins old n : {masks pins old n} + {~masks pins old n}.
Proof.
  unfold masks,Seip.stable.
  destruct (CsrIrq.taken old);[|right;intros [T _];discriminate].
  destruct (Nat.eq_dec n 38),(Nat.eq_dec n 37),(flag pins 6),
    (Bool.bool_dec (flag pins 5) (Z.testbit (word old 235487) 9));intuition congruence.
Qed.
Definition bank (env:nat->State) snapshots k old st i :=
  let pins:=env k in
  IrqPolicy.arbitration old st /\ ModeNextPolicy.route old st i /\
  (possible st i -> CsrExact.compatible st) /\
  (drives_csr old st i = true -> CsrWrite.hold old) /\
  forall j f, j <> 27%nat -> ~cause old j -> ~tval old j -> ~epc old j -> ~masks pins old j ->
    ~(j=33%nat /\ CsrIrq.taken old=true) -> registered j = Some f -> spec f <> pre f ->
    StatusRoute.requirement env snapshots k old st i j f.
Definition translation (env:nat->State) (snapshots:nat->IFF) j i :=
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  WalkMode.records old st i \/ PtwRecords.contract snapshots j i \/
  (PtwRetire.contract env snapshots j \/ PtwItlb.contract env snapshots j \/ PtwLookupRecords.contract env snapshots j \/ PtwIwalk.contract env snapshots j \/ PtwRefRecords.contract env snapshots j \/ PtwLineRecords.contract env snapshots j \/ PtwDrecords.contract env snapshots j \/ (FrontWalk.contract env snapshots j \/ PtwDReady.contract env snapshots j)) \/
  ((pick old 1 WalkBare.satp =? 1) = false /\ ((FrontIq.history env snapshots j \/ WalkIqRoute.history env snapshots j) \/ (WalkOrigin.aligned old i /\ WalkReply.packet snapshots j i) \/
     (WalkFtq.guards old i /\ WalkIqOrigin.origin env snapshots j))).
Lemma translation_records start env snapshots j :
 DutTrace.legal start env snapshots (S j) ->
 let old:=fst (snapshots j) in let st:=fst (snapshots (S j)) in
 let i:=Slots.slot (env (S j)) in
 Priority.event (env j) (env (S j)) old i ->
 translation env snapshots j i -> WalkMode.records old st i.
Proof.
 intros L old st i E Walk.
    destruct Walk as [R0'|[Ptw|[[Direct|[Cached|[Query|[Walked|[RefWalk|[Lines|[DataPath|[FetchChain|Dcache]]]]]]]]|[Bare [[Fifo|Iq]|[[Line History]|[G H]]]]]]].
    - exact R0'.
    - exact (PtwRecords.records _ _ _ _ L Ptw).
    - exact (PtwRetire.records _ _ _ _ L Direct).
    - exact (PtwItlb.records _ _ _ _ L Cached).
    - exact (PtwLookupRecords.records _ _ _ _ L E Query).
    - exact (PtwIwalk.records _ _ _ _ L E Walked).
    - exact (PtwRefRecords.records _ _ _ _ L E RefWalk).
    - exact (PtwLineRecords.records _ _ _ _ L E Lines).
    - exact (PtwDrecords.records _ _ _ _ L E DataPath).
    - exact (FrontWalk.records _ _ _ _ L E FetchChain).
    - exact (PtwDReady.records _ _ _ _ L E Dcache).
    - exact (WalkIqRoute.records _ _ _ _ L E Bare (FrontIq.replay _ _ _ _ (DutEdge.previous _ _ _ _ L) Fifo)).
    - exact (WalkIqRoute.records _ _ _ _ L E Bare Iq).
    - exact (WalkReply.records _ _ _ _ L Bare Line History).
    - exact (WalkIqOrigin.records _ _ _ _ L E G Bare H).
Qed.
Definition contract (env:nat->State) snapshots j i :=
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  (CsrIrq.taken old = false ->
     MatchRobPath.agreement env snapshots j i /\
     translation env snapshots j i /\ FenceFetch.alignment old st i) /\
  bank env snapshots j old st i /\ NpcDeepJalRecNext.paths env snapshots j old st i /\
  (PrfStep.contract snapshots j i \/ HumaDutGprCommit.GprCommit.contract snapshots j i \/
   GprDispatch.contract snapshots j i \/ GprPacket.contract env snapshots j i \/ CsrPathGpr.contract env snapshots j i) /\
  (LdEnable.trap old = false ->
    (word old 89879 = 0 -> SqNextGeneration.protected snapshots j i) ->
    StqFastOrigin.contract env snapshots j i).
Definition detailed env snapshots k :=
  forall j, S j = k ->
    let old := fst (snapshots j) in let i := Slots.slot (env k) in
    Priority.event (env j) (env k) old i -> contract env snapshots j i.
Definition compatible (env : nat -> State) (snapshots : nat -> IFF) k :=
  DutTrace.signal (env k) reset_n_id 1 1 ->
  TrapAgreement.mismatch (fst (snapshots k)) = false.
Lemma reduce start env snapshots k :
  DutTrace.legal start env snapshots k -> detailed env snapshots k ->
  (forall j, S j = k -> compatible env snapshots j) -> Retirement.aligned env snapshots k.
Proof.
  intros L A M j U old i E. subst k.
  destruct (A j eq_refl E) as [F [(C0 & Route & X & Y & D) [N0 [W B]]]].
  assert (Instruction : CsrIrq.taken old = false ->
      PhysicalChecker.matching old (fst (snapshots (S j))) i).
  { intro T. exact (proj2 (MatchRobPath.reduction _ _ _ _ L E) (proj1 (F T))). }
  pose proof (proj2 (ModeNextPolicy.exact _ _ _ _ L E C0
    (M j eq_refl (proj1 (proj2 E))) Instruction) Route) as R0.
  change (IrqPolicy.route old (fst (snapshots (S j))) i) in R0.
  assert (Mem0 : LdEnable.trap old = false -> MemStep.contract snapshots j i).
  { intro T. exact (StqFastOrigin.reduce _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E (B T (CommitNoFlush.protected _ _ _ _ _ L E))). }
  destruct (IrqPolicy.reduce _ _ _ _ i L E C0 R0
    (SharedIssue.reduce _ _ _ _ L E C0 Route Instruction Mem0 (NpcDeepJalRecNext.reduce _ _ _ _ L E N0))) as [C [R N]].
  assert (Mem : LdEnable.trap old = false ->
      LdStep.normal old (fst (snapshots (S j))) i /\ SqNormal.contract snapshots j i).
  { intro T. exact (proj1 (MemStep.equivalent _ _ _ _ L
      (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) C Instruction T)
      (Mem0 T)). }
  assert (WB : Upstream.writeback snapshots j i).
  { destruct W as [W|W].
    2: { right. apply (proj1 (HumaDutGprCommit.GprCommit.equivalent _ _ _ _ L
            (proj2 (EdgeRetire.active_iff _ _ _ _ L) E))).
         destruct W as [W|[W|[W|W]]];[exact W| | |].
         - exact (GprDispatch.reduce _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L)) E W).
         - exact (GprPacket.reduce _ _ _ _ L E Instruction W).
         - exact (GprPacket.reduce _ _ _ _ L E Instruction (CsrPathGpr.reduce _ _ _ _ L E C Instruction W)). }
    left.
    apply (proj1 (PrfStep.equivalent _ _ _ _ i L)) in W.
    apply (proj1 (UStep.equivalent _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)
      C Instruction)) in W.
    exact (NoWrite.reduce _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)
      Instruction (RdStep.reduce _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)
        C Instruction W)). }
  pose proof (RedirectStep.refine _ _ _ _ i L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)
    C R (M j eq_refl (proj1 (proj2 E))) (DirectTrap.reduce _ _ _ _ i L N)) as PC.
  assert (Front : CsrIrq.taken old = false ->
      PhysicalChecker.matching old (fst (snapshots (S j))) i /\
      Retirement.translation old (fst (snapshots (S j))) i /\
      FenceTrace.contract (fst (snapshots (S j))) i).
  { intro T. destruct (F T) as [Match [Walk Order]].
    refine (conj (Instruction T) (conj (WalkMode.refine _ _ _ _ L E C T _) (FenceFetch.contract _ _ _ _ L E Order))).
    exact (translation_records _ _ _ _ L E Walk). }
  refine (conj Front (conj (conj C (conj X (conj Y _))) (conj PC (conj WB Mem)))).
  intros n f Reg V. destruct (Nat.eq_dec n 27) as [->|Q].
  2: { assert (S0 : (n=33%nat /\ CsrIrq.taken old=true) \/ ~(n=33%nat /\ CsrIrq.taken old=true)).
       { destruct (Nat.eq_dec n 33),(CsrIrq.taken old);intuition congruence. }
       destruct S0 as [[-> T]|Z4].
       { unfold IrqPolicy.route in R0. fold old in R0. rewrite T in R0.
         change (Some bank33 = Some f) in Reg. inversion Reg;subst f.
         exact (StatusStep.transition33 _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) T R0). }
       destruct (masks_dec (env j) old n) as [[T J]|Z3].
       { destruct (IrqMasks.transitions _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) T) as [P38 P37].
         destruct J as [->|[-> W0]].
         - change (Some bank38 = Some f) in Reg. inversion Reg;subst f. exact P38.
         - change (Some bank37 = Some f) in Reg. inversion Reg;subst f. exact (P37 W0). }
       destruct (epc_dec old n) as [[T J]|Z2].
       { unfold IrqPolicy.route in R0. fold old in R0. rewrite T in R0.
         destruct (EpcStep.transitions _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) T R0) as [P39 P47].
         destruct J as [[-> W0]|[-> W0]].
         - change (Some bank39 = Some f) in Reg. inversion Reg;subst f. exact (P39 W0).
         - change (Some bank47 = Some f) in Reg. inversion Reg;subst f. exact (P47 W0). }
       destruct (tval_dec old n) as [[J T]|Z1].
       { unfold IrqPolicy.route in R0. fold old in R0. rewrite T in R0.
         destruct (TvalStep.transitions _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) T R0) as [P41 P48].
         destruct J as [->| ->].
         - change (Some bank41 = Some f) in Reg. inversion Reg;subst f. exact P41.
         - change (Some bank48 = Some f) in Reg. inversion Reg;subst f. exact P48. }
       destruct (cause_dec old n) as [[J [T G]]|Z0].
       2: { pose proof (StatusRoute.reduce _ _ _ _ L E C Instruction n f
              (D _ _ Q Z0 Z1 Z2 Z3 Z4 Reg V)) as W0. unfold CsrPathBank.previous in W0.
            destruct (Nat.eq_dec n 37) as [->|Other].
            { destruct W0 as [Align Soft].
              exact (CsrNormalMisaLink.reduce _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)
                C Instruction 37 f Reg (proj2 (CsrPathPacket.bank _ _ _ _ L E C Instruction f Align) Soft)). }
            destruct (BankPins.lookup n) as [c|] eqn:BP.
            { intro Tr. exact (CsrNormalMisaLink.bank_reduce _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) C Instruction n c BP (W0 Tr)). }
            exact (CsrNormalMisaLink.reduce _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)
              C Instruction n f Reg W0). }
       destruct (CauseStep.transitions _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) T G) as [P40 P45].
       destruct J as [->| ->].
       - change (Some bank40 = Some f) in Reg. inversion Reg;subst f. exact P40.
       - change (Some bank45 = Some f) in Reg. inversion Reg;subst f. exact P45. }
  change (Some bank27 = Some f) in Reg. inversion Reg;subst f.
  exact (ModeStep.transition27 _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)
    C (M j eq_refl (proj1 (proj2 E))) (ModePolicy.reduce _ _ _ _ i L R)).
Qed.
Definition interrupt (env:nat->State) (snapshots:nat->IFF) j :=
  let old := fst (snapshots j) in let m := TrapNextIrq.replay snapshots j in
  CsrIrq.taken old = true /\
  (TrapNextAdmits.discipline snapshots j \/ TrapNextAdmits.routes old (fst m) (snd m)) /\
  (TrapNextAdmits.distinct (fst m) \/ TrapNextAdmits.no_tie old) /\
  TrapNextVector.configured snapshots j /\ TrapNextEpc.aligned (fst (snapshots (S j))) /\ Seip.stable (env j) old.
Definition aligned env snapshots k :=
  forall j, S j = k ->
    let old := fst (snapshots j) in let i := Slots.slot (env k) in
    Priority.event (env j) (env k) old i ->
    RobProgress.transition old (fst (snapshots k)) i ->
    (forall n, (n<=i)%nat -> let r := RobPhysical.index old n in
      WbRobEdge.replaced old r = false /\
      (CsrIrq.taken old = false -> WbRobEdge.ready old r /\ WbRobEdge.ready (fst (snapshots k)) r)) ->
    IrqCoverage.sufficient (env j) old \/ interrupt env snapshots j \/ contract env snapshots j i.
Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots k -> aligned env snapshots k ->
  (forall j, S j = k -> compatible env snapshots j) ->
  PhysicalChecker.checked (fst (snapshots k)).
Proof.
  intros L A M. destruct k as [|j].
  - apply (Retirement.on_trace _ _ _ _ L). intros n E;discriminate E.
  - destruct (Frame.at_edge _ _ _ _ L) as [d H].
    destruct (ReadTrace.active_dec _ _ H) as [B|N];[|exact (PhysicalGuard.disabled _ _ _ _ L N)].
    pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) B) as Event.
    destruct (A j eq_refl Event (proj1 (RobProgress.event _ _ _ _ _ L Event)) (RobRetention.event _ _ _ _ _ L Event)) as [I|[(T & D & N & V & P & S0)|C]].
    + exact (IrqCoverage.all_ports _ _ _ _ L I).
    + exact (proj2 (TrapNextEpc.all_ports_iff _ _ _ _ L B T D N V) (conj P S0)).
    + apply (Retirement.on_trace _ _ _ _ L). refine (reduce _ _ _ _ L _ M).
      intros n E. injection E as ->. intros. exact C.
Qed.
(* The previous-cycle agreement needed by privilege sampling is exactly
   diagnostic 113, which belongs to the same trace. *)
Definition residual (env:nat->State) (snapshots:nat->IFF) j :=
  let st := fst (snapshots j) in
  (MatchSource.diagnostics env snapshots j /\
   (forall i, (i<8)%nat -> MemReadyFinal.slot snapshots j i)) /\
  ContLast.link env snapshots j /\
  (forall i, (i<7)%nat -> ContAdjacent.path env snapshots j i) /\
  (DutTrace.signal (env j) reset_n_id 1 1 -> forall t, S (S (S t)) = j ->
    DutTrace.signal (env (S (S t))) reset_n_id 1 1 -> DutTrace.signal (env (S t)) reset_n_id 1 1 ->
    flag (fst (snapshots (S t))) 89879 = false -> ~StateNextAge.collision env snapshots (S t)) /\
  (DutTrace.signal (env j) reset_n_id 1 1 -> TrapNextReplay.failure snapshots j = false).
Lemma diagnostics start env snapshots j :
  DutTrace.legal start env snapshots j ->
  (Safety.diagnostics (fst (snapshots j)) <-> residual env snapshots j).
Proof.
  intro L. split.
  - intro D.
    assert (Source:MatchSource.diagnostics env snapshots j).
    { apply (proj1 (MatchSource.reduce_diagnostics _ _ _ _ L)).
      intros n N. exact (D n ltac:(unfold Safety.pending;lia)). }
    split.
    { split.
      - exact Source.
      - apply (proj1 (MemReadyFinal.on_trace _ _ _ _ L)).
        intros u U. exact (D (115+2*u)%nat ltac:(unfold Safety.pending;right;right;exists u;auto)). }
    split.
    { exact (proj1 (ContLast.equivalent _ _ _ _ L Source) (D 71%nat ltac:(unfold Safety.pending;lia))). }
    split.
    + intros i I. apply (proj1 (ContAdjacent.equivalent _ _ _ _ i L I Source)).
      exact (proj1 (ContSame.on_trace _ _ _ _ i L I) (D (73+i)%nat ltac:(unfold Safety.pending;lia))).
    + split.
      * exact (proj1 (StateNextAge.on_trace _ _ _ _ L) (D 112%nat ltac:(unfold Safety.pending;lia))).
      * exact (proj1 (TrapNextReplay.diagnostic _ _ _ _ L) (D 113%nat ltac:(unfold Safety.pending;lia))).
  - intros [[R M] [H [T [G F]]]] n N.
    destruct (Nat.eq_dec n 71) as [->|C];[exact (proj2 (ContLast.equivalent _ _ _ _ L R) H)|].
    destruct (Nat.eq_dec n 113) as [->|A];[exact (proj2 (TrapNextReplay.diagnostic _ _ _ _ L) F)|].
    destruct (Nat.eq_dec n 112) as [->|B];[exact (proj2 (StateNextAge.on_trace _ _ _ _ L) G)|].
    destruct (lt_dec n 73);[unfold Safety.pending in N;destruct N as [N|[N|[u N]]];lia|].
    destruct (lt_dec n 80).
    2: { destruct (lt_dec n 112).
         - exact (proj2 (MatchSource.reduce_diagnostics _ _ _ _ L) R n ltac:(lia)).
         - destruct N as [N|[N|[u [U ->]]]];try lia.
           exact (proj2 (MemReadyFinal.on_trace _ _ _ _ L) M u U). }
    replace n with (73+(n-73))%nat by lia.
    exact (proj2 (ContSame.on_trace _ _ _ _ (n-73)%nat L ltac:(lia))
      (proj2 (ContAdjacent.equivalent _ _ _ _ (n-73)%nat L ltac:(lia) R) (T (n-73)%nat ltac:(lia)))).
Qed.
Definition prepared env snapshots k :=
  (forall j, S j = k -> MatchSource.diagnostics env snapshots j) -> aligned env snapshots k.
Theorem prefix start env snapshots k :
  DutTrace.legal start env snapshots k ->
  (forall j, (j<=k)%nat -> prepared env snapshots j) ->
  ((forall j, (j<=k)%nat -> DutTrace.safe (fst (snapshots j))) <->
   (forall j, (j<=k)%nat -> residual env snapshots j)).
Proof.
  intros L Q.
  assert (P : forall j, (j<=k)%nat -> DutTrace.legal start env snapshots j).
  { destruct L as (m & ins & outs & rows & M & I & O & R & A & B & T).
    intros j N. exists m,ins,outs,rows. refine (conj M (conj I (conj O (conj R (conj A (conj B _)))))).
    intros n W. apply T;lia. }
  split.
  - intros U j J. pose proof (proj2 (proj1 (Safety.split_ports _ _ _ _ (P j J)) (U j J))) as D.
    exact (proj1 (diagnostics _ _ _ _ (P j J)) D).
  - intros U j J. apply (proj2 (Safety.split_ports _ _ _ _ (P j J))). split.
    + apply (on_trace _ _ _ _ (P j J) (Q j J (fun n N => proj1 (proj1 (U n ltac:(lia)))))). intros n N.
      assert (K : (n<=k)%nat) by lia.
      refine (proj1 (TrapAgreement.on_trace _ _ _ _ (P n K)) _).
      exact (proj2 (TrapNextReplay.diagnostic _ _ _ _ (P n K)) (proj2 (proj2 (proj2 (proj2 (U n K)))))).
    + exact (proj2 (diagnostics _ _ _ _ (P j J)) (U j J)).
Qed.
(* The same execution works for every admissible prefix of the input.
   Preparedness is a separate proof obligation, never a condition on
   existence or uniqueness of this execution. *)
Theorem execution start env : exists snapshots, forall k,
 (DutEnvironment.admissible start env k <-> DutTrace.legal start env snapshots k) /\
 (forall other, DutTrace.legal start env other k ->
   forall j, (j<=k)%nat -> other j=snapshots j) /\
 (DutEnvironment.admissible start env k ->
  (forall j, (j<=k)%nat -> prepared env snapshots j) ->
  ((forall j, (j<=k)%nat -> DutTrace.safe (fst (snapshots j))) <->
   (forall j, (j<=k)%nat -> residual env snapshots j))).
Proof.
 destruct (DutExistence.legal_iff start env) as [snapshots H].
 exists snapshots. intro k. destruct (H k) as [E U].
 split; [exact E|]. split; [exact U|]. intro A.
 exact (prefix _ _ _ _ (proj1 E A)).
Qed.
End Refinement.
