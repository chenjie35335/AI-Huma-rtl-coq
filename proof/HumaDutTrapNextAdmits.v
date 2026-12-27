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
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut.
Import ModeDut.
From Huma Require Import HumaDutModeTrace.
From Huma Require Import HumaDutStatusBits HumaDutStatusData HumaDutStatusGate.
From Huma Require Import HumaDutArbMerge HumaDutWbBase.
From Huma Require Import HumaDutTrapNext HumaDutCsrNormalInject.
From Huma Require Import HumaCsrChecker HumaDutIrqEnabled.
From Huma Require Import HumaDutTrapNextWrite.
From Huma Require Import HumaDutIrqPack HumaDutIrqDeleg HumaDutIrqCapture HumaDutIrqCandidates.
From Huma Require Import HumaDutTrapNextReplay.
From Huma Require Import HumaDutTrapNextIrq HumaDutIrqSources HumaDutIrqWinner HumaDutIrqExact
 HumaDutIrqAllow HumaDutPriority HumaDutIrqVector HumaDutModeRef HumaDutIrqCoverage
 HumaDutEpcStep HumaDutSeip HumaDutVector HumaDutChecker HumaDutReadTrace.
Module TrapNextAdmits.
Import TrapNextIrq.
Local Open Scope Z_scope.
Definition supervisor i := i=1 \/ i=5 \/ i=9.
Definition covered q deleg :=
  forall i, supervisor i -> Z.testbit q i = true -> Z.testbit deleg i = true.
Definition allowed st :=
  (mw st = true -> covered (payload st) (mid st)) /\
  (dw st = true -> covered (mie st) (payload st)).
Lemma masked i : supervisor i -> Z.testbit 0x222 i = true /\
  Z.testbit 0xaaa i = true /\ Z.testbit (inv32 0xaaa) i = false.
Proof. intros [->|[->| ->]];repeat split;reflexivity. Qed.
Lemma keep q deleg x : covered q deleg ->
  covered (put q (mask false deleg) x) deleg.
Proof.
  intros C i I. destruct (masked i I) as [A _]. assert (N:i<32) by (unfold supervisor in I;lia).
  unfold TrapNextIrq.put,HumaCsrChecker.band,TrapNextIrq.mask. rewrite Z.lor_spec,!Z.land_spec,!Z.mod_pow2_bits_low, Z.land_spec,A by lia.
  rewrite orb_true_iff, !andb_true_iff. specialize (C i I). tauto.
Qed.
Lemma write q deleg x : covered x deleg ->
  covered (put q (mask true deleg) x) deleg.
Proof.
  intros C i I. destruct (masked i I) as [_ [A B]]. assert (N:i<32) by (unfold supervisor in I;lia).
  unfold TrapNextIrq.put,HumaCsrChecker.band,TrapNextIrq.mask. rewrite Z.lor_spec,!Z.land_spec,!Z.mod_pow2_bits_low,A,B by lia.
  rewrite andb_false_r,orb_false_l,andb_true_r. exact (C i I).
Qed.
Lemma disjoint st a b : a<>b -> CsrReadonly.write st a = true -> CsrReadonly.write st b = false.
Proof.
  unfold CsrReadonly.write. rewrite andb_true_iff,andb_false_iff,Z.eqb_eq,Z.eqb_neq.
  intros N [_ T]. right;congruence.
Qed.
Lemma next st : allowed st -> covered (mie st) (mid st) ->
  covered (enables st (mie st) (mid st)) (delegates st (mid st)).
Proof.
  intros [M D] Q. unfold enables,delegates.
  destruct (dw st) eqn:F.
  - unfold mw,sw. rewrite (disjoint st 0x303 0x304 ltac:(lia) F),(disjoint st 0x303 0x104 ltac:(lia) F).
    intros i I A. rewrite Z.land_spec,(proj1 (masked i I)),andb_true_r. exact (D eq_refl i I A).
  - destruct (mw st);[exact (write _ _ _ (M eq_refl))|].
    destruct (sw st);[apply keep;exact Q|exact Q].
Qed.
Definition discipline (s:nat -> IFF) j :=
  forall k, (k<j)%nat -> flag (fst (s k)) 2 = true -> allowed (fst (s k)).
Theorem reachable start env snapshots j :
  DutTrace.legal start env snapshots (S j) -> discipline snapshots (S j) ->
  let st := fst (snapshots (S j)) in covered (mie st) (mid st).
Proof.
  induction j as [|j IH];intros L D st;
    pose proof (DutEdge.previous _ _ _ _ L) as Q;
    change (covered (fst (state st)) (snd (state st)));
    unfold st;rewrite (step _ _ _ _ L);unfold advance.
  - rewrite (TrapNextReplay.first_reset _ _ _ Q). intros i I. cbn [fst snd]. rewrite Z.bits_0;discriminate.
  - destruct (flag (fst (snapshots (S j))) 2) eqn:E.
    + apply next;[exact (D (S j) ltac:(lia) E)|]. apply (IH Q). intros k K. apply D;lia.
    + intros i I. cbn [fst snd]. rewrite Z.bits_0;discriminate.
Qed.
Definition request st q deleg i :=
  Z.testbit (word st 235487) i && Z.testbit q i && negb (Z.testbit deleg i).
Definition stray st q deleg :=
  request st q deleg 1 || request st q deleg 5 || request st q deleg 9.
Definition routes st q deleg :=
  IrqAllow.gm st = false \/ any (IrqSources.mg st) = true \/ stray st q deleg = false.
Definition no_tie st :=
  let m := IrqSources.mg st in let s := IrqSources.sg st in
  if any m then ex m && (HumaCsr.sw m || ti m) = false
  else ex s || negb (HumaCsr.sw s && ti s) = true.
Lemma no_stray st q deleg : covered q deleg -> stray st q deleg = false.
Proof.
  intro C. assert (P:forall i, supervisor i -> request st q deleg i = false).
  { intros i I. unfold request. destruct (Z.testbit q i) eqn:F.
    - rewrite (C i I F). apply andb_false_r.
    - now rewrite andb_false_r. }
  unfold stray. rewrite !P by (unfold supervisor;auto). reflexivity.
Qed.
Lemma bad st : any (IrqSources.u st) =
  (IrqAllow.gm st && stray st (mie st) (mid st)).
Proof.
  unfold IrqSources.u,gate,HumaCsr.split,source_s,any,stray,request,mie,mid,IrqCandidates.deleg.
  cbn [HumaCsr.sw ti ex]. rewrite !IrqSources.field by (first [lia|reflexivity]).
  unfold IrqSources.eligible,candidate_bit.
  rewrite !Z.mod_pow2_bits_low by lia.
  destruct (IrqAllow.gm st);cbn [andb orb];[|reflexivity].
  destruct (Z.testbit (word st 235491) 1),(Z.testbit (word st 235491) 5),
    (Z.testbit (word st 235491) 9);reflexivity.
Qed.
Lemma direction st :
  IrqExact.aligned st <-> routes st (mie st) (mid st).
Proof.
  unfold IrqExact.aligned,routes. rewrite bad,andb_false_iff. tauto.
Qed.
Lemma supervisor_seen st : IrqAllow.gs st = true ->
  any (IrqSources.u st) = true -> any (IrqSources.sg st) = true.
Proof.
  intro G. unfold IrqSources.sg,IrqSources.u. rewrite G.
  destruct (IrqAllow.gm st);[|discriminate].
  destruct (source_s (IrqEnabled.enabled st)) as [[] [] []];try reflexivity;discriminate.
Qed.
Lemma presence st :
  IrqWinner.admits st <-> IrqAllow.gs st = true \/ routes st (mie st) (mid st).
Proof.
  rewrite <- direction. unfold IrqWinner.admits,IrqWinner.incoming,IrqExact.aligned.
  split.
  - intro A. destruct (IrqAllow.gs st) eqn:G;[now left|right].
    destruct (any (IrqSources.u st));[|now right].
    left. specialize (A eq_refl). unfold IrqSources.sg in A. rewrite G in A.
    change (any (IrqSources.mg st) || false = true) in A. now rewrite orb_false_r in A.
  - intros [G|[M|N]] U.
    + rewrite (supervisor_seen st G U). apply orb_true_r.
    + now rewrite M.
    + congruence.
Qed.
Lemma domain st :
  IrqSources.domain st = true <-> IrqExact.aligned st /\ no_tie st.
Proof.
  unfold IrqSources.domain,irq_domain,IrqExact.aligned,no_tie.
  destruct (any (IrqSources.mg st)).
  - rewrite negb_true_iff;tauto.
  - rewrite andb_true_iff,negb_true_iff. intuition discriminate.
Qed.
Section Trace.
Variables (start:State) (env:nat->State) (snapshots:nat->IFF) (j i:nat).
Hypothesis L : DutTrace.legal start env snapshots (S j).
Let old := fst (snapshots j).
Let st := fst (snapshots (S j)).
Hypothesis E : Priority.event (env j) (env (S j)) old i.
Lemma past : j <> O.
Proof.
  intro J. destruct E as [_ [R _]].
  pose proof (DutEdge.previous _ _ _ _ L) as Q. subst j.
  destruct Q as (m & ins & outs & rows & _ & _ & _ & _ & _ & X & _).
  discriminate (Retire.unique _ _ _ _ _ R X).
Qed.
Lemma replayed : state old = replay snapshots j.
Proof.
  pose proof past as N. unfold old.
  pose proof (DutEdge.previous _ _ _ _ L) as Q.
  destruct j;[contradiction|exact (reconstruction _ _ _ _ Q)].
Qed.
Definition routing := routes old (fst (replay snapshots j)) (snd (replay snapshots j)).
Theorem presence_iff :
  CsrIrq.taken old = PhysicalEvent.raised (CsrIrq.cause st) <->
  IrqAllow.gs old = true \/ routing.
Proof.
  unfold routing. rewrite <- replayed.
  exact (iff_trans (IrqExact.presence_iff _ _ _ _ i L E) (presence old)).
Qed.
Theorem route_iff : CsrIrq.taken old = true ->
  (flag old 56995 = negb (ModeRef.delegate st) <-> routing).
Proof.
  intro T. unfold routing. rewrite <- replayed.
  exact (iff_trans (IrqExact.route _ _ _ _ i L E T) (direction old)).
Qed.
Theorem code_iff : CsrIrq.taken old = true ->
  ((flag old 56995 = negb (ModeRef.delegate st) /\ IrqVector.code old = CsrIrq.cause st) <->
    routing /\ no_tie old).
Proof.
  intro T. unfold routing. rewrite <- replayed.
  refine (iff_trans (IrqExact.exact_domain _ _ _ _ i L E T) _). rewrite domain,direction. reflexivity.
Qed.
Lemma stable : discipline snapshots j -> routing.
Proof.
  intro D. unfold routing. rewrite <- replayed. right;right. apply no_stray.
  pose proof past as N. unfold old. pose proof (DutEdge.previous _ _ _ _ L) as Q.
  destruct j;[contradiction|exact (reachable _ _ _ _ Q D)].
Qed.
Theorem agreement : discipline snapshots j ->
  CsrIrq.taken old = PhysicalEvent.raised (CsrIrq.cause st) /\
  (CsrIrq.taken old = true ->
   flag old 56995 = negb (ModeRef.delegate st) /\
   (IrqVector.code old = CsrIrq.cause st <-> no_tie old)).
Proof.
  intro D. pose proof (stable D) as R.
  split;[apply presence_iff;auto|]. intro T.
  pose proof (proj2 (route_iff T) R). pose proof (code_iff T). tauto.
Qed.
End Trace.
(* A static sufficient configuration. Dynamic no_tie also permits
   competing enables whose requests are not pending at this edge. *)
Definition distinct q :=
  (Z.testbit q 11 = true -> Z.testbit q 3 = false /\ Z.testbit q 7 = false) /\
  (Z.testbit q 1 = false \/ Z.testbit q 5 = false).
Lemma untied st : distinct (mie st) -> no_tie st.
Proof.
  intros [M S]. unfold no_tie.
  destruct (any (IrqSources.mg st)); unfold IrqSources.mg,IrqSources.sg,gate,source_m,source_s;
    cbn [HumaCsr.sw ti ex];rewrite !IrqSources.field by (first [lia|reflexivity]);
    unfold IrqSources.eligible,candidate_bit; rewrite !Z.mod_pow2_bits_low by lia.
  - unfold mie in M. destruct (Z.testbit (word st 235486) 11).
    + destruct (M eq_refl) as [A B]. rewrite A,B. repeat rewrite andb_false_r. reflexivity.
    + repeat rewrite andb_false_r. reflexivity.
  - unfold mie in S. destruct S as [A|A];rewrite A;repeat rewrite andb_false_r;
      rewrite ?andb_false_r,?andb_false_l;apply orb_true_r.
Qed.
Theorem all_ports start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in
  CsrIrq.taken old = true ->
  (discipline snapshots j \/ routes old (fst (replay snapshots j)) (snd (replay snapshots j))) ->
  (distinct (fst (replay snapshots j)) \/ no_tie old) ->
  (Vector.direct old \/ Vector.tv old mod 4 = 1) ->
  EpcStep.even old -> Seip.stable (env j) old ->
  PhysicalChecker.checked (fst (snapshots (S j))).
Proof.
  intros L old T A B V PC P.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (ReadTrace.active_dec _ _ H) as [G|G];[|exact (PhysicalGuard.disabled _ _ _ _ L G)].
  pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) G) as E.
  pose proof (replayed _ _ _ _ _ L E) as X. fold old in X.
  assert (Y:routes old (fst (replay snapshots j)) (snd (replay snapshots j))).
  { destruct A as [A|A];[exact (stable _ _ _ _ _ L E A)|exact A]. }
  rewrite <- X in Y,B.
  assert (F:IrqSources.domain old=true).
  { apply domain. split;[exact (proj2 (direction old) Y)|].
    destruct B as [B|B];[apply untied;exact B|exact B]. }
  exact (IrqCoverage.all_ports _ _ _ _ L (conj T (conj F (conj V (conj PC P))))).
Qed.
End TrapNextAdmits.
