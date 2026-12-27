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
Module Retirement.
Definition translation old st i :=
  (flag st 100163 = true -> source st i p0v = 1 /\ source st i p0a = word st 100166) /\
  (flag st 100179 = true -> source st i p1v = 1 /\ source st i p1a = word st 100188) /\
  (flag st 100193 = true -> source st i p2v = 1 /\ source st i p2a = word st 100207) /\
  (flag st 100216 = true -> source st i p3v = 1 /\ source st i p3a = word st 100226) /\
  Z.b2z (negb (FetchValid.fault old i)) = word st 100065 /\
  (flag st 100065 = true -> source st i paa = word st 100039).
Definition contract snapshots j i :=
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  (CsrIrq.taken old = false ->
     PhysicalChecker.matching old st i /\ translation old st i /\ FenceTrace.contract st i) /\
  Transactions.bank old st i /\ SeqTotal.paths old st i /\ Upstream.writeback snapshots j i /\
  (LdEnable.trap old = false -> LdStep.normal old st i /\ SqNormal.contract snapshots j i).
Lemma reduce start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  contract snapshots j i -> Upstream.contract snapshots j i.
Proof.
  intros L old i E (F & C & N & W & M).
  pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  set (st := fst (snapshots (S j))).
  assert (B : PhysicalChecker.matching old st i /\ WalkTrace.contract st i /\ FenceTrace.contract st i).
  { change (CsrIrq.taken old = false -> PhysicalChecker.matching old st i /\
       translation old st i /\ FenceTrace.contract st i) in F.
    destruct (CsrIrq.taken old) eqn:T.
    - exact (IrqFront.front _ _ _ _ L E (conj T (eq_trans (eq_sym (proj1 (proj1 C))) T))).
    - destruct (F eq_refl) as [R [X D]]. refine (conj R (conj _ D)).
      pose proof (FetchValid.previous _ _ _ _ i L I E) as P. fold old st in P.
      unfold WalkTrace.contract. rewrite P,T. exact X. }
  destruct B as [B [Y D]]. refine (conj B (conj Y (conj D (conj
    (Transactions.bank_step _ _ _ _ L A C) (conj (SeqTotal.refine _ _ _ _ L A N)
      (conj W (conj (fun T => proj1 (M T)) _))))))).
  intro T. exact (SqNormal.refine _ _ _ _ i L I (proj2 (proj2 E)) T (proj2 (M T))).
Qed.
Definition aligned env snapshots k :=
  forall j, S j = k ->
    let old := fst (snapshots j) in let i := Slots.slot (env k) in
    Priority.event (env j) (env k) old i -> contract snapshots j i.
Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots k -> aligned env snapshots k ->
  PhysicalChecker.checked (fst (snapshots k)).
Proof.
  intros L Q. apply (Upstream.on_trace _ _ _ _ L).
  intros j U old i E. subst k. exact (reduce _ _ _ _ L E (Q j eq_refl E)).
Qed.
Definition remaining st :=
  forall n, Safety.pending n -> n <> 113%nat -> Safety.at_port st n.
Theorem safety start env snapshots k :
  DutTrace.legal start env snapshots k -> aligned env snapshots k ->
  let st := fst (snapshots k) in
  DutTrace.safe st <-> remaining st /\
    (DutTrace.signal (env k) reset_n_id 1 1 -> TrapAgreement.mismatch st = false).
Proof.
  intros L Q st. unfold st. rewrite (Safety.split_ports _ _ _ _ L), <- (TrapAgreement.on_trace _ _ _ _ L).
  split.
  - intros [_ D]. split;[exact (fun n P _ => D n P)|exact (D 113%nat ltac:(unfold Safety.pending;lia))].
  - intros [R P]. split;[exact (on_trace _ _ _ _ L Q)|].
    intros n N. destruct (Nat.eq_dec n 113) as [->|U];[exact P|exact (R n N U)].
Qed.
Definition irq_port n := (n<=23 \/ 25<=n<=26 \/ BankRead.checked n \/ 62<=n<=70)%nat.
Theorem interrupt start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  Interrupt.both old st -> forall n, irq_port n -> passes st n.
Proof.
  intros L old st B n R.
  assert (C : CsrIrq.arbitration old st).
  { unfold CsrIrq.arbitration. rewrite (proj1 B),(proj2 B). split;congruence. }
  assert (T : LdEnable.trap old = true) by (unfold LdEnable.trap;rewrite (proj1 B);reflexivity).
  destruct (lt_dec n 2) as [N|N];[exact (IrqFront.parcels _ _ _ _ L B n N)|].
  destruct (lt_dec n 17) as [U|U].
  - apply (when_active _ _ _ _ n L ltac:(lia)). intro A.
    destruct (IrqFront.front _ _ _ _ L (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) B) as [_ [W F]].
    destruct (lt_dec n 12).
    + exact (WalkTrace.check _ _ _ _ L W n ltac:(lia)).
    + exact (FenceTrace.check _ _ _ _ L F n ltac:(lia)).
  - assert (D : TrapEffects.decoder old) by (unfold TrapEffects.decoder;rewrite (proj1 B);discriminate).
    destruct R as [R|[R|[R|R]]].
    + exact (TrapEffects.on_trace _ _ _ _ L C T D n ltac:(lia)).
    + exact (PhysicalEvent.trace _ _ _ _ L (fun _ => CsrIrq.event _ _ _ _ L C) n R).
    + exact (Transactions.interrupt _ _ _ _ L B n R).
    + destruct (lt_dec n 67).
      * refine (ReadTrace.on_trace _ _ _ _ L _ n ltac:(lia)).
        intros A K. destruct (Frame.at_edge _ _ _ _ L) as [d H].
        assert (I : flag st 208728 = true) by (rewrite (Interrupt.selected d st H A);exact (proj2 B)).
        exact (False_rect _ (IrqFront.no_match d st H I (or_intror K))).
      * exact (TrapEffects.on_trace _ _ _ _ L C T D n ltac:(lia)).
Qed.
End Retirement.
