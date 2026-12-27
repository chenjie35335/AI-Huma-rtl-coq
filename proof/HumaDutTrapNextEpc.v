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
From Huma Require Import HumaDutTrapNextAdmits.
From Huma Require Import HumaDutTrapNextVector HumaDutIrqMasks HumaDutIrqBits HumaDutIrqHold
  HumaDutModeEvent HumaDutCsrCause.
From Huma Require Import HumaDutTrapNextSeip HumaDutFtqPcRead HumaDutEpcTrace
  HumaDutIrqEpc HumaDutEpcRef HumaDutIrqTarget.
Module TrapNextEpc.
Local Open Scope Z_scope.
Definition aligned st := Z.testbit (word st 104617) 0 = false.
Lemma parity x : x mod 2 = 0 <-> Z.testbit x 0 = false.
Proof.
  rewrite <- (Z.mod_pow2_bits_low x 1 0 ltac:(lia)).
  change (x mod 2 = 0 <-> Z.testbit (x mod 2) 0 = false).
  pose proof (Z.mod_pos_bound x 2 ltac:(lia)).
  assert (x mod 2=0 \/ x mod 2=1) as [->| ->] by lia;vm_compute;intuition discriminate.
Qed.
Theorem pc start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  PhysicalGuard.active st -> LdEnable.trap old = true ->
  (EpcStep.even old <-> aligned st).
Proof.
  intros L old st A T.
  pose proof (proj2 (EpcTrace.report _ _ _ _ L A T)) as PC.
  pose proof (proj1 (EpcTrace.paired _ _ _ _ (DutEdge.previous _ _ _ _ L))) as V.
  fold old st in PC,V. unfold EpcStep.even,aligned. rewrite PC,V. apply parity.
Qed.
(* Read the selected EPC even if its comparison fails. The unselected
   register holds, while only the reference clears the low PC bit. *)
Lemma signal_word st k w x : DutTrace.signal st k w x -> word st k = x.
Proof. intros [_ H]. unfold word. rewrite H. reflexivity. Qed.
Theorem irq_iff start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  PhysicalGuard.active st -> CsrIrq.taken old = true -> IrqExact.aligned old ->
  (passes st 39 <-> flag old 57020 = false \/ aligned st) /\
  (passes st 47 <-> flag old 57020 = true \/ aligned st).
Proof.
  intros L old st A T D.
  set (i:=Slots.slot (env (S j))).
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as E.
  pose proof (proj2 (IrqExact.route _ _ _ _ i L E T) D) as R.
  pose proof (IrqExact.accepted _ _ _ _ i L E T) as B.
  assert (F : flag st 208728 = true) by (rewrite (Interrupt.selected d st H A);exact (proj2 B)).
  destruct (EpcRef.reference d st H F) as [M S0].
  assert (K : LdEnable.trap old = true) by (unfold LdEnable.trap;rewrite T;reflexivity).
  destruct (Slots.on_trace _ _ _ _ L) as [Bound W].
  pose proof (ModeEvent.last _ _ _ _ i L Bound (ModeEvent.flush p old P K)) as Y.
  pose proof (IrqEpc.dut39 p old P st U T) as X.
  pose proof (IrqEpc.dut47 p old P st U T) as Z0.
  pose proof (proj2 (EpcTrace.report _ _ _ _ L A K)) as PC.
  fold old st in PC,R,Y.
  rewrite (CsrPrecise.exact_value d st H 39 bank39 i A ltac:(lia) pin39 Bound (W _ (proj1 pin39))),
    (CsrPrecise.exact_value d st H 47 bank47 i A ltac:(lia) pin47 Bound (W _ (proj1 pin47))).
  unfold sampled. rewrite Y. cbn [post spec bank39 bank47].
  assert (G:word old 130106 = EpcRef.base (word st 104617) <-> aligned st).
  { rewrite <- PC. unfold aligned. rewrite <- parity, <- EpcRef.exact. split;apply eq_sym. }
  rewrite X,Z0,(IrqTarget.machine p old P T),R.
  rewrite (signal_word _ _ _ _ M),(signal_word _ _ _ _ S0).
  destruct (ModeRef.delegate st);cbn [negb];intuition congruence.
Qed.
Lemma port st n : (n<71)%nat -> PhysicalChecker.checked st -> passes st n.
Proof.
  intros N X. apply Forall_forall. intros x I.
  apply (proj1 (Forall_forall _ _) X x). apply in_concat.
  exists (nth n checker_ports []). split;[apply nth_In;exact N|exact I].
Qed.
Import TrapNextIrq TrapNextAdmits.
Theorem all_ports_iff start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  PhysicalGuard.active st -> CsrIrq.taken old = true ->
  (discipline snapshots j \/ routes old (fst (replay snapshots j)) (snd (replay snapshots j))) ->
  (distinct (fst (replay snapshots j)) \/ no_tie old) ->
  TrapNextVector.configured snapshots j ->
  (PhysicalChecker.checked st <-> aligned st /\ Seip.stable (env j) old).
Proof.
  intros L old st A T D N V.
  assert (K : LdEnable.trap old = true) by (unfold LdEnable.trap;rewrite T;reflexivity).
  pose proof (pc _ _ _ _ L A K) as C.
  split.
  - intro X. split;[|exact (proj1 (proj1 (TrapNextSeip.irq_iff _ _ _ _ L A T)) (port st 37 ltac:(lia) X))].
    pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as E.
    assert (Y:routes old (fst (replay snapshots j)) (snd (replay snapshots j))).
    { destruct D as [D|D];[exact (stable _ _ _ _ _ L E D)|exact D]. }
    rewrite <- (replayed _ _ _ _ _ L E) in Y.
    destruct (irq_iff _ _ _ _ L A T (proj2 (direction old) Y)) as [M S0].
    pose proof (proj1 M (port st 39 ltac:(lia) X)) as B.
    pose proof (proj1 S0 (port st 47 ltac:(lia) X)) as F.
    fold st in B,F. intuition congruence.
  - intros [B S0]. exact (proj2 (TrapNextSeip.all_ports_iff _ _ _ _ L A T D N V (proj2 C B)) S0).
Qed.
End TrapNextEpc.
