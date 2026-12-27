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
Module TrapNextSeip.
Local Open Scope Z_scope.
Lemma bit9 x b : Z.testbit (CsrNormalInject.packed x b) 9 = b.
Proof.
  unfold CsrNormalInject.packed,IrqBits.piece.
  destruct b,(Z.testbit x 5),(Z.testbit x 1);reflexivity.
Qed.
Theorem captured_iff start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  flag old 57254 = false ->
  (word st 232787 = word st 232774 <-> Seip.stable (env j) old).
Proof.
  intros L old st W. split;[|exact (Seip.captured _ _ _ _ L W)].
  pose proof (CsrNormalInject.captured37 _ _ _ _ L) as P.
  pose proof (proj1 (IrqSample.captured _ _ _ _ L)) as Q.
  fold old st in P,Q. rewrite P,Q. unfold CsrNormalInject.mip,Seip.stable.
  intros E V. apply (f_equal (fun x=>Z.testbit x 9)) in E.
  cbv beta in E. rewrite bit9,Z.land_spec,V in E.
  change (flag (env j) 5 = Z.testbit (word old 235487) 9 && true) in E.
  now rewrite andb_true_r in E.
Qed.
Theorem irq_iff start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  PhysicalGuard.active st -> CsrIrq.taken old = true ->
  (passes st 37 <-> Seip.stable (env j) old) /\
  (passes st 51 <-> Seip.stable (env j) old).
Proof.
  intros L old st A T.
  pose proof (CsrAlias.aliases _ _ _ _ 37 51 L ltac:(right;right;left;reflexivity)) as Alias.
  change (passes st 37 <-> passes st 51) in Alias.
  rewrite <- Alias. enough (X:passes st 37 <-> Seip.stable (env j) old) by exact (conj X X).
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as E.
  set (i:=Slots.slot (env (S j))).
  pose proof (IrqExact.accepted _ _ _ _ i L E T) as B.
  pose proof (tap_bit d st H 208728 160 14 ltac:(vm_compute;auto)) as I.
  fold old st in B,H.
  rewrite (Interrupt.selected d st H A),(proj2 B) in I.
  pose proof (proj1 (CsrCause.controls p old P T)) as W.
  assert (K : LdEnable.trap old = true) by (unfold LdEnable.trap;rewrite T;reflexivity).
  destruct (Slots.on_trace _ _ _ _ L) as [Bound R].
  pose proof (ModeEvent.last _ _ _ _ i L Bound (ModeEvent.flush p old P K)) as Y.
  fold st in Y.
  pose proof (PhysicalPc.get _ _ H 232774 32 846 808 ltac:(vm_compute;auto)) as Q.
  pose proof (LoadLogic.mux d st H 100545 834 504 32 208728 (node 232774) (node 83010)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) I Q
    (PhysicalPc.get _ _ H 83010 32 834 143 ltac:(vm_compute;auto))) as M.
  rewrite (CsrPrecise.exact_value d st H 37 bank37 i A ltac:(lia) pin37 Bound (R _ (proj1 pin37))).
  unfold sampled. rewrite Y.
  change (word st 232787 = word st 100545 <-> Seip.stable (env j) old).
  rewrite (CsrWrite.same _ _ _ _ M). exact (captured_iff _ _ _ _ L W).
Qed.
(* On the covered interrupt domain, a change on the valid external SEIP
   input is both necessary and sufficient for the checker to fail. *)
Import TrapNextIrq TrapNextAdmits.
Theorem all_ports_iff start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  PhysicalGuard.active st -> CsrIrq.taken old = true ->
  (discipline snapshots j \/ routes old (fst (replay snapshots j)) (snd (replay snapshots j))) ->
  (distinct (fst (replay snapshots j)) \/ no_tie old) ->
  TrapNextVector.configured snapshots j -> EpcStep.even old ->
  (PhysicalChecker.checked st <->
    (flag (env j) 6 = true -> flag (env j) 5 = Z.testbit (word old 235487) 9)).
Proof.
  intros L old st A T D N V PC. split.
  - intro X. apply (proj1 (proj1 (irq_iff _ _ _ _ L A T))).
    apply Forall_forall. intros x I.
    apply (proj1 (Forall_forall _ _) X x). apply in_concat.
    exists (nth 37 checker_ports []). split;[apply nth_In;vm_compute;lia|exact I].
  - exact (TrapNextVector.all_ports _ _ _ _ L T D N V PC).
Qed.
End TrapNextSeip.
