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
From Huma Require Import HumaDutModeDut HumaDutModeTrace HumaDutModeRef HumaDutNpcRob.
Import ModeDut.
From Huma Require Import HumaDutWbBase HumaDutRedirect HumaDutModePolicy HumaDutSeqTotal HumaDutNpc.
From Huma Require Import HumaDutVector HumaDutTvec.
Module RedirectStep.
Import Vector.
Definition paths old st i :=
  if CsrIrq.taken old then
    (~direct old -> Redirect.vector old = Tvec.address (tv old) (word st 208710))
  else if CsrIrq.synchronous old then
    (~direct old -> Redirect.vector old = PhysicalPc.base (tv old))
  else if negb (word old 89879 =? 0) then Redirect.chosen old = SeqTotal.successor old st i
  else if Npc.ctl old i then Npc.target old i = SeqTotal.successor old st i
  else SeqTotal.taken old st i = false /\ word old (Npc.rvc i) = 0.
Lemma nonzero x : 0<=x<2^1 -> negb (x =? 0) = (x =? 1).
Proof. intro B. assert (x=0 \/ x=1) as [->| ->] by lia;reflexivity. Qed.
Theorem refine start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  PhysicalGuard.active st -> CsrIrq.arbitration old st -> ModePolicy.route old st i ->
  TrapAgreement.mismatch old = false -> paths old st i -> SeqTotal.paths old st i.
Proof.
  intros L st old A C R M P. pose proof (DutEdge.previous _ _ _ _ L) as V.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (Frame.at_edge _ _ _ _ V) as [u U].
  pose proof (Redirect.on_trace _ _ _ _ V M) as Z. fold old in Z.
  destruct (shared _ _ _ _ L) as [S I]. fold old st in S,I.
  assert (B : 0<=tv old<2^32).
  { unfold tv. destruct (flag old 57020).
    - exact (proj1 (PhysicalPc.get u old U 235475 32 848 834 ltac:(vm_compute;auto))).
    - exact (proj1 (PhysicalPc.get u old U 235477 32 848 836 ltac:(vm_compute;auto))). }
  assert (J : negb (word st 208728 =? 0) = CsrIrq.taken old).
  { rewrite (nonzero _ (proj1 (PhysicalPc.get d st H 208728 1 160 14 ltac:(vm_compute;auto)))).
    exact (eq_trans (Interrupt.selected d st H A) (eq_sym (proj1 C))). }
  unfold SeqTotal.paths. rewrite Z,J. unfold paths in P. unfold ModePolicy.route in R.
  destruct (CsrIrq.taken old) eqn:T.
  - rewrite (Tvec.reference d st H), (I R). unfold Redirect.chosen,LdEnable.trap. rewrite T. cbn [orb].
    destruct (Z.eq_dec (tv old mod 4) 0) as [D|D];[|exact (P D)].
    rewrite (direct_target u old U D). symmetry. exact (proj2 (Tvec.fixed _ B D) _).
  - assert (Q : negb (word st 99521 =? 0) = CsrIrq.synchronous old).
    { rewrite (nonzero _ (proj1 (PhysicalPc.get d st H 99521 1 831 429 ltac:(vm_compute;auto)))).
      symmetry. exact (proj2 C T). }
    rewrite Q. destruct (CsrIrq.synchronous old) eqn:E;[|exact P].
    rewrite (S R). unfold Redirect.chosen,LdEnable.trap. rewrite T,E. cbn [orb].
    destruct (Z.eq_dec (tv old mod 4) 0) as [D|D];[|exact (P D)].
    rewrite (direct_target u old U D). symmetry. exact (proj1 (Tvec.fixed _ B D)).
Qed.
End RedirectStep.
