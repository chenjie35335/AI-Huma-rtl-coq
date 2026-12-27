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
Module IrqTarget.
Import TrapCases TrapPriority RobFlags.
Definition returns k p ill flush :=
  (select k p ill true flush =? (if flush then 1 else 0)).
Definition cases k p := all (fun ill => all (returns k p ill)).
Lemma checked :
  forallb (fun k => forallb (fun p => cases (Z.of_nat k) (Z.of_nat p)) (seq 0 8)) (seq 0 32) = true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque TrapPriority.select rob.
Lemma checked_at k p ill flush : 0<=k<32 -> 0<=p<8 ->
  returns k p ill flush = true.
Proof.
  intros K P.
  pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat k)
    (proj2 (in_seq 32 0 (Z.to_nat k)) ltac:(lia))) as X.
  pose proof (proj1 (forallb_forall _ _) X (Z.to_nat p)
    (proj2 (in_seq 8 0 (Z.to_nat p)) ltac:(lia))) as Y.
  rewrite !Z2Nat.id in Y by lia. exact (all_apply _ (all_apply _ Y ill) flush).
Qed.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Lemma event_zero : CsrIrq.taken st = true -> word st 89888 = (if flag st 89879 then 1 else 0).
Proof.
  intro T. rewrite (encoded d st H),T.
  apply Z.eqb_eq. apply checked_at.
  - exact (proj1 (good_tap _ _ H 5 (row 0 0) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))).
  - exact (proj1 (good_tap _ _ H 3 triple ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))).
Qed.
Import TrapLogic.
Lemma machine : CsrIrq.taken st = true -> flag st 57020 = flag st 56995.
Proof.
  intro T.
  destruct (irq _ _ H) as [X57010 X57021].
  destruct (modes _ _ H) as [X56999 [X57001 X57003]].
  pose proof (tap_bit _ _ H 57006 32 419 ltac:(vm_compute;auto)) as X57006.
  pose proof (RobFlags.bit_at d st H (event 1) ltac:(vm_compute;repeat constructor;discriminate)) as event1.
  pose proof (band d st H 57000 302 509 (tap_expr 1 (event 1)) (node 56999) _ _ ltac:(vm_compute;reflexivity) event1 X56999) as X57000.
  pose proof (RobFlags.bit_at d st H (deleg 8) ltac:(vm_compute;repeat constructor;discriminate)) as deleg8.
  pose proof (inv d st H 57041 8 924 (tap_expr 1 (deleg 8)) _ ltac:(vm_compute;reflexivity) deleg8) as X57041.
  pose proof (band d st H 57040 306 225 (node 57000) (node 57041) _ _ ltac:(vm_compute;reflexivity) X57000 X57041) as X57040.
  pose proof (gate_or d st H 57011 309 14 57010 57040 _ _ ltac:(vm_compute;reflexivity) X57010 X57040) as X57011.
  pose proof (band d st H 57002 302 510 (tap_expr 1 (event 1)) (node 57001) _ _ ltac:(vm_compute;reflexivity) event1 X57001) as X57002.
  pose proof (RobFlags.bit_at d st H (deleg 9) ltac:(vm_compute;repeat constructor;discriminate)) as deleg9.
  pose proof (inv d st H 57038 8 923 (tap_expr 1 (deleg 9)) _ ltac:(vm_compute;reflexivity) deleg9) as X57038.
  pose proof (band d st H 57039 306 227 (node 57002) (node 57038) _ _ ltac:(vm_compute;reflexivity) X57002 X57038) as X57039.
  pose proof (gate_or d st H 57012 315 307 57011 57039 _ _ ltac:(vm_compute;reflexivity) X57011 X57039) as X57012.
  pose proof (band d st H 57004 302 511 (tap_expr 1 (event 1)) (node 57003) _ _ ltac:(vm_compute;reflexivity) event1 X57003) as X57004.
  pose proof (gate_or d st H 57013 322 705 57012 57004 _ _ ltac:(vm_compute;reflexivity) X57012 X57004) as X57013.
  pose proof (RobFlags.bit_at d st H (event 6) ltac:(vm_compute;repeat constructor;discriminate)) as event6.
  pose proof (RobFlags.bit_at d st H (deleg 12) ltac:(vm_compute;repeat constructor;discriminate)) as deleg12.
  pose proof (inv d st H 57036 8 922 (tap_expr 1 (deleg 12)) _ ltac:(vm_compute;reflexivity) deleg12) as X57036.
  pose proof (band d st H 57037 302 516 (tap_expr 1 (event 6)) (node 57036) _ _ ltac:(vm_compute;reflexivity) event6 X57036) as X57037.
  pose proof (gate_or d st H 57014 325 162 57013 57037 _ _ ltac:(vm_compute;reflexivity) X57013 X57037) as X57014.
  pose proof (RobFlags.bit_at d st H (event 5) ltac:(vm_compute;repeat constructor;discriminate)) as event5.
  pose proof (RobFlags.bit_at d st H (deleg 13) ltac:(vm_compute;repeat constructor;discriminate)) as deleg13.
  pose proof (inv d st H 57034 8 921 (tap_expr 1 (deleg 13)) _ ltac:(vm_compute;reflexivity) deleg13) as X57034.
  pose proof (band d st H 57035 302 515 (tap_expr 1 (event 5)) (node 57034) _ _ ltac:(vm_compute;reflexivity) event5 X57034) as X57035.
  pose proof (gate_or d st H 57015 329 428 57014 57035 _ _ ltac:(vm_compute;reflexivity) X57014 X57035) as X57015.
  pose proof (RobFlags.bit_at d st H (event 4) ltac:(vm_compute;repeat constructor;discriminate)) as event4.
  pose proof (RobFlags.bit_at d st H (deleg 15) ltac:(vm_compute;repeat constructor;discriminate)) as deleg15.
  pose proof (inv d st H 57032 8 920 (tap_expr 1 (deleg 15)) _ ltac:(vm_compute;reflexivity) deleg15) as X57032.
  pose proof (band d st H 57033 302 514 (tap_expr 1 (event 4)) (node 57032) _ _ ltac:(vm_compute;reflexivity) event4 X57032) as X57033.
  pose proof (gate_or d st H 57016 334 7 57015 57033 _ _ ltac:(vm_compute;reflexivity) X57015 X57033) as X57016.
  pose proof (RobFlags.bit_at d st H (event 7) ltac:(vm_compute;repeat constructor;discriminate)) as event7.
  pose proof (RobFlags.bit_at d st H (deleg 2) ltac:(vm_compute;repeat constructor;discriminate)) as deleg2.
  pose proof (inv d st H 57017 8 919 (tap_expr 1 (deleg 2)) _ ltac:(vm_compute;reflexivity) deleg2) as X57017.
  pose proof (band d st H 57018 302 512 (tap_expr 1 (event 7)) (node 57017) _ _ ltac:(vm_compute;reflexivity) event7 X57017) as X57018.
  pose proof (gate_or d st H 57019 339 165 57016 57018 _ _ ltac:(vm_compute;reflexivity) X57016 X57018) as X57019.
  pose proof (RobFlags.bit_at d st H (event 11) ltac:(vm_compute;repeat constructor;discriminate)) as event11.
  pose proof (inv d st H 57030 94 706 (node 57006) _ ltac:(vm_compute;reflexivity) X57006) as X57030.
  pose proof (band d st H 57031 302 513 (tap_expr 1 (event 11)) (node 57030) _ _ ltac:(vm_compute;reflexivity) event11 X57030) as X57031.
  pose proof (gate_or d st H 57020 343 16 57019 57031 _ _ ltac:(vm_compute;reflexivity) X57019 X57031) as X57020.
  rewrite (ReadRoute.bit_value _ _ _ _ X57020),T.
  unfold event. cbn [pick key offset]. rewrite (event_zero T).
  destruct (flag st 89879),(flag st 56995);reflexivity.
Qed.
Lemma pending : CsrIrq.taken st = true ->
  (if flag st 57020 then flag st 57007 else flag st 57008) = true.
Proof.
  intro T. rewrite (machine T).
  pose proof (twins d st H 56995 104 632 57007 104 633 56992 56984 56975 94 727 94 726 94 725
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as M.
  pose proof (twins d st H 56996 108 87 57008 108 88 56994 56986 56977 104 631 104 630 104 629
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as S.
  rewrite (ReadRoute.bit_value _ _ _ _ M),(ReadRoute.bit_value _ _ _ _ S).
  unfold CsrIrq.taken in T. apply andb_true_iff in T as [_ T].
  destruct (flag st 56995);exact T.
Qed.
End Circuit.
End IrqTarget.
