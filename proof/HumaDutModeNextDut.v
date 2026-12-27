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
Module ModeNextDut.
Import TrapLogic.
Definition machine (cause mask m : Z) :=
  let ev := TrapCases.fired cause in
  let toS := TrapCases.fired mask in
  (ev 1 && (m =? 0) && negb (toS 8)) ||
  (ev 1 && (m =? 1) && negb (toS 9)) ||
  (ev 1 && (m =? 3)) ||
  (ev 6 && negb (toS 12)) || (ev 5 && negb (toS 13)) ||
  (ev 4 && negb (toS 15)) || (ev 7 && negb (toS 2)) ||
  (ev 11 && negb (toS 3 && negb (m =? 3))).
Lemma route d st : observed d st -> CsrIrq.taken st = false ->
  flag st 57020 = machine (word st 89888) (word st 235492) (mode st).
Proof.
  intros H T.
  destruct (irq _ _ H) as [X57010 X57021].
  destruct (modes _ _ H) as [X56999 [X57001 X57003]].
  pose proof (RobFlags.bit_at d st H (deleg 3) ltac:(vm_compute;repeat constructor;discriminate)) as deleg3.
  assert (X57005 : PhysicalGuard.read d st 57005 (negb (mode st =? 3))).
  { destruct (PhysicalPc.get _ _ H 235493 2 848 852 ltac:(vm_compute;auto)) as [D Y].
    fold (mode st) in Y,D. change (0 <= mode st < 4) in D. unfold rd in Y.
    apply (compute _ _ H 57005 1 8 896 (VExprBinOp VBinNEq (node 235493) (RV.lit 2 3)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Y.
    assert (mode st=0 \/ mode st=1 \/ mode st=2 \/ mode st=3) as [-> | [-> | [-> | ->]]] by lia;reflexivity. }
  pose proof (band d st H 57006 32 419 (tap_expr 1 (deleg 3)) (node 57005) _ _ ltac:(vm_compute;reflexivity) deleg3 X57005) as X57006.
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
  rewrite (ReadRoute.bit_value _ _ _ _ X57020),T,andb_false_r. reflexivity.
Qed.
End ModeNextDut.
