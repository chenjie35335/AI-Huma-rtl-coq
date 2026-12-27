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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic HumaDutIrqTarget HumaDutTrapPriority HumaDutWbBase.

From Huma Require Import HumaDutCauseGate.
Module CauseRequest.
Import TrapLogic.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Hypothesis T : CsrIrq.taken st = true.
Lemma clear_event i : proper 1 (event i) ->
  (forall b:bool, bitSlice (if b then 1 else 0) i (i+1) = 0) ->
  ev d st (tap_expr 1 (event i)) = value 1 (Z.b2z false).
Proof.
  intros P F. pose proof (proj2 (good_tap d st H 1 _ ltac:(lia) P)) as X.
  unfold event in X. cbn [pick key offset] in X.
  rewrite (IrqTarget.event_zero d st H T),F in X. exact X.
Qed.
Definition machine_expr := (join 10 8 (join 2 1 (node 57031) (tap_expr 1 (event 7))) (join 8 4 (join 4 2 (join 2 1 (node 57033) (node 57035)) (join 2 1 (node 57037) (node 57039))) (join 4 2 (join 2 1 (node 57040) (node 57043)) (join 2 1 (node 56984) (node 56975))))).
Definition machine (sw ti ex:bool) :=
  (parts (parts (Z.b2z false) (Z.b2z false) 1 1) (parts (parts (parts (Z.b2z false) (Z.b2z false) 1 1) (parts (Z.b2z false) (Z.b2z false) 1 1) 2 2) (parts (parts (Z.b2z false) (Z.b2z ex) 1 1) (parts (Z.b2z ti) (Z.b2z sw) 1 1) 2 2) 4 4) 2 8).
Lemma machine_value : ev d st machine_expr = value 10 (machine (flag st 56975) (flag st 56984) (flag st 56992)).
Proof.
  pose proof (tap_bit _ _ H 56975 94 725 ltac:(vm_compute;auto)) as X56975.
  pose proof (tap_bit _ _ H 56984 94 726 ltac:(vm_compute;auto)) as X56984.
  pose proof (tap_bit _ _ H 56992 94 727 ltac:(vm_compute;auto)) as X56992.
  destruct (modes _ _ H) as [X56999 [X57001 X57003]].
  pose proof (tap_bit _ _ H 57006 32 419 ltac:(vm_compute;auto)) as X57006.
  pose proof (clear_event 1 ltac:(vm_compute;repeat constructor;discriminate) ltac:(intros [];reflexivity)) as event1.
  pose proof (band d st H 57000 302 509 (tap_expr 1 (event 1)) (node 56999) _ _ ltac:(vm_compute;reflexivity) event1 X56999) as X57000.
  pose proof (RobFlags.bit_at d st H (deleg 8) ltac:(vm_compute;repeat constructor;discriminate)) as deleg8.
  pose proof (inv d st H 57041 8 924 (tap_expr 1 (deleg 8)) _ ltac:(vm_compute;reflexivity) deleg8) as X57041.
  pose proof (band d st H 57040 306 225 (node 57000) (node 57041) _ _ ltac:(vm_compute;reflexivity) X57000 X57041) as X57040.
  pose proof (band d st H 57002 302 510 (tap_expr 1 (event 1)) (node 57001) _ _ ltac:(vm_compute;reflexivity) event1 X57001) as X57002.
  pose proof (RobFlags.bit_at d st H (deleg 9) ltac:(vm_compute;repeat constructor;discriminate)) as deleg9.
  pose proof (inv d st H 57038 8 923 (tap_expr 1 (deleg 9)) _ ltac:(vm_compute;reflexivity) deleg9) as X57038.
  pose proof (band d st H 57039 306 227 (node 57002) (node 57038) _ _ ltac:(vm_compute;reflexivity) X57002 X57038) as X57039.
  pose proof (band d st H 57004 302 511 (tap_expr 1 (event 1)) (node 57003) _ _ ltac:(vm_compute;reflexivity) event1 X57003) as X57004.
  pose proof (clear_event 6 ltac:(vm_compute;repeat constructor;discriminate) ltac:(intros [];reflexivity)) as event6.
  pose proof (RobFlags.bit_at d st H (deleg 12) ltac:(vm_compute;repeat constructor;discriminate)) as deleg12.
  pose proof (inv d st H 57036 8 922 (tap_expr 1 (deleg 12)) _ ltac:(vm_compute;reflexivity) deleg12) as X57036.
  pose proof (band d st H 57037 302 516 (tap_expr 1 (event 6)) (node 57036) _ _ ltac:(vm_compute;reflexivity) event6 X57036) as X57037.
  pose proof (clear_event 5 ltac:(vm_compute;repeat constructor;discriminate) ltac:(intros [];reflexivity)) as event5.
  pose proof (RobFlags.bit_at d st H (deleg 13) ltac:(vm_compute;repeat constructor;discriminate)) as deleg13.
  pose proof (inv d st H 57034 8 921 (tap_expr 1 (deleg 13)) _ ltac:(vm_compute;reflexivity) deleg13) as X57034.
  pose proof (band d st H 57035 302 515 (tap_expr 1 (event 5)) (node 57034) _ _ ltac:(vm_compute;reflexivity) event5 X57034) as X57035.
  pose proof (clear_event 4 ltac:(vm_compute;repeat constructor;discriminate) ltac:(intros [];reflexivity)) as event4.
  pose proof (RobFlags.bit_at d st H (deleg 15) ltac:(vm_compute;repeat constructor;discriminate)) as deleg15.
  pose proof (inv d st H 57032 8 920 (tap_expr 1 (deleg 15)) _ ltac:(vm_compute;reflexivity) deleg15) as X57032.
  pose proof (band d st H 57033 302 514 (tap_expr 1 (event 4)) (node 57032) _ _ ltac:(vm_compute;reflexivity) event4 X57032) as X57033.
  pose proof (clear_event 7 ltac:(vm_compute;repeat constructor;discriminate) ltac:(intros [];reflexivity)) as event7.
  pose proof (clear_event 11 ltac:(vm_compute;repeat constructor;discriminate) ltac:(intros [];reflexivity)) as event11.
  pose proof (inv d st H 57030 94 706 (node 57006) _ ltac:(vm_compute;reflexivity) X57006) as X57030.
  pose proof (band d st H 57031 302 513 (tap_expr 1 (event 11)) (node 57030) _ _ ltac:(vm_compute;reflexivity) event11 X57030) as X57031.
  pose proof (band d st H 57042 306 229 (node 57004) (node 57041) _ _ ltac:(vm_compute;reflexivity) X57004 X57041) as X57042.
  pose proof (gate_or d st H 57043 309 17 56992 57042 _ _ ltac:(vm_compute;reflexivity) X56992 X57042) as X57043.
  change (PhysicalGuard.read d st 57043 (flag st 56992 || false)) in X57043. rewrite orb_false_r in X57043.
  exact
    (join_value d st 2 8 (join 2 1 (node 57031) (tap_expr 1 (event 7))) (join 8 4 (join 4 2 (join 2 1 (node 57033) (node 57035)) (join 2 1 (node 57037) (node 57039))) (join 4 2 (join 2 1 (node 57040) (node 57043)) (join 2 1 (node 56984) (node 56975)))) _ _ ltac:(lia) ltac:(lia)
    (join_value d st 1 1 (node 57031) (tap_expr 1 (event 7)) _ _ ltac:(lia) ltac:(lia) X57031 event7)
    (join_value d st 4 4 (join 4 2 (join 2 1 (node 57033) (node 57035)) (join 2 1 (node 57037) (node 57039))) (join 4 2 (join 2 1 (node 57040) (node 57043)) (join 2 1 (node 56984) (node 56975))) _ _ ltac:(lia) ltac:(lia)
    (join_value d st 2 2 (join 2 1 (node 57033) (node 57035)) (join 2 1 (node 57037) (node 57039)) _ _ ltac:(lia) ltac:(lia)
    (join_value d st 1 1 (node 57033) (node 57035) _ _ ltac:(lia) ltac:(lia) X57033 X57035)
    (join_value d st 1 1 (node 57037) (node 57039) _ _ ltac:(lia) ltac:(lia) X57037 X57039))
    (join_value d st 2 2 (join 2 1 (node 57040) (node 57043)) (join 2 1 (node 56984) (node 56975)) _ _ ltac:(lia) ltac:(lia)
    (join_value d st 1 1 (node 57040) (node 57043) _ _ ltac:(lia) ltac:(lia) X57040 X57043)
    (join_value d st 1 1 (node 56984) (node 56975) _ _ ltac:(lia) ltac:(lia) X56984 X56975)))).
Qed.
Definition supervisor_expr := (join 9 8 (node 57044) (join 8 4 (join 4 2 (join 2 1 (node 57046) (node 57047)) (join 2 1 (node 57048) (node 57049))) (join 4 2 (join 2 1 (node 56977) (node 57050)) (join 2 1 (node 56986) (node 57052))))).
Definition supervisor (sw ti ex:bool) :=
  (parts (Z.b2z false) (parts (parts (parts (Z.b2z false) (Z.b2z false) 1 1) (parts (Z.b2z false) (Z.b2z false) 1 1) 2 2) (parts (parts (Z.b2z sw) (Z.b2z false) 1 1) (parts (Z.b2z ti) (Z.b2z ex) 1 1) 2 2) 4 4) 1 8).
Lemma supervisor_value : ev d st supervisor_expr = value 9 (supervisor (flag st 56977) (flag st 56986) (flag st 56994)).
Proof.
  pose proof (tap_bit _ _ H 56977 104 629 ltac:(vm_compute;auto)) as X56977.
  pose proof (tap_bit _ _ H 56986 104 630 ltac:(vm_compute;auto)) as X56986.
  pose proof (tap_bit _ _ H 56994 104 631 ltac:(vm_compute;auto)) as X56994.
  destruct (modes _ _ H) as [X56999 [X57001 X57003]].
  pose proof (tap_bit _ _ H 57006 32 419 ltac:(vm_compute;auto)) as X57006.
  pose proof (clear_event 1 ltac:(vm_compute;repeat constructor;discriminate) ltac:(intros [];reflexivity)) as event1.
  pose proof (band d st H 57000 302 509 (tap_expr 1 (event 1)) (node 56999) _ _ ltac:(vm_compute;reflexivity) event1 X56999) as X57000.
  pose proof (RobFlags.bit_at d st H (deleg 8) ltac:(vm_compute;repeat constructor;discriminate)) as deleg8.
  pose proof (band d st H 57002 302 510 (tap_expr 1 (event 1)) (node 57001) _ _ ltac:(vm_compute;reflexivity) event1 X57001) as X57002.
  pose proof (RobFlags.bit_at d st H (deleg 9) ltac:(vm_compute;repeat constructor;discriminate)) as deleg9.
  pose proof (clear_event 6 ltac:(vm_compute;repeat constructor;discriminate) ltac:(intros [];reflexivity)) as event6.
  pose proof (RobFlags.bit_at d st H (deleg 12) ltac:(vm_compute;repeat constructor;discriminate)) as deleg12.
  pose proof (clear_event 5 ltac:(vm_compute;repeat constructor;discriminate) ltac:(intros [];reflexivity)) as event5.
  pose proof (RobFlags.bit_at d st H (deleg 13) ltac:(vm_compute;repeat constructor;discriminate)) as deleg13.
  pose proof (clear_event 4 ltac:(vm_compute;repeat constructor;discriminate) ltac:(intros [];reflexivity)) as event4.
  pose proof (RobFlags.bit_at d st H (deleg 15) ltac:(vm_compute;repeat constructor;discriminate)) as deleg15.
  pose proof (clear_event 7 ltac:(vm_compute;repeat constructor;discriminate) ltac:(intros [];reflexivity)) as event7.
  pose proof (RobFlags.bit_at d st H (deleg 2) ltac:(vm_compute;repeat constructor;discriminate)) as deleg2.
  pose proof (clear_event 11 ltac:(vm_compute;repeat constructor;discriminate) ltac:(intros [];reflexivity)) as event11.
  pose proof (band d st H 57050 306 226 (node 57000) (tap_expr 1 (deleg 8)) _ _ ltac:(vm_compute;reflexivity) X57000 deleg8) as X57050.
  pose proof (band d st H 57051 306 228 (node 57002) (tap_expr 1 (deleg 9)) _ _ ltac:(vm_compute;reflexivity) X57002 deleg9) as X57051.
  pose proof (band d st H 57049 302 521 (tap_expr 1 (event 6)) (tap_expr 1 (deleg 12)) _ _ ltac:(vm_compute;reflexivity) event6 deleg12) as X57049.
  pose proof (band d st H 57048 302 520 (tap_expr 1 (event 5)) (tap_expr 1 (deleg 13)) _ _ ltac:(vm_compute;reflexivity) event5 deleg13) as X57048.
  pose proof (band d st H 57047 302 519 (tap_expr 1 (event 4)) (tap_expr 1 (deleg 15)) _ _ ltac:(vm_compute;reflexivity) event4 deleg15) as X57047.
  pose proof (band d st H 57046 302 518 (tap_expr 1 (event 7)) (tap_expr 1 (deleg 2)) _ _ ltac:(vm_compute;reflexivity) event7 deleg2) as X57046.
  pose proof (band d st H 57044 302 517 (tap_expr 1 (event 11)) (node 57006) _ _ ltac:(vm_compute;reflexivity) event11 X57006) as X57044.
  pose proof (gate_or d st H 57052 309 16 56994 57051 _ _ ltac:(vm_compute;reflexivity) X56994 X57051) as X57052.
  change (PhysicalGuard.read d st 57052 (flag st 56994 || false)) in X57052. rewrite orb_false_r in X57052.
  exact
    (join_value d st 1 8 (node 57044) (join 8 4 (join 4 2 (join 2 1 (node 57046) (node 57047)) (join 2 1 (node 57048) (node 57049))) (join 4 2 (join 2 1 (node 56977) (node 57050)) (join 2 1 (node 56986) (node 57052)))) _ _ ltac:(lia) ltac:(lia) X57044
    (join_value d st 4 4 (join 4 2 (join 2 1 (node 57046) (node 57047)) (join 2 1 (node 57048) (node 57049))) (join 4 2 (join 2 1 (node 56977) (node 57050)) (join 2 1 (node 56986) (node 57052))) _ _ ltac:(lia) ltac:(lia)
    (join_value d st 2 2 (join 2 1 (node 57046) (node 57047)) (join 2 1 (node 57048) (node 57049)) _ _ ltac:(lia) ltac:(lia)
    (join_value d st 1 1 (node 57046) (node 57047) _ _ ltac:(lia) ltac:(lia) X57046 X57047)
    (join_value d st 1 1 (node 57048) (node 57049) _ _ ltac:(lia) ltac:(lia) X57048 X57049))
    (join_value d st 2 2 (join 2 1 (node 56977) (node 57050)) (join 2 1 (node 56986) (node 57052)) _ _ ltac:(lia) ltac:(lia)
    (join_value d st 1 1 (node 56977) (node 57050) _ _ ltac:(lia) ltac:(lia) X56977 X57050)
    (join_value d st 1 1 (node 56986) (node 57052) _ _ ltac:(lia) ltac:(lia) X56986 X57052)))).
Qed.
End Circuit. End CauseRequest.
