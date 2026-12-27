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
From Huma Require Import HumaDutTrapLogic.
Import TrapLogic.
Module TrapRoute.
Lemma combine a b c : a || b || c = (a || c || b).
Proof. destruct a,b,c;reflexivity. Qed.
Lemma add a b c x :
  a || (b && negb x) || (c || (b && x)) = (a || c || b).
Proof. destruct a,b,c,x;reflexivity. Qed.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma routed : B 57100 (causes st).
Proof.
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
  pose proof (band d st H 57050 306 226 (node 57000) (tap_expr 1 (deleg 8)) _ _ ltac:(vm_compute;reflexivity) X57000 deleg8) as X57050.
  pose proof (gate_or d st H 57022 309 15 57021 57050 _ _ ltac:(vm_compute;reflexivity) X57021 X57050) as X57022.
  pose proof (band d st H 57051 306 228 (node 57002) (tap_expr 1 (deleg 9)) _ _ ltac:(vm_compute;reflexivity) X57002 deleg9) as X57051.
  pose proof (gate_or d st H 57024 315 308 57022 57051 _ _ ltac:(vm_compute;reflexivity) X57022 X57051) as X57024.
  pose proof (band d st H 57049 302 521 (tap_expr 1 (event 6)) (tap_expr 1 (deleg 12)) _ _ ltac:(vm_compute;reflexivity) event6 deleg12) as X57049.
  pose proof (gate_or d st H 57025 322 706 57024 57049 _ _ ltac:(vm_compute;reflexivity) X57024 X57049) as X57025.
  pose proof (band d st H 57048 302 520 (tap_expr 1 (event 5)) (tap_expr 1 (deleg 13)) _ _ ltac:(vm_compute;reflexivity) event5 deleg13) as X57048.
  pose proof (gate_or d st H 57026 325 163 57025 57048 _ _ ltac:(vm_compute;reflexivity) X57025 X57048) as X57026.
  pose proof (band d st H 57047 302 519 (tap_expr 1 (event 4)) (tap_expr 1 (deleg 15)) _ _ ltac:(vm_compute;reflexivity) event4 deleg15) as X57047.
  pose proof (gate_or d st H 57027 329 429 57026 57047 _ _ ltac:(vm_compute;reflexivity) X57026 X57047) as X57027.
  pose proof (band d st H 57046 302 518 (tap_expr 1 (event 7)) (tap_expr 1 (deleg 2)) _ _ ltac:(vm_compute;reflexivity) event7 deleg2) as X57046.
  pose proof (gate_or d st H 57028 334 8 57027 57046 _ _ ltac:(vm_compute;reflexivity) X57027 X57046) as X57028.
  pose proof (band d st H 57044 302 517 (tap_expr 1 (event 11)) (node 57006) _ _ ltac:(vm_compute;reflexivity) event11 X57006) as X57044.
  pose proof (gate_or d st H 57029 339 166 57028 57044 _ _ ltac:(vm_compute;reflexivity) X57028 X57044) as X57029.
  pose proof (gate_or d st H 57100 346 62 57020 57029 _ _ ltac:(vm_compute;reflexivity) X57020 X57029) as X57100.
  rewrite !add,(combine _ ((_ =? 1) && (mode st =? 3))),!add in X57100.
  assert (I : flag st 56995 && CsrIrq.taken st || (flag st 56996 && CsrIrq.taken st) = CsrIrq.taken st).
  { unfold CsrIrq.taken. destruct (flag st 58457),(flag st 56995),(flag st 56996);reflexivity. }
  rewrite I in X57100.
  fold (mode st) in X57100. unfold causes,selected,bit_set.
  pose proof (proj1 (PhysicalPc.get _ _ H 235493 2 848 852 ltac:(vm_compute;auto))) as M.
  change (0 <= mode st < 4) in M.
  revert X57100.
  generalize (CsrIrq.taken st),(pick st 1 (event 1) =? 1).
  intros a b. assert (mode st=0 \/ mode st=1 \/ mode st=2 \/ mode st=3) as [-> | [-> | [-> | ->]]] by lia;
    destruct a,b;exact (fun x => x).
Qed.
End Circuit.
End TrapRoute.
