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
From Huma Require Import HumaDutCauseGate HumaDutCauseRequest HumaDutCauseRows HumaDutIrqVector.
From Huma Require Import HumaCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutTrapAgreement HumaDutModeNextDut HumaDutModeNextTrap HumaDutTrapCases HumaDutCauseCode HumaDutCsrEvent HumaDutIrqWinner HumaDutIrqWindow.
Module PipelineTrapCause.
Import TrapLogic.
Definition machine x mask m :=
 let e:=TrapCases.fired x in let f:=TrapCases.fired mask in
  (parts (parts (Z.b2z (e 11 && negb (f 3 && negb (m =? 3)))) (Z.b2z (e 7)) 1 1) (parts (parts (parts (Z.b2z (e 4 && negb (f 15))) (Z.b2z (e 5 && negb (f 13))) 1 1) (parts (Z.b2z (e 6 && negb (f 12))) (Z.b2z (e 1 && (m =? 1) && negb (f 9))) 1 1) 2 2) (parts (parts (Z.b2z (e 1 && (m =? 0) && negb (f 8))) (Z.b2z (e 1 && (m =? 3) && negb (f 8))) 1 1) (parts (Z.b2z (false)) (Z.b2z (false)) 1 1) 2 2) 4 4) 2 8).
Definition supervisor x mask m :=
 let e:=TrapCases.fired x in let f:=TrapCases.fired mask in
  (parts (Z.b2z (e 11 && (f 3 && negb (m =? 3)))) (parts (parts (parts (Z.b2z (e 7 && f 2)) (Z.b2z (e 4 && f 15)) 1 1) (parts (Z.b2z (e 5 && f 13)) (Z.b2z (e 6 && f 12)) 1 1) 2 2) (parts (parts (Z.b2z (false)) (Z.b2z (e 1 && (m =? 0) && f 8)) 1 1) (parts (Z.b2z (false)) (Z.b2z (e 1 && (m =? 1) && f 9)) 1 1) 2 2) 4 4) 1 8).
Definition code x m mask :=
 if (x =? 2) && (m =? 3) && TrapCases.fired mask 8 then 0 else ModeNextTrap.code x m.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis W:IrqWinner.open_window st.
Hypothesis I:CsrIrq.taken st=false.
Lemma pending: flag st 56975=false /\ flag st 56984=false /\ flag st 56992=false /\
 flag st 56977=false /\ flag st 56986=false /\ flag st 56994=false.
Proof.
 pose proof I as T. unfold CsrIrq.taken in T. unfold IrqWinner.open_window in W.
 destruct (CauseCode.pending d st H) as [A B]. rewrite W,A,B in T.
 unfold CauseCode.m,CauseCode.s,any in T. cbn [andb sw ti ex] in T. rewrite !orb_false_iff in T. tauto.
Qed.
Lemma breakpoint:PhysicalGuard.read d st 57006 (TrapCases.fired (word st 235492) 3 && negb (mode st =? 3)).
Proof.
  pose proof (RobFlags.bit_at d st H (deleg 3) ltac:(vm_compute;repeat constructor;discriminate)) as deleg3.
  assert (X57005 : PhysicalGuard.read d st 57005 (negb (mode st =? 3))).
  { destruct (PhysicalPc.get _ _ H 235493 2 848 852 ltac:(vm_compute;auto)) as [D Y].
    fold (mode st) in Y,D. change (0 <= mode st < 4) in D. unfold rd in Y.
    apply (compute _ _ H 57005 1 8 896 (VExprBinOp VBinNEq (node 235493) (RV.lit 2 3)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Y.
    assert (mode st=0 \/ mode st=1 \/ mode st=2 \/ mode st=3) as [-> | [-> | [-> | ->]]] by lia;reflexivity. }
  pose proof (band d st H 57006 32 419 (tap_expr 1 (deleg 3)) (node 57005) _ _ ltac:(vm_compute;reflexivity) deleg3 X57005) as X57006.
 exact X57006.
Qed.
Lemma machine_value : ev d st CauseRequest.machine_expr =
 value 10 (machine (word st 89888) (word st 235492) (mode st)).
Proof.
  destruct pending as (A&B&C&D&E&F).
  pose proof (tap_bit _ _ H 56975 94 725 ltac:(vm_compute;auto)) as X56975.
  pose proof (tap_bit _ _ H 56984 94 726 ltac:(vm_compute;auto)) as X56984.
  pose proof (tap_bit _ _ H 56992 94 727 ltac:(vm_compute;auto)) as X56992.
  rewrite A in X56975. rewrite B in X56984. rewrite C in X56992.
  destruct (modes _ _ H) as [X56999 [X57001 X57003]].
  pose proof breakpoint as X57006.
  pose proof (RobFlags.bit_at d st H (event 1) ltac:(vm_compute;repeat constructor;discriminate)) as event1.
  pose proof (band d st H 57000 302 509 (tap_expr 1 (event 1)) (node 56999) _ _ ltac:(vm_compute;reflexivity) event1 X56999) as X57000.
  pose proof (RobFlags.bit_at d st H (deleg 8) ltac:(vm_compute;repeat constructor;discriminate)) as deleg8.
  pose proof (inv d st H 57041 8 924 (tap_expr 1 (deleg 8)) _ ltac:(vm_compute;reflexivity) deleg8) as X57041.
  pose proof (band d st H 57040 306 225 (node 57000) (node 57041) _ _ ltac:(vm_compute;reflexivity) X57000 X57041) as X57040.
  pose proof (band d st H 57002 302 510 (tap_expr 1 (event 1)) (node 57001) _ _ ltac:(vm_compute;reflexivity) event1 X57001) as X57002.
  pose proof (RobFlags.bit_at d st H (deleg 9) ltac:(vm_compute;repeat constructor;discriminate)) as deleg9.
  pose proof (inv d st H 57038 8 923 (tap_expr 1 (deleg 9)) _ ltac:(vm_compute;reflexivity) deleg9) as X57038.
  pose proof (band d st H 57039 306 227 (node 57002) (node 57038) _ _ ltac:(vm_compute;reflexivity) X57002 X57038) as X57039.
  pose proof (band d st H 57004 302 511 (tap_expr 1 (event 1)) (node 57003) _ _ ltac:(vm_compute;reflexivity) event1 X57003) as X57004.
  pose proof (RobFlags.bit_at d st H (event 6) ltac:(vm_compute;repeat constructor;discriminate)) as event6.
  pose proof (RobFlags.bit_at d st H (deleg 12) ltac:(vm_compute;repeat constructor;discriminate)) as deleg12.
  pose proof (inv d st H 57036 8 922 (tap_expr 1 (deleg 12)) _ ltac:(vm_compute;reflexivity) deleg12) as X57036.
  pose proof (band d st H 57037 302 516 (tap_expr 1 (event 6)) (node 57036) _ _ ltac:(vm_compute;reflexivity) event6 X57036) as X57037.
  pose proof (RobFlags.bit_at d st H (event 5) ltac:(vm_compute;repeat constructor;discriminate)) as event5.
  pose proof (RobFlags.bit_at d st H (deleg 13) ltac:(vm_compute;repeat constructor;discriminate)) as deleg13.
  pose proof (inv d st H 57034 8 921 (tap_expr 1 (deleg 13)) _ ltac:(vm_compute;reflexivity) deleg13) as X57034.
  pose proof (band d st H 57035 302 515 (tap_expr 1 (event 5)) (node 57034) _ _ ltac:(vm_compute;reflexivity) event5 X57034) as X57035.
  pose proof (RobFlags.bit_at d st H (event 4) ltac:(vm_compute;repeat constructor;discriminate)) as event4.
  pose proof (RobFlags.bit_at d st H (deleg 15) ltac:(vm_compute;repeat constructor;discriminate)) as deleg15.
  pose proof (inv d st H 57032 8 920 (tap_expr 1 (deleg 15)) _ ltac:(vm_compute;reflexivity) deleg15) as X57032.
  pose proof (band d st H 57033 302 514 (tap_expr 1 (event 4)) (node 57032) _ _ ltac:(vm_compute;reflexivity) event4 X57032) as X57033.
  pose proof (RobFlags.bit_at d st H (event 7) ltac:(vm_compute;repeat constructor;discriminate)) as event7.
  pose proof (RobFlags.bit_at d st H (event 11) ltac:(vm_compute;repeat constructor;discriminate)) as event11.
  pose proof (inv d st H 57030 94 706 (node 57006) _ ltac:(vm_compute;reflexivity) X57006) as X57030.
  pose proof (band d st H 57031 302 513 (tap_expr 1 (event 11)) (node 57030) _ _ ltac:(vm_compute;reflexivity) event11 X57030) as X57031.
  pose proof (band d st H 57042 306 229 (node 57004) (node 57041) _ _ ltac:(vm_compute;reflexivity) X57004 X57041) as X57042.
  pose proof (gate_or d st H 57043 309 17 56992 57042 _ _ ltac:(vm_compute;reflexivity) X56992 X57042) as X57043.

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
Lemma supervisor_value : ev d st CauseRequest.supervisor_expr =
 value 9 (supervisor (word st 89888) (word st 235492) (mode st)).
Proof.
  destruct pending as (A&B&C&D&E&F).
  pose proof (tap_bit _ _ H 56977 104 629 ltac:(vm_compute;auto)) as X56977.
  pose proof (tap_bit _ _ H 56986 104 630 ltac:(vm_compute;auto)) as X56986.
  pose proof (tap_bit _ _ H 56994 104 631 ltac:(vm_compute;auto)) as X56994.
  rewrite D in X56977. rewrite E in X56986. rewrite F in X56994.
  destruct (modes _ _ H) as [X56999 [X57001 X57003]].
  pose proof breakpoint as X57006.
  pose proof (RobFlags.bit_at d st H (event 1) ltac:(vm_compute;repeat constructor;discriminate)) as event1.
  pose proof (band d st H 57000 302 509 (tap_expr 1 (event 1)) (node 56999) _ _ ltac:(vm_compute;reflexivity) event1 X56999) as X57000.
  pose proof (RobFlags.bit_at d st H (deleg 8) ltac:(vm_compute;repeat constructor;discriminate)) as deleg8.
  pose proof (band d st H 57002 302 510 (tap_expr 1 (event 1)) (node 57001) _ _ ltac:(vm_compute;reflexivity) event1 X57001) as X57002.
  pose proof (RobFlags.bit_at d st H (deleg 9) ltac:(vm_compute;repeat constructor;discriminate)) as deleg9.
  pose proof (RobFlags.bit_at d st H (event 6) ltac:(vm_compute;repeat constructor;discriminate)) as event6.
  pose proof (RobFlags.bit_at d st H (deleg 12) ltac:(vm_compute;repeat constructor;discriminate)) as deleg12.
  pose proof (RobFlags.bit_at d st H (event 5) ltac:(vm_compute;repeat constructor;discriminate)) as event5.
  pose proof (RobFlags.bit_at d st H (deleg 13) ltac:(vm_compute;repeat constructor;discriminate)) as deleg13.
  pose proof (RobFlags.bit_at d st H (event 4) ltac:(vm_compute;repeat constructor;discriminate)) as event4.
  pose proof (RobFlags.bit_at d st H (deleg 15) ltac:(vm_compute;repeat constructor;discriminate)) as deleg15.
  pose proof (RobFlags.bit_at d st H (event 7) ltac:(vm_compute;repeat constructor;discriminate)) as event7.
  pose proof (RobFlags.bit_at d st H (deleg 2) ltac:(vm_compute;repeat constructor;discriminate)) as deleg2.
  pose proof (RobFlags.bit_at d st H (event 11) ltac:(vm_compute;repeat constructor;discriminate)) as event11.
  pose proof (band d st H 57050 306 226 (node 57000) (tap_expr 1 (deleg 8)) _ _ ltac:(vm_compute;reflexivity) X57000 deleg8) as X57050.
  pose proof (band d st H 57051 306 228 (node 57002) (tap_expr 1 (deleg 9)) _ _ ltac:(vm_compute;reflexivity) X57002 deleg9) as X57051.
  pose proof (band d st H 57049 302 521 (tap_expr 1 (event 6)) (tap_expr 1 (deleg 12)) _ _ ltac:(vm_compute;reflexivity) event6 deleg12) as X57049.
  pose proof (band d st H 57048 302 520 (tap_expr 1 (event 5)) (tap_expr 1 (deleg 13)) _ _ ltac:(vm_compute;reflexivity) event5 deleg13) as X57048.
  pose proof (band d st H 57047 302 519 (tap_expr 1 (event 4)) (tap_expr 1 (deleg 15)) _ _ ltac:(vm_compute;reflexivity) event4 deleg15) as X57047.
  pose proof (band d st H 57046 302 518 (tap_expr 1 (event 7)) (tap_expr 1 (deleg 2)) _ _ ltac:(vm_compute;reflexivity) event7 deleg2) as X57046.
  pose proof (band d st H 57044 302 517 (tap_expr 1 (event 11)) (node 57006) _ _ ltac:(vm_compute;reflexivity) event11 X57006) as X57044.
  pose proof (gate_or d st H 57052 309 16 56994 57051 _ _ ltac:(vm_compute;reflexivity) X56994 X57051) as X57052.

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
End Circuit.
Definition select x m mask :=
 if ModeNextDut.machine x mask m then CauseRows.machine (CauseMux.first 10 (machine x mask m))
 else CauseRows.supervisor (CauseMux.first 9 (supervisor x mask m)).
Lemma table x m mask:
 In x [2;16;32;64;128;2048] -> (x=2->m<>2) -> 0<=m<4 ->
 select x m mask=code x m mask.
Proof.
 intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]] K M;
 unfold select,machine,supervisor,ModeNextDut.machine,code,ModeNextTrap.code;cbn zeta.
 - assert (m=0 \/ m=1 \/ m=3) as [->|[->| ->]] by lia.
   + destruct (TrapCases.fired mask 8);reflexivity.
   + destruct (TrapCases.fired mask 9);reflexivity.
   + destruct (TrapCases.fired mask 8);reflexivity.
 - destruct (TrapCases.fired mask 15);reflexivity.
 - destruct (TrapCases.fired mask 13);reflexivity.
 - destruct (TrapCases.fired mask 12);reflexivity.
 - destruct (TrapCases.fired mask 2);reflexivity.
 - destruct (TrapCases.fired mask 3),(m =? 3);reflexivity.
Qed.
Theorem result d st : observed d st -> IrqWinner.open_window st -> CsrIrq.taken st=false ->
 CsrIrq.synchronous st=true -> TrapAgreement.mismatch st=false ->
 IrqVector.code st=code (word st 89888) (mode st) (word st 235492).
Proof.
 intros H W I S N. destruct (ModeNextTrap.possible d st H I S N) as [K J].
 assert (B:0<=mode st<4) by exact (proj1 (PhysicalPc.get d st H 235493 2 848 852 ltac:(vm_compute;auto))).
 rewrite <- (table _ _ _ K J B). unfold IrqVector.code,select.
 rewrite (ModeNextDut.route d st H I),(CauseRows.machine_row d st H),(CauseRows.supervisor_row d st H).
 rewrite (CauseMux.arb d st H 10 57053 57054 57055 315 310 322 708 325 165 CauseRequest.machine_expr _
    ltac:(right;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) (machine_value d st H W I)).
 rewrite (CauseMux.arb d st H 9 57076 57077 57078 315 309 322 707 325 164 CauseRequest.supervisor_expr _
    ltac:(left;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) (supervisor_value d st H W I)).
 reflexivity.
Qed.
End PipelineTrapCause.
