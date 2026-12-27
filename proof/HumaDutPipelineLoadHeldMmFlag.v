From Huma Require Import HumaDutResultCheck.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.
Module PipelineLoadHeldMmFlag.
Import NpcDeepLdEligible.
Definition slots:=[
(L 129976 13 456);
(L 130387 13 457);
(L 130801 13 458);
(L 131216 13 459);
(L 131604 13 460);
(L 132027 13 461);
(L 132426 13 462);
(L 132788 13 463);
(L 133182 13 464);
(L 133579 13 465);
(L 133974 13 466);
(L 134411 13 467);
(L 134844 13 468);
(L 135242 13 469);
(L 135624 13 470);
(L 136027 13 471);
(L 136411 13 472);
(L 136847 13 473);
(L 137282 13 474);
(L 137688 13 475);
(L 138068 13 476);
(L 138467 13 477);
(L 138853 13 478);
(L 139288 13 479);
(L 139723 13 480);
(L 140123 13 481);
(L 140512 13 482);
(L 140909 13 483);
(L 141291 13 484);
(L 141722 13 485);
(L 142159 13 486);
(L 142565 13 487);
(L 142955 13 488);
(L 143355 13 489);
(L 143744 13 490);
(L 144157 13 491);
(L 144594 13 492);
(L 145010 13 493);
(L 145404 13 494);
(L 145798 13 495);
(L 146193 13 496);
(L 146593 13 497);
(L 147031 13 498);
(L 147461 13 499);
(L 147856 13 500);
(L 148242 13 501);
(L 148644 13 502);
(L 149028 13 503);
(L 149464 13 504);
(L 149899 13 505);
(L 150305 13 506);
(L 150683 13 507);
(L 151084 13 508);
(L 151469 13 509);
(L 151905 13 510);
(L 152343 13 511);
(L 152745 13 512);
(L 153141 13 513);
(L 153541 13 514);
(L 153937 13 515);
(L 154344 13 516);
(L 154749 13 517);
(L 155152 13 518);
(L 155608 13 519)].
Definition ps:=[11; 13; 42; 95; 857; 871]%nat.
Definition table:=map (fun n=>existsb (Nat.eqb n) ps) (seq 0 880).
Definition entry f n:= let r:=route (Z.of_nat n) in let x:=nth n slots (go r) in
 widthb f (waits r) 1 && widthb f x 1 && wiretest f (go r) (node 155615) (op x).
Lemma wiring:let f:=ResultCheck.cache table in
 forallb (entry f) (seq 0 64) && widthb f (L 249032 857 965) 1 && widthb f (L 249033 857 966) 1 &&
 widthb f (L 268369 871 1106) 1 &&
 wiretest f (L 155615 42 372) (node 94075) (op (L 249032 857 965)) &&
 wiretest f (L 94075 11 230) (node 268369) (op (L 249033 857 966))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma held d st q:observed d st -> 0<=q<64 -> PipelineLoadWordMux.device st q=true ->
 flag st 268369=true.
Proof.
 intros H Q Y. destruct (flag st 268369) eqn:F;[reflexivity|].
 pose proof checked as X. cbv zeta in X. destruct (andb_prop _ _ X) as [X1 T].
 pose proof (proj1 (forallb_forall _ _) T (Z.to_nat q) ltac:(apply in_seq;lia)) as V.
 unfold check in V. rewrite Z2Nat.id in V by lia. cbv zeta in V.
 rewrite !andb_true_iff in V. destruct V as [[[[[[[[[_ _] _] _] _] G] M] _] _] _].
 pose proof wiring as W. cbv zeta in W. do 5 (apply andb_prop in W as [W ?]).
 rename W into I, H0 into E, H1 into D, H2 into C, H3 into B, H4 into A.
 pose proof (proj1 (forallb_forall _ _) I (Z.to_nat q) ltac:(apply in_seq;lia)) as J.
 unfold entry in J. rewrite Z2Nat.id in J by lia. cbv zeta in J. apply andb_prop in J as [K U]. apply andb_prop in K as [Z0 K].
 pose proof (flag_off _ _ H _ (width_ok _ _ _ C) F) as P.
 pose proof (andl _ _ H _ _ _ _ E B P) as X2.
 pose proof (andl _ _ H _ _ _ _ D A X2) as X3.
 pose proof (andl _ _ H _ _ _ _ U K X3) as X4.
 unfold test in G. pose proof (logical _ _ H _ _ _ false _ (drive_ok _ _ _ _ M) X4 (tap_bit _ _ H _ _ _ (width_ok _ _ _ Z0))) as X5.
 unfold PipelineLoadWordMux.device in Y. pose proof (off_value _ _ _ X5) as V0. rewrite V0 in Y. exact (False_ind _ (Bool.diff_false_true Y)).
Qed.
End PipelineLoadHeldMmFlag.
