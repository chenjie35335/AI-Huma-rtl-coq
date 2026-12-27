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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutReadRoute HumaDutReadTree HumaDutArbBus.
Import LoadLogic.
From Huma Require Import HumaDutWalkNextBare HumaDutWalkNextBareIdle HumaDutStqWrite
  HumaDutPrfEdge HumaDutWalkNextBareMissMux HumaDutWalkNextBareMissStep HumaDutWalkNextBareMissTrace.
Import ArbBus StqWrite WalkMissMux.
From Huma Require Import HumaDutWalkNextBarePhase HumaDutWalkNextBareStop.
Import WalkPhase.
Module WalkActive.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma launch : active (ctrl st) -> flag st 158920=true ->
  flag st 261672=true /\ flag st 160114=true /\ flag st 158921=false.
Proof.
  intros S I. pose proof (WalkStop.entry _ _ H S I) as T.
  pose proof (tap_bit _ _ H 261672 866 1109 ltac:(vm_compute;auto)) as X261672.
  pose proof (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto)) as X160114.
  pose proof (tap_bit _ _ H 160119 453 18 ltac:(vm_compute;auto)) as X160119.
  pose proof (CsrIrq.land _ _ H 160120 455 305 160114 160119 _ _ ltac:(vm_compute;reflexivity) X160114 X160119) as X160120.
  pose proof (CsrIrq.land _ _ H 158855 457 162 261672 160120 _ _ ltac:(vm_compute;reflexivity) X261672 X160120) as X158855.
  pose proof (tap_bit _ _ H 160122 453 19 ltac:(vm_compute;auto)) as X160122.
  pose proof (WalkIdle.inv _ _ H 158874 455 306 160122 _ ltac:(vm_compute;reflexivity) X160122) as X158874.
  pose proof (CsrIrq.land _ _ H 158858 461 4 158855 158874 _ _ ltac:(vm_compute;reflexivity) X158855 X158874) as X158858.
  pose proof (tap_bit _ _ H 159284 471 383 ltac:(vm_compute;auto)) as X159284.
  pose proof (WalkIdle.inv _ _ H 158859 473 632 159284 _ ltac:(vm_compute;reflexivity) X159284) as X158859.
  pose proof (CsrIrq.land _ _ H 158860 475 600 158858 158859 _ _ ltac:(vm_compute;reflexivity) X158858 X158859) as X158860.
  pose proof (tap_bit _ _ H 158876 110 156 ltac:(vm_compute;auto)) as X158876.
  pose proof (CsrIrq.land _ _ H 158877 480 4 158860 158876 _ _ ltac:(vm_compute;reflexivity) X158860 X158876) as X158877.
  pose proof (tap_bit _ _ H 158920 14 166 ltac:(vm_compute;auto)) as X158920.
  pose proof (WalkIdle.inv _ _ H 158869 14 134 261672 _ ltac:(vm_compute;reflexivity) X261672) as X158869.
  pose proof (CsrIrq.lor _ _ H 158870 473 633 160122 159284 _ _ ltac:(vm_compute;reflexivity) X160122 X159284) as X158870.
  pose proof (CsrIrq.land _ _ H 158871 475 602 160120 158870 _ _ ltac:(vm_compute;reflexivity) X160120 X158870) as X158871.
  pose proof (CsrIrq.lor _ _ H 158872 480 9 158869 158871 _ _ ltac:(vm_compute;reflexivity) X158869 X158871) as X158872.
  pose proof (tap_bit _ _ H 330796 190 127 ltac:(vm_compute;auto)) as X330796.
  pose proof (ReadTree.select_bit _ _ H 158921 482 384 158920 (node 158872) (node 330796) _ _ _ ltac:(vm_compute;reflexivity) X158920 (ReadTree.good_bit _ _ _ _ X158872) (ReadTree.good_bit _ _ _ _ X330796)) as X158921.

  rewrite (ReadRoute.bit_value _ _ _ _ X158877) in T.
  repeat rewrite andb_true_iff in T. repeat rewrite negb_true_iff in T.
  destruct T as [[[[R [Y U]] F] M] _].
  rewrite (ReadRoute.bit_value _ _ _ _ X158921),I,R,Y,U,F,M. auto.
Qed.
Lemma reply : flag st 159120=true -> flag st 158920=false -> active (phase st).
Proof.
  intros V I. split.
  - rewrite (WalkStop.idle _ _ H) in I. now apply Z.eqb_neq.
  - intro K.
  pose proof (tap_bit _ _ H 177162 96 134 ltac:(vm_compute;auto)) as X177162.
  pose proof (tap_bit _ _ H 158920 14 166 ltac:(vm_compute;auto)) as X158920.
  pose proof (tap_bit _ _ H 158857 475 601 ltac:(vm_compute;auto)) as X158857.
  pose proof (WalkStop.eq _ _ H 330677 14 174 1 ltac:(lia) ltac:(vm_compute;reflexivity)) as X330677.
  pose proof (tap_bit _ _ H 158878 58 28 ltac:(vm_compute;auto)) as X158878.
  pose proof (CsrIrq.land _ _ H 158879 96 164 330677 158878 _ _ ltac:(vm_compute;reflexivity) X330677 X158878) as X158879.
  pose proof (tap_bit _ _ H 158796 122 263 ltac:(vm_compute;auto)) as X158796.
  pose proof (CsrIrq.land _ _ H 158880 124 343 158879 158796 _ _ ltac:(vm_compute;reflexivity) X158879 X158796) as X158880.
  pose proof (WalkStop.eq _ _ H 330678 14 175 2 ltac:(lia) ltac:(vm_compute;reflexivity)) as X330678.
  pose proof (CsrIrq.land _ _ H 158881 124 344 330678 158796 _ _ ltac:(vm_compute;reflexivity) X330678 X158796) as X158881.
  pose proof (CsrIrq.lor _ _ H 158882 129 871 158880 158881 _ _ ltac:(vm_compute;reflexivity) X158880 X158881) as X158882.
  pose proof (tap_bit _ _ H 330942 160 445 ltac:(vm_compute;auto)) as X330942.
  pose proof (CsrIrq.land _ _ H 158885 161 496 158882 330942 _ _ ltac:(vm_compute;reflexivity) X158882 X330942) as X158885.
  pose proof (WalkStop.eq _ _ H 330681 14 176 3 ltac:(lia) ltac:(vm_compute;reflexivity)) as X330681.
  pose proof (CsrIrq.land _ _ H 158886 161 497 330681 330942 _ _ ltac:(vm_compute;reflexivity) X330681 X330942) as X158886.
  pose proof (CsrIrq.lor _ _ H 158887 162 394 158885 158886 _ _ ltac:(vm_compute;reflexivity) X158885 X158886) as X158887.
  pose proof (ReadTree.select_bit _ _ H 159119 480 8 158920 (node 158857) (node 158887) _ _ _ ltac:(vm_compute;reflexivity) X158920 (ReadTree.good_bit _ _ _ _ X158857) (ReadTree.good_bit _ _ _ _ X158887)) as X159119.
  pose proof (CsrIrq.land _ _ H 159120 482 383 177162 159119 _ _ ltac:(vm_compute;reflexivity) X177162 X159119) as X159120.

    rewrite (ReadRoute.bit_value _ _ _ _ X159120),I,K in V.
    destruct (flag st 177162), (flag st 158878), (flag st 158796), (flag st 330942);discriminate.
Qed.
Lemma guard : flag st 261672=true -> flag st 158921=false ->
  flag st 158922=false /\ flag st 158929=false /\ flag st 330785=true.
Proof.
  intros R Y.
  pose proof (tap_bit _ _ H 158920 14 166 ltac:(vm_compute;auto)) as X158920.
  pose proof (tap_bit _ _ H 261672 866 1109 ltac:(vm_compute;auto)) as X261672.
  pose proof (WalkIdle.inv _ _ H 158869 14 134 261672 _ ltac:(vm_compute;reflexivity) X261672) as X158869.
  pose proof (tap_bit _ _ H 160230 356 419 ltac:(vm_compute;auto)) as X160230.
  pose proof (CsrIrq.land _ _ H 158853 357 415 158869 160230 _ _ ltac:(vm_compute;reflexivity) X158869 X160230) as X158853.
  pose proof (tap_bit _ _ H 160120 455 305 ltac:(vm_compute;auto)) as X160120.
  pose proof (CsrIrq.land _ _ H 158854 457 161 158853 160120 _ _ ltac:(vm_compute;reflexivity) X158853 X160120) as X158854.
  pose proof (tap_bit _ _ H 158857 475 601 ltac:(vm_compute;auto)) as X158857.
  pose proof (CsrIrq.land _ _ H 158873 480 7 158854 158857 _ _ ltac:(vm_compute;reflexivity) X158854 X158857) as X158873.
  pose proof (CsrIrq.land _ _ H 158922 482 382 158920 158873 _ _ ltac:(vm_compute;reflexivity) X158920 X158873) as X158922.
  pose proof (tap_bit _ _ H 158921 482 384 ltac:(vm_compute;auto)) as X158921.
  pose proof (CsrIrq.land _ _ H 158928 483 730 160230 158921 _ _ ltac:(vm_compute;reflexivity) X160230 X158921) as X158928.
  pose proof (tap_bit _ _ H 158927 96 175 ltac:(vm_compute;auto)) as X158927.
  pose proof (CsrIrq.land _ _ H 158929 485 37 158928 158927 _ _ ltac:(vm_compute;reflexivity) X158928 X158927) as X158929.

  split.
  - rewrite (ReadRoute.bit_value _ _ _ _ X158922),R. destruct (flag st 158920);reflexivity.
  - split.
    + rewrite (ReadRoute.bit_value _ _ _ _ X158929),Y,andb_false_r. reflexivity.
    + rewrite R in X261672. rewrite Y in X158921.
      assert (A0 : good d st 1 (RV.lit 1 0) (Z.b2z false)) by (split;[cbn;lia|reflexivity]).
      exact (ReadRoute.bit_value d st _ _ (ReadTree.select_bit _ _ H 330785 483 731 158921 (RV.lit 1 0) (node 261672)
        false false true ltac:(vm_compute;reflexivity) X158921 A0 (ReadTree.good_bit _ _ _ _ X261672))).
Qed.
Local Notation B := (PhysicalGuard.read d st).
Hypothesis U:routed d st.
Lemma skip k p n a f q r x : input_at f q r ->
  row_at cells p n = Some (assignment k 1 (VExprCond (node a) (node f) (node x))) ->
  B a false -> B x true -> B k true.
Proof.
  intros I D A X. destruct (U _ _ _ I) as [u V].
  apply (compute _ _ H _ _ _ _ _ _ D).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in A,X. unfold rd in V.
  rewrite V,A,X. reflexivity.
Qed.
Lemma keep : flag st 261672=true -> flag st 158921=false -> flag st 330792=true.
Proof.
  intros R Y. destruct (guard R Y) as (F & G & X).
  pose proof (tap_bit _ _ H 158922 482 382 ltac:(vm_compute;auto)) as A. rewrite F in A.
  pose proof (tap_bit _ _ H 158929 485 37 ltac:(vm_compute;auto)) as P. rewrite G in P.
  pose proof (tap_bit _ _ H 330785 483 731 ltac:(vm_compute;auto)) as Q. rewrite X in Q.
  assert (A0 : good d st 1 (RV.lit 1 0) (Z.b2z false)) by (split;[cbn;lia|reflexivity]).
  assert (A1 : good d st 1 (RV.lit 1 1) (Z.b2z true)) by (split;[cbn;lia|reflexivity]).
  pose proof (skip 330786 486 758 158929 381857 8%nat 1261%nat 330785 ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) P Q) as D.
  pose proof (skip 330787 492 246 158922 381858 8%nat 1262%nat 330786 ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) A D) as E.
  pose proof (ReadTree.select_bit _ _ H 330788 500 361 158929 (RV.lit 1 1) (node 330787)
    false true true ltac:(vm_compute;reflexivity) P A1 (ReadTree.good_bit _ _ _ _ E)) as J.
  pose proof (skip 330790 501 455 158922 381859 8%nat 1263%nat 330788 ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) A J) as K.
  exact (ReadRoute.bit_value d st _ _ (ReadTree.select_bit _ _ H 330792 502 130 158922 (RV.lit 1 0) (node 330790)
    false false true ltac:(vm_compute;reflexivity) A A0 (ReadTree.good_bit _ _ _ _ K))).
Qed.
End Run.
End WalkActive.
