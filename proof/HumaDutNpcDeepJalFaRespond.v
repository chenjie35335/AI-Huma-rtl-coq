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
From Huma Require Import HumaDutWalkNextBarePhase HumaDutWalkNextBareStop HumaDutWalkNextBareActive.
Import WalkPhase.
From Huma Require Import HumaDutRobDoneGrant HumaDutStq HumaDutWalkNextBareLive HumaDutFaCount HumaDutFaFlow HumaDutIqCount HumaDutPtabCount HumaDutMatchDecodeBus.
From Huma Require Import HumaDutCacheLatch HumaDutCacheReply HumaDutCacheCount.
Import MatchDecodeBus.
Module NpcDeepJalFaRespond.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis K:flag st 158782=false.
Lemma push : flag st 159120=true -> IqCount.push st=true.
Proof.
 pose proof (CsrIrq.lor _ _ H 158782 57 319 158743 260320 _ _ ltac:(vm_compute;reflexivity)
   (PtabCount.clearing _ _ H) (tap_bit _ _ H 260320 865 1261 ltac:(vm_compute;auto))) as C.
 pose proof K as E. rewrite (ReadRoute.bit_value _ _ _ _ C),orb_false_iff in E.
 destruct E as [E _]. unfold PtabCount.clear in E.
 pose proof (tap_bit _ _ H 158743 14 108 ltac:(vm_compute;auto)) as X158743.
 pose proof (RobGrant.logical_not _ _ H 160394 57 322 158743 _ ltac:(vm_compute;reflexivity) X158743) as X160394.
 pose proof (tap_bit _ _ H 159120 482 383 ltac:(vm_compute;auto)) as X159120.
 pose proof (CsrIrq.land _ _ H 160395 483 729 159120 160394 _ _ ltac:(vm_compute;reflexivity) X159120 X160394) as X160395.
 unfold IqCount.push. intro V. rewrite (ReadRoute.bit_value _ _ _ _ X160395),V,E. reflexivity.
Qed.
Lemma idle : flag st 158920=true -> IqCount.push st=false ->
 (flag st 261672=true -> flag st 158921=false) /\
 (flag st 261672=false -> flag st 158921=true /\ flag st 158922=false).
Proof.
 pose proof (tap_bit _ _ H 261672 866 1109 ltac:(vm_compute;auto)) as X261672.
 pose proof (RobGrant.logical_not _ _ H 158869 14 134 261672 _ ltac:(vm_compute;reflexivity) X261672) as X158869.
 pose proof (tap_bit _ _ H 160230 356 419 ltac:(vm_compute;auto)) as X160230.
 pose proof (CsrIrq.land _ _ H 158853 357 415 158869 160230 _ _ ltac:(vm_compute;reflexivity) X158869 X160230) as X158853.
 pose proof (tap_bit _ _ H 160120 455 305 ltac:(vm_compute;auto)) as X160120.
 pose proof (CsrIrq.land _ _ H 158854 457 161 158853 160120 _ _ ltac:(vm_compute;reflexivity) X158853 X160120) as X158854.
 pose proof (CsrIrq.land _ _ H 158855 457 162 261672 160120 _ _ ltac:(vm_compute;reflexivity) X261672 X160120) as X158855.
 pose proof (CsrIrq.lor _ _ H 158856 461 3 158854 158855 _ _ ltac:(vm_compute;reflexivity) X158854 X158855) as X158856.
 pose proof (tap_bit _ _ H 158870 473 633 ltac:(vm_compute;auto)) as X158870.
 pose proof (CsrIrq.land _ _ H 158857 475 601 158856 158870 _ _ ltac:(vm_compute;reflexivity) X158856 X158870) as X158857.
 pose proof (CsrIrq.land _ _ H 158871 475 602 160120 158870 _ _ ltac:(vm_compute;reflexivity) X160120 X158870) as X158871.
 pose proof (CsrIrq.lor _ _ H 158872 480 9 158869 158871 _ _ ltac:(vm_compute;reflexivity) X158869 X158871) as X158872.
 pose proof (tap_bit _ _ H 158887 162 394 ltac:(vm_compute;auto)) as X158887.
 pose proof (tap_bit _ _ H 158920 14 166 ltac:(vm_compute;auto)) as X158920.
 pose proof (ReadTree.select_bit _ _ H 159119 480 8 158920 (node 158857) (node 158887) _ _ _ ltac:(vm_compute;reflexivity) X158920 (ReadTree.good_bit _ _ _ _ X158857) (ReadTree.good_bit _ _ _ _ X158887)) as X159119.
 pose proof (WalkIdle.inv _ _ H 177162 96 134 158782 _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 158782 57 319 ltac:(vm_compute;auto))) as X177162.
 pose proof (CsrIrq.land _ _ H 159120 482 383 177162 159119 _ _ ltac:(vm_compute;reflexivity) X177162 X159119) as X159120.
 pose proof (tap_bit _ _ H 330796 190 127 ltac:(vm_compute;auto)) as X330796.
 pose proof (ReadTree.select_bit _ _ H 158921 482 384 158920 (node 158872) (node 330796) _ _ _ ltac:(vm_compute;reflexivity) X158920 (ReadTree.good_bit _ _ _ _ X158872) (ReadTree.good_bit _ _ _ _ X330796)) as X158921.
 pose proof (CsrIrq.land _ _ H 158873 480 7 158854 158857 _ _ ltac:(vm_compute;reflexivity) X158854 X158857) as X158873.
 pose proof (CsrIrq.land _ _ H 158922 482 382 158920 158873 _ _ ltac:(vm_compute;reflexivity) X158920 X158873) as X158922.
 intros I T.
 assert (V:flag st 159120=false) by (destruct (flag _ 159120) eqn:V;[rewrite (push V) in T;discriminate|auto]).
 rewrite (ReadRoute.bit_value _ _ _ _ X159120),K,I in V.
 rewrite (ReadRoute.bit_value _ _ _ _ X158921),(ReadRoute.bit_value _ _ _ _ X158922),I.
 destruct (flag st 261672),(flag st 160230),(flag st 160120),(flag st 158870);cbn in V |- *;intuition discriminate.
Qed.
Lemma busy : flag st 158920=false -> phase st<>4 -> IqCount.push st=false -> flag st 158921=false.
Proof.
 assert (G0:good d st 1 (RV.lit 1 0) (Z.b2z false)) by (split;[cbn;lia|reflexivity]).
 assert (G1:good d st 1 (RV.lit 1 1) (Z.b2z true)) by (split;[cbn;lia|reflexivity]).
 pose proof (tap_bit _ _ H 158857 475 601 ltac:(vm_compute;auto)) as X158857.
 pose proof (tap_bit _ _ H 158887 162 394 ltac:(vm_compute;auto)) as X158887.
 pose proof (tap_bit _ _ H 158920 14 166 ltac:(vm_compute;auto)) as X158920.
 pose proof (ReadTree.select_bit _ _ H 159119 480 8 158920 (node 158857) (node 158887) _ _ _ ltac:(vm_compute;reflexivity) X158920 (ReadTree.good_bit _ _ _ _ X158857) (ReadTree.good_bit _ _ _ _ X158887)) as X159119.
 pose proof (WalkIdle.inv _ _ H 177162 96 134 158782 _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 158782 57 319 ltac:(vm_compute;auto))) as X177162.
 pose proof (CsrIrq.land _ _ H 159120 482 383 177162 159119 _ _ ltac:(vm_compute;reflexivity) X177162 X159119) as X159120.
 pose proof (ReadTree.select_bit _ _ H 330801 168 0 158887 (RV.lit 1 1) (RV.lit 1 0) _ true false ltac:(vm_compute;reflexivity) X158887 G1 G0) as X330801.
 pose proof (WalkStop.eq _ _ H 330682 14 177 4 ltac:(lia) ltac:(vm_compute;reflexivity)) as X330682.
 pose proof (ReadTree.select_bit _ _ H 330796 190 127 330682 (RV.lit 1 1) (node 330801) _ true _ ltac:(vm_compute;reflexivity) X330682 G1 (ReadTree.good_bit _ _ _ _ X330801)) as X330796.
 pose proof (tap_bit _ _ H 158872 480 9 ltac:(vm_compute;auto)) as X158872.
 pose proof (ReadTree.select_bit _ _ H 158921 482 384 158920 (node 158872) (node 330796) _ _ _ ltac:(vm_compute;reflexivity) X158920 (ReadTree.good_bit _ _ _ _ X158872) (ReadTree.good_bit _ _ _ _ X330796)) as X158921.
 intros I A T. apply Z.eqb_neq in A.
 assert (V:flag st 159120=false) by (destruct (flag _ 159120) eqn:V;[rewrite (push V) in T;discriminate|auto]).
 rewrite (ReadRoute.bit_value _ _ _ _ X159120),K,I in V.
 change (flag st 158887=false) in V.
 rewrite (ReadRoute.bit_value _ _ _ _ X158921),I,A,V. reflexivity.
Qed.
End Net.
End NpcDeepJalFaRespond.
