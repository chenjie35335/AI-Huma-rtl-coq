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
Module NpcDeepJalFaAccept.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis U:routed d st.
Lemma free : FaCount.take st=true -> flag st 261663=false.
Proof.
 pose proof (tap_bit _ _ H 261672 866 1109 ltac:(vm_compute;auto)) as X261672.
 pose proof (RobGrant.logical_not _ _ H 159128 14 136 261672 _ ltac:(vm_compute;reflexivity) X261672) as X159128.
 pose proof (tap_bit _ _ H 159127 96 183 ltac:(vm_compute;auto)) as X159127.
 pose proof (CsrIrq.land _ _ H 159129 105 667 159127 159128 _ _ ltac:(vm_compute;reflexivity) X159127 X159128) as X159129.
 pose proof (WalkIdle.inv _ _ H 159130 14 116 261663 _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 261663 866 1100 ltac:(vm_compute;auto))) as X159130.
 pose proof (CsrIrq.land _ _ H 159131 110 165 159129 159130 _ _ ltac:(vm_compute;reflexivity) X159129 X159130) as X159131.
 pose proof (tap_bit _ _ H 158920 14 166 ltac:(vm_compute;auto)) as X158920.
 pose proof (CsrIrq.land _ _ H 159132 115 263 159131 158920 _ _ ltac:(vm_compute;reflexivity) X159131 X158920) as X159132.
 pose proof (RobGrant.logical_not _ _ H 158746 58 1 160222 _ ltac:(vm_compute;reflexivity) (tap_bit _ _ H 160222 14 110 ltac:(vm_compute;auto))) as X158746.
 pose proof (CsrIrq.land _ _ H 158747 119 287 159132 158746 _ _ ltac:(vm_compute;reflexivity) X159132 X158746) as X158747.
 pose proof (tap_bit _ _ H 158743 14 108 ltac:(vm_compute;auto)) as X158743.
 pose proof (RobGrant.logical_not _ _ H 158765 57 318 158743 _ ltac:(vm_compute;reflexivity) X158743) as X158765.
 pose proof (CsrIrq.land _ _ H 158748 122 275 158747 158765 _ _ ltac:(vm_compute;reflexivity) X158747 X158765) as X158748.
 pose proof (tap_bit _ _ H 168218 335 492 ltac:(vm_compute;auto)) as X168218.
 pose proof (tap_bit _ _ H 158749 343 684 ltac:(vm_compute;auto)) as X158749.
 pose proof (CsrIrq.land _ _ H 158750 346 743 168218 158749 _ _ ltac:(vm_compute;reflexivity) X168218 X158749) as X158750.
 pose proof (RobGrant.logical_not _ _ H 158751 348 794 158750 _ ltac:(vm_compute;reflexivity) X158750) as X158751.
 pose proof (CsrIrq.land _ _ H 158752 352 462 158748 158751 _ _ ltac:(vm_compute;reflexivity) X158748 X158751) as X158752.
 pose proof (RobGrant.logical_not _ _ H 172945 57 326 158743 _ ltac:(vm_compute;reflexivity) X158743) as X172945.
 pose proof (CsrIrq.land _ _ H 160229 355 588 158752 172945 _ _ ltac:(vm_compute;reflexivity) X158752 X172945) as X160229.
 pose proof (RobGrant.logical_not _ _ H 160233 58 2 160222 _ ltac:(vm_compute;reflexivity) (tap_bit _ _ H 160222 14 110 ltac:(vm_compute;auto))) as X160233.
 pose proof (CsrIrq.land _ _ H 160230 356 419 160229 160233 _ _ ltac:(vm_compute;reflexivity) X160229 X160233) as X160230.
 unfold FaCount.take. rewrite (ReadRoute.bit_value _ _ _ _ X160230),!andb_true_iff,!negb_true_iff. tauto.
Qed.
Lemma accept : FaCount.take st=true -> flag st 158921=true -> flag st 158922=false -> flag st 330792=true.
Proof.
 intros T Y X. destruct (proj2 (FaFlow.pop _ _ H T)) as [B I].
 pose proof (free T) as F. rewrite (WalkStop.idle _ _ H) in I. apply Z.eqb_eq in I.
 assert (Idle:PhysicalGuard.read d st 158924 true).
 { apply (compute _ _ H 158924 1 14 167 (VExprUniOp VUniNot (node 261673)) _ ltac:(vm_compute;reflexivity)).
   destruct (PhysicalPc.get _ _ H 261673 3 866 1110 ltac:(vm_compute;auto)) as [_ J].
   unfold phase in I. unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in J. rewrite J,I. reflexivity. }
 assert (G0:good d st 1 (RV.lit 1 0) (Z.b2z false)) by (split;[cbn;lia|reflexivity]).
 assert (G1:good d st 1 (RV.lit 1 1) (Z.b2z true)) by (split;[cbn;lia|reflexivity]).
 pose proof (tap_bit _ _ H 158922 482 382 ltac:(vm_compute;auto)) as A.
 rewrite X in A.
 pose proof (WalkIdle.inv _ _ H 158926 14 114 261663 _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 261663 866 1100 ltac:(vm_compute;auto))) as Z.
 pose proof (WalkIdle.inv _ _ H 158923 14 135 261672 _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 261672 866 1109 ltac:(vm_compute;auto))) as W.
 pose proof (CsrIrq.land _ _ H 158925 58 50 158923 158924 _ _ ltac:(vm_compute;reflexivity) W Idle) as J.
 pose proof (CsrIrq.land _ _ H 158927 96 175 158925 158926 _ _ ltac:(vm_compute;reflexivity) J Z) as X158927.
 pose proof (tap_bit _ _ H 160230 356 419 ltac:(vm_compute;auto)) as X160230.
 pose proof (tap_bit _ _ H 158921 482 384 ltac:(vm_compute;auto)) as X158921.
 pose proof (CsrIrq.land _ _ H 158928 483 730 160230 158921 _ _ ltac:(vm_compute;reflexivity) X160230 X158921) as X158928.
 pose proof (CsrIrq.land _ _ H 158929 485 37 158928 158927 _ _ ltac:(vm_compute;reflexivity) X158928 X158927) as X158929.
 unfold FaCount.take in T. rewrite T,Y,F,B in X158929.
 pose proof (tap_bit _ _ H 330787 492 246 ltac:(vm_compute;auto)) as E.
 pose proof (ReadTree.select_bit _ _ H 330788 500 361 158929 (RV.lit 1 1) (node 330787)
    true true _ ltac:(vm_compute;reflexivity) X158929 G1 (ReadTree.good_bit _ _ _ _ E)) as R.
 pose proof (CacheLatch.skip _ _ H U 330790 501 455 158922 381859 8%nat 1263%nat 330788 _ ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) A R) as K.
 exact (ReadRoute.bit_value _ _ _ _ (ReadTree.select_bit _ _ H 330792 502 130 158922 (RV.lit 1 0) (node 330790)
    false false _ ltac:(vm_compute;reflexivity) A G0 (ReadTree.good_bit _ _ _ _ K))).
Qed.
End Net.
End NpcDeepJalFaAccept.
