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
From Huma Require Import HumaDutStq HumaDutWalkNextBareLive HumaDutFaCount HumaDutFaFlow HumaDutIqCount HumaDutPtabCount HumaDutMatchDecodeBus.
Module CacheLatch.
Section Edge.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis U:routed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma skip k p n a f q r x z : input_at f q r ->
  row_at cells p n = Some (assignment k 1 (VExprCond (node a) (node f) (node x))) ->
  B a false -> B x z -> B k z.
Proof.
  intros I D A X. destruct (U _ _ _ I) as [u V].
  apply (compute _ _ H _ _ _ _ _ _ D).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in A,X. unfold rd in V.
  rewrite V,A,X. destruct z;reflexivity.
Qed.
Lemma slot : flag st 330792=true ->
 flag st 158922=false /\ (FaCount.take st=true \/ (flag st 158921=false /\ flag st 261672=true)).
Proof.
 assert (G0:good d st 1 (RV.lit 1 0) (Z.b2z false)) by (split;[cbn;lia|reflexivity]).
 assert (G1:good d st 1 (RV.lit 1 1) (Z.b2z true)) by (split;[cbn;lia|reflexivity]).
 pose proof (tap_bit _ _ H 158922 482 382 ltac:(vm_compute;auto)) as A.
 pose proof (tap_bit _ _ H 158929 485 37 ltac:(vm_compute;auto)) as P.
 assert (F:flag st 330792=(if flag st 158922 then false else flag st 330790)).
 { exact (ReadRoute.bit_value _ _ _ _ (ReadTree.select_bit _ _ H 330792 502 130 158922 (RV.lit 1 0) (node 330790)
    _ false _ ltac:(vm_compute;reflexivity) A G0 (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 330790 501 455 ltac:(vm_compute;auto))))). }
 rewrite F. destruct (flag st 158922);[discriminate|]. intro X. split;[reflexivity|].
 destruct (FaCount.take st) eqn:T;[now left|right].
 pose proof (tap_bit _ _ H 160230 356 419 ltac:(vm_compute;auto)) as X160230.
 pose proof (tap_bit _ _ H 158921 482 384 ltac:(vm_compute;auto)) as X158921.
 pose proof (CsrIrq.land _ _ H 158928 483 730 160230 158921 _ _ ltac:(vm_compute;reflexivity) X160230 X158921) as X158928.
 pose proof (tap_bit _ _ H 158927 96 175 ltac:(vm_compute;auto)) as X158927.
 pose proof (CsrIrq.land _ _ H 158929 485 37 158928 158927 _ _ ltac:(vm_compute;reflexivity) X158928 X158927) as X158929.
 pose proof (tap_bit _ _ H 261672 866 1109 ltac:(vm_compute;auto)) as X261672.
 pose proof (ReadTree.select_bit _ _ H 330785 483 731 158921 (RV.lit 1 0) (node 261672) _ false _ ltac:(vm_compute;reflexivity) X158921 G0 (ReadTree.good_bit _ _ _ _ X261672)) as X330785.
 unfold FaCount.take in T.
 assert (Y:flag st 158929=false) by (rewrite (ReadRoute.bit_value _ _ _ _ X158929),T;reflexivity).
 rewrite Y in P.
 pose proof (skip 330786 486 758 158929 381857 8%nat 1261%nat 330785 _ ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) P X330785) as D.
 pose proof (skip 330787 492 246 158922 381858 8%nat 1262%nat 330786 _ ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) A D) as E.
 pose proof (ReadTree.select_bit _ _ H 330788 500 361 158929 (RV.lit 1 1) (node 330787)
    false true _ ltac:(vm_compute;reflexivity) P G1 (ReadTree.good_bit _ _ _ _ E)) as J.
 pose proof (skip 330790 501 455 158922 381859 8%nat 1263%nat 330788 _ ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) A J) as K.
 rewrite (ReadRoute.bit_value _ _ _ _ K) in X. destruct (flag st 158921);[discriminate|auto].
Qed.
Lemma update : cut (word st 159068) 104 1=
 if flag st 158767 then 0 else if flag st 158782 then 0 else word st 330792.
Proof.
 pose proof (pack_mux _ _ H 159068 543 771 158767 _ _ _ checked159068 eq_refl eq_refl
    (tap_bit _ _ H 158767 361 13 ltac:(vm_compute;auto))) as A.
 pose proof (pack_mux _ _ H 159067 504 366 158782 _ _ _ checked159067 eq_refl eq_refl
    (tap_bit _ _ H 158782 57 319 ltac:(vm_compute;auto))) as C.
 rewrite A. destruct (flag st 158767).
 - exact (slice _ _ yes159068 104 1 None H (proj1 checked159068) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
 - change (val st no159068) with (word st 159067). rewrite C. destruct (flag st 158782).
   + exact (slice _ _ yes159067 104 1 None H (proj1 checked159067) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
   + exact (slice _ _ no159067 104 1 (Some (Tap 330792 1 None 502 130))
       H (proj1 (proj2 checked159067)) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
Qed.
End Edge.
End CacheLatch.
