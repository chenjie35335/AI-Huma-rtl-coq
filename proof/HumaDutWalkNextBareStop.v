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
From Huma Require Import HumaDutWalkNextBarePhase.
Import WalkPhase.
Module WalkStop.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma stop k p n a b q r s t u v m x y :
  located q r a 1 -> located s t b 3 -> located x y u 1 ->
  row_at cells v m = Some (assignment b 3 (VExprCond (node u) (RV.lit 3 4) (RV.lit 3 0))) ->
  row_at cells p n = Some (assignment k 3 (VExprCond (node a) (node b) (RV.lit 3 0))) ->
  ~active (word st k).
Proof.
  intros A D U R T.
  assert (Z0:good d st 3 (RV.lit 3 0) 0) by (split;[cbn;lia|reflexivity]).
  assert (Z4:good d st 3 (RV.lit 3 4) 4) by (split;[cbn;lia|reflexivity]).
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ R ltac:(lia) (tap_bit _ _ H _ _ _ U) Z4 Z0) as X.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ T ltac:(lia) (tap_bit _ _ H _ _ _ A) X Z0) as Y.
  assert (L:located p n k 3) by (unfold located;rewrite T;split;reflexivity).
  rewrite (WalkBare.measured _ _ H _ _ _ _ _ L Y).
  destruct (flag st a),(flag st u);unfold active;tauto.
Qed.
Lemma clear : active (ctrl st) ->
  flag st 158767=false /\ flag st 158782=false.
Proof.
  rewrite (branches d st H).
  destruct (flag st 158767).
  - intro E. exfalso. apply (stop 330611 525 157 330612 159056 506 91 524 239 159033 524 239 523 4
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) E).
  - destruct (flag st 158782); [|auto].
    intro E. exfalso. apply (stop 330675 131 186 330676 158993 58 56 129 880 158970 129 880 124 353
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) E).
Qed.
Lemma idle : flag st 158920 = (phase st =? 0).
Proof.
  apply (ReadRoute.bit_value d st). unfold phase.
  apply (compute _ _ H 158920 1 14 166 (VExprUniOp VUniNot (node 261673)) _ ltac:(vm_compute;reflexivity)).
  destruct (PhysicalPc.get _ _ H 261673 3 866 1110 ltac:(vm_compute;auto)) as [R X].
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in X. rewrite X.
  remember (word st 261673) as z. change (0<=z<8) in R. assert (z=0 \/ z=1 \/ z=2 \/ z=3 \/ z=4 \/ z=5 \/ z=6 \/ z=7) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]] by lia;reflexivity.
Qed.
Lemma eq k p n z : 1<=z<=4 ->
  row_at cells p n = Some (assignment k 1 (VExprBinOp VBinEq (node 261673) (RV.lit 3 z))) ->
  B k (phase st =? z).
Proof.
  intros V T. unfold phase. apply (compute _ _ H _ _ _ _ _ _ T).
  destruct (PhysicalPc.get _ _ H 261673 3 866 1110 ltac:(vm_compute;auto)) as [R X].
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in X. rewrite X.
  remember (word st 261673) as w. change (0<=w<8) in R. assert (z=1 \/ z=2 \/ z=3 \/ z=4) as [-> | [-> | [-> | ->]]] by lia;
    (assert (w=0 \/ w=1 \/ w=2 \/ w=3 \/ w=4 \/ w=5 \/ w=6 \/ w=7) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]] by lia;reflexivity).
Qed.
Lemma entry : active (ctrl st) -> flag st 158920=true -> flag st 158877=true.
Proof.
  intros A I. destruct (clear A) as [F K].
  rewrite (branches d st H),F,K,I in A.
  set (b:=Cat (Cat (Wire 3 (Tap 261673 3 None 866 1110)) (Wire 1 (Tap 261663 1 None 866 1100)))
    (Cat (Wire 4 (Tap 261662 4 None 866 1099)) (Wire 1 (Tap 261669 1 None 866 1106)))).
  assert (D:valid b) by (vm_compute;repeat constructor;discriminate).
  pose proof (evaluate _ _ b H D) as E.
  pose proof (evaluate _ _ (Cat (Wire 4 (Tap 158861 4 None 190 123)) (Zero 1)) H
    ltac:(vm_compute;repeat constructor;discriminate)) as Y.
  assert (Z3:good d st 4 (RV.lit 4 3) 3) by (split;[cbn;lia|reflexivity]).
  assert (G:good d st 9 (join 9 5 (RV.lit 4 3) (join 5 1 (node 158861) (RV.lit 1 0)))
    (parts 3 (parts (word st 158861) 0 4 1) 4 5)).
  { split; [exact (range _ _ 4 5 ltac:(lia) ltac:(lia))|].
    exact (join_value _ _ 4 5 _ _ _ _ ltac:(lia) ltac:(lia) (proj2 Z3) (proj2 Y)). }
  pose proof (mux d st H 330822 482 379 9 158877
    (join 9 5 (RV.lit 4 3) (join 5 1 (node 158861) (RV.lit 1 0))) (expr b) _ _ (val st b)
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 158877 480 4 ltac:(vm_compute;auto)) G E) as X.
  rewrite (WalkBare.measured _ _ H 330822 9 482 379 _ ltac:(vm_compute;auto) X) in A.
  destruct (flag st 158877);[reflexivity|].
  assert (S:cut (val st b) 6 3 = phase st).
  { exact (slice _ _ b 6 3 (Some (Tap 261673 3 None 866 1110))
      H D ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl). }
  rewrite S in A. rewrite idle in I. apply Z.eqb_eq in I. exact (False_rect _ (proj1 A I)).
Qed.
Lemma wait : active (ctrl st) -> flag st 158920=false ->
  active (phase st) /\ flag st 158921=false.
Proof.
  intros A I. destruct (clear A) as [F K].
  rewrite (branches d st H),F,K,I in A.
  pose proof (eq 330682 14 177 4 ltac:(lia) ltac:(vm_compute;reflexivity)) as C.
  pose proof (tap_bit _ _ H 158887 162 394 ltac:(vm_compute;auto)) as T.
  assert (Z0:good d st 4 (RV.lit 4 0) 0) by (split;[cbn;lia|reflexivity]).
  pose proof (mux d st H 330803 190 124 4 158887 (RV.lit 4 0) (node 330806)
    _ _ (word st 330806) ltac:(vm_compute;reflexivity) ltac:(lia) T Z0
    (PhysicalPc.get d st H 330806 4 167 114 ltac:(vm_compute;auto))) as X.
  pose proof (mux d st H 330797 191 109 4 330682 (RV.lit 4 0) (node 330803)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) C Z0 X) as Y.
  rewrite (WalkBare.measured _ _ H 330797 4 191 109 _ ltac:(vm_compute;auto) Y) in A.
  assert (Q : (phase st =? 4)=false /\ flag st 158887=false).
  { destruct (phase st =? 4),(flag st 158887);try (exfalso;apply (proj1 A);reflexivity);auto. }
  destruct Q as [Q U]. split.
  - rewrite idle in I. split;apply Z.eqb_neq;assumption.
  - rewrite Q in C. rewrite U in T.
    assert (A0 : good d st 1 (RV.lit 1 0) (Z.b2z false)) by (split;[cbn;lia|reflexivity]).
    assert (A1 : good d st 1 (RV.lit 1 1) (Z.b2z true)) by (split;[cbn;lia|reflexivity]).
    pose proof (ReadTree.select_bit _ _ H 330801 168 0 158887 (RV.lit 1 1) (RV.lit 1 0)
      false true false ltac:(vm_compute;reflexivity) T A1 A0) as B0.
    pose proof (ReadTree.select_bit _ _ H 330796 190 127 330682 (RV.lit 1 1) (node 330801)
      false true _ ltac:(vm_compute;reflexivity) C A1 (ReadTree.good_bit _ _ _ _ B0)) as B1.
    pose proof (tap_bit _ _ H 158920 14 166 ltac:(vm_compute;auto)) as J. rewrite I in J.
    exact (ReadRoute.bit_value d st _ _ (ReadTree.select_bit _ _ H 158921 482 384 158920 (node 158872) (node 330796)
      false _ _ ltac:(vm_compute;reflexivity) J
      (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 158872 480 9 ltac:(vm_compute;auto)))
      (ReadTree.good_bit _ _ _ _ B1))).
Qed.
End Run.
End WalkStop.
