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
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneTally HumaDutRobDoneGrant HumaDutRobDoneStall.
Module RobOrder.
Import RobTally RobStall.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Definition empty w e (P:Prop) := exists v, good d st w e v /\ (v = 0 <-> P).
Lemma leaf i : located 451 (203+i) (nth i block 0) 1 ->
  empty 1 (node (nth i block 0)) (flag st (nth i block 0) = false).
Proof.
  intro L. exists (Z.b2z (flag st (nth i block 0))). split.
  - split; [destruct (flag st _);cbn;lia|exact (tap_bit d st H _ _ _ L)].
  - destruct (flag st _);split;intro;try reflexivity;discriminate.
Qed.
Lemma pad w : 0<w -> empty w (RV.lit w 0) True.
Proof.
  intro W. exists 0. pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia)).
  split;[split;[lia|reflexivity]|split;auto].
Qed.
Lemma combine w n a b P Q :
  0<w -> 0<n<2^32 -> empty w a P -> empty n b Q ->
  empty (w+n) (join (w+n) n a b) (P /\ Q).
Proof.
  intros W N [x [[X E1] A]] [y [[Y E2] B0]].
  exists (parts x y w n). pose proof (join_value d st _ _ _ _ _ _ W N E1 E2) as E0.
  assert (R : parts x y w n = x*2^n+y) by (apply joined;lia).
  split; [split;[rewrite R,Z.pow_add_r by lia;nia|exact E0]|].
  rewrite <- A, <- B0, R. split; [intro;split|intros [? ?]]; nia.
Qed.
Definition enabled i := flag st (nth i send 0)=true <->
  flag st (nth i allowed 0)=true /\ clear st i.
Lemma gated i k p n q r t z :
  located 436 (949+i) (nth i allowed 0) 1 ->
  row_at cells p n = Some (eqn k (VExprUniOp VUniNot (node t))) ->
  row_at cells q r = Some (eqn (nth i send 0) (VExprBinOp VBinLAnd (node (nth i allowed 0)) (node k))) ->
  B t z -> (z=false <-> clear st i) -> enabled i.
Proof.
  intros L N R A V.
  pose proof (RobGrant.logical_not d st H _ _ _ _ _ N A) as U.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ R (tap_bit _ _ H _ _ _ L) U) as G.
  unfold enabled. now rewrite (ReadRoute.bit_value _ _ _ _ G),andb_true_iff,negb_true_iff,V.
Qed.
Lemma reduced i k j t e P : empty 8 e P ->
  row_at cells 451 (927+i) = Some (eqn t (VExprUniOp VUniOr e)) ->
  row_at cells 453 (7+i) = Some (eqn k (VExprUniOp VUniNot (node t))) ->
  row_at cells 455 (295+i) = Some (eqn (nth i send 0) (VExprBinOp VBinLAnd (node (nth i allowed 0)) (node k))) ->
  located 436 j (nth i allowed 0) 1 -> j=(949+i)%nat ->
  (P <-> clear st i) -> enabled i.
Proof.
  intros [x [[X A] F]] R N T L -> C. apply (gated i k _ _ _ _ t (negb (x=?0)) L N T).
  - apply (compute _ _ H _ _ _ _ _ _ R). unfold ev,RV.resize,RV.cast.
    cbn [evalExpr]. unfold ev in A. rewrite A.
    change (value 1 (Z.land ((Z.b2z (negb ((x mod 2^8) =? 0)) mod 2) mod 2) 1) =
      value 1 (Z.b2z (negb (x =? 0)))).
    rewrite (Z.mod_small _ _ X). destruct (x=?0);reflexivity.
  - now rewrite negb_false_iff,Z.eqb_eq,F.
Qed.
Lemma permitted i : (i<8)%nat -> enabled i.
Proof.
  intro I. destruct i.
  { unfold enabled,clear. split;[intro A;split;[exact A|intros;lia]|apply proj1]. }
  destruct i.
  { apply (gated 1 223728 451 928 453 8 (nth 0 block 0) _
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      (tap_bit d st H (nth 0 block 0) 451 203 ltac:(vm_compute;auto))).
    split;[intros A k K;replace k with O by lia; exact A|intro A;apply A;lia]. }
  destruct i.
  { apply (reduced 2 223747 951 223746 _ _
      (combine 6 2 _ _ _ _ ltac:(lia) ltac:(lia)
      (pad 6 ltac:(lia)) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 1 ltac:(vm_compute;auto)) (leaf 0 ltac:(vm_compute;auto))))
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) eq_refl).
    split.
    - intros A j J. do 2 (destruct j; [tauto|]). lia.
    - intro G. repeat split; exact I || apply G; lia. }
  destruct i.
  { apply (reduced 3 223766 952 223765 _ _
      (combine 6 2 _ _ _ _ ltac:(lia) ltac:(lia)
      (combine 5 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (pad 5 ltac:(lia)) (leaf 2 ltac:(vm_compute;auto))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 1 ltac:(vm_compute;auto)) (leaf 0 ltac:(vm_compute;auto))))
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) eq_refl).
    split.
    - intros A j J. do 3 (destruct j; [tauto|]). lia.
    - intro G. repeat split; exact I || apply G; lia. }
  destruct i.
  { apply (reduced 4 223785 953 223784 _ _
      (combine 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
      (pad 4 ltac:(lia)) (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
      (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 3 ltac:(vm_compute;auto)) (leaf 2 ltac:(vm_compute;auto))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 1 ltac:(vm_compute;auto)) (leaf 0 ltac:(vm_compute;auto)))))
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) eq_refl).
    split.
    - intros A j J. do 4 (destruct j; [tauto|]). lia.
    - intro G. repeat split; exact I || apply G; lia. }
  destruct i.
  { apply (reduced 5 223806 954 223803 _ _
      (combine 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
      (combine 3 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (pad 3 ltac:(lia)) (leaf 4 ltac:(vm_compute;auto))) (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
      (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 3 ltac:(vm_compute;auto)) (leaf 2 ltac:(vm_compute;auto))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 1 ltac:(vm_compute;auto)) (leaf 0 ltac:(vm_compute;auto)))))
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) eq_refl).
    split.
    - intros A j J. do 5 (destruct j; [tauto|]). lia.
    - intro G. repeat split; exact I || apply G; lia. }
  destruct i.
  { apply (reduced 6 223825 955 223824 _ _
      (combine 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
      (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
      (pad 2 ltac:(lia)) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 5 ltac:(vm_compute;auto)) (leaf 4 ltac:(vm_compute;auto)))) (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
      (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 3 ltac:(vm_compute;auto)) (leaf 2 ltac:(vm_compute;auto))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 1 ltac:(vm_compute;auto)) (leaf 0 ltac:(vm_compute;auto)))))
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) eq_refl).
    split.
    - intros A j J. do 6 (destruct j; [tauto|]). lia.
    - intro G. repeat split; exact I || apply G; lia. }
  destruct i.
  { apply (reduced 7 223846 956 223845 _ _
      (combine 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
      (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
      (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (pad 1 ltac:(lia)) (leaf 6 ltac:(vm_compute;auto))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 5 ltac:(vm_compute;auto)) (leaf 4 ltac:(vm_compute;auto)))) (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
      (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 3 ltac:(vm_compute;auto)) (leaf 2 ltac:(vm_compute;auto))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 1 ltac:(vm_compute;auto)) (leaf 0 ltac:(vm_compute;auto)))))
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) eq_refl).
    split.
    - intros A j J. do 7 (destruct j; [tauto|]). lia.
    - intro G. repeat split; exact I || apply G; lia. }
  lia.
Qed.
End Circuit.
End RobOrder.
