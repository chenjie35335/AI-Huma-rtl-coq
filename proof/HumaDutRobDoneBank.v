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
From Huma Require Import HumaDutStq HumaDutRobDoneTally HumaDutRobDoneDispatch HumaDutRobDoneBankMap
 HumaDutRobDonePort HumaDutWbBase.
Module RobBank.
Import Stq RobBankMap.
Lemma certified p w e : test cache p w e = true ->
  row_at cells (pg p) (ix p) = Some (assignment (id p) w e).
Proof.
  unfold test. rewrite cached. destruct (row_at _ _ _) as [[k n c a t]|];[|discriminate].
  destruct c; [discriminate|]. destruct a; [discriminate|].
  rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (sound _ _ X).
Qed.
Definition hit st b i := RobTally.take st i && (RobDispatch.index st i mod 8 =? Z.of_nat b).
Definition high st i := RobDispatch.index st i / 8.
Fixpoint choice st b n :=
  match n with
  | O => None
  | S i => if hit st b i then Some i else choice st b i
  end.
Definition selected st x := match x with Some i => high st i | None => 0 end.
Definition active (x:option nat) := match x with Some _ => true | None => false end.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma equal w e l x p :
  test cache p 1 (equals w e l) = true ->
  G w e x -> Z.of_nat l < 2^w -> B (id p) (x =? Z.of_nat l).
Proof.
  intros T [X A] L. apply (compute _ _ H _ _ _ _ _ _ (certified _ _ _ T)).
  unfold equals. destruct (Nat.eqb l 0) eqn:Z0;
    unfold ev,RV.resize,RV.cast;cbn [evalExpr];unfold ev in A;rewrite A.
  - apply Nat.eqb_eq in Z0. subst l.
    change (value 1 (Z.land ((Z.b2z (x mod 2^w =? 0) mod 2^1) mod 2^1) 1)
          = value 1 (Z.b2z (x =? 0))).
    rewrite (Z.mod_small _ _ X). destruct (x =? 0);reflexivity.
  - change (value 1 (Z.land ((Z.b2z (x mod 2^w =? Z.of_nat l mod 2^w) mod 2^1) mod 2^1) 1)
          = value 1 (Z.b2z (x =? Z.of_nat l))).
    rewrite (Z.mod_small _ _ X),(Z.mod_small (Z.of_nat l) (2^w) ltac:(lia)).
    destruct (x =? Z.of_nat l);reflexivity.
Qed.
Lemma pulse_value i : (i<8)%nat -> B (pulse i) (RobTally.take st i).
Proof.
  intro I. unfold RobTally.take.
  assert (A:located (nth i [436;453;455;455;455;455;455;455]%nat 0%nat)
    (nth i [949;8;297;298;299;300;301;302]%nat 0%nat) (nth i RobTally.send 0) 1).
  { do 8 (destruct i;[vm_compute;auto|]);lia. }
  refine (CsrIrq.land _ _ H _ (nth i [440;455;457;457;457;457;457;457]%nat 0%nat)
    (nth i [589;273;4;30;56;82;108;134]%nat 0%nat) _ _ _ _ _
    (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H 58665 8 987 ltac:(vm_compute;auto))).
  do 8 (destruct i;[vm_compute;reflexivity|]);lia.
Qed.
Lemma addr i : (i<8)%nat ->
  G 3 (tap_expr 3 (source i 0)) (RobDispatch.index st i mod 8) /\
  G 4 (tap_expr 4 (source i 3)) (high st i).
Proof.
  intro I. assert (L:located (page (source i 0)) (index (source i 0)) (key (source i 0)) 8).
  { do 8 (destruct i;[vm_compute;auto|]);lia. }
  pose proof (good_tap d st H 3 (source i 0) ltac:(lia)
    ltac:(split;[exact L|cbn [source offset size];lia])) as A.
  pose proof (good_tap d st H 4 (source i 3) ltac:(lia)
    ltac:(split;[exact L|cbn [source offset size];lia])) as C.
  set (x:=word st (nth i RobDispatch.destination 0)).
  change (G 3 (tap_expr 3 (source i 0)) (bitSlice x 0 3)) in A.
  change (G 4 (tap_expr 4 (source i 3)) (bitSlice x 3 7)) in C.
  rewrite bitSlice_alt in A,C by lia. unfold bitSlice' in A,C.
  rewrite Z.pow_0_r,Z.div_1_r in A.
  change (G 3 (tap_expr 3 (source i 0)) (x mod 8)) in A.
  change (G 4 (tap_expr 4 (source i 3)) ((x/8) mod 16)) in C.
  unfold high,RobDispatch.index. fold x.
  rewrite <- Znumtheory.Zmod_div_mod by (try lia;exists 16;reflexivity).
  split; [exact A|].
  assert (Q:x mod 128 / 8 = (x/8) mod 16).
  { pose proof (Z.div_mod x 8 ltac:(lia)). pose proof (Z.div_mod x 128 ltac:(lia)).
    pose proof (Z.div_mod (x/8) 16 ltac:(lia)).
    pose proof (Z.div_mod (x mod 128) 8 ltac:(lia)).
    pose proof (Z.mod_pos_bound x 128 ltac:(lia)). pose proof (Z.mod_pos_bound x 8 ltac:(lia)).
    pose proof (Z.mod_pos_bound (x/8) 16 ltac:(lia)).
    pose proof (Z.mod_pos_bound (x mod 128) 8 ltac:(lia)). lia. }
  now rewrite Q.
Qed.
Lemma chain b n : (b<8)%nat -> (n<=8)%nat ->
  G 1 (previous we b n 1) (Z.b2z (active (choice st b n))) /\
  G 4 (previous line b n 4) (selected st (choice st b n)).
Proof.
  intros J I. induction n as [|n IH].
  - split;split;try reflexivity;cbn;lia.
  - destruct (IH ltac:(lia)) as [X Y].
    pose proof (RobPort.each_apply _ _ (proj1 (proj1 (andb_true_iff _ _)
      (RobPort.each_apply _ _ checked b J))) n ltac:(lia)) as R.
    unfold audit in R. cbv zeta in R. rewrite !andb_true_iff in R.
    destruct R as [[[A D] W] L].
    destruct (addr n ltac:(lia)) as [U V].
    pose proof (equal _ _ _ _ _ A U ltac:(lia)) as C.
    assert (T:B (id (select (link b n))) (hit st b n)).
    { exact (CsrIrq.land _ _ H _ _ _ _ _ _ _ (certified _ _ _ D) (pulse_value n ltac:(lia)) C). }
    pose proof (mux d st H _ _ _ 1 _ _ _ _ 1 _ (certified _ _ _ W) ltac:(lia)
      T ltac:(split;[lia|reflexivity]) X) as R1.
    pose proof (mux d st H _ _ _ 4 _ _ _ _ _ _ (certified _ _ _ L) ltac:(lia)
      T V Y) as R2.
    cbn [choice]. destruct (hit st b n);exact (conj R1 R2).
Qed.
Theorem enabled b l : (b<8)%nat -> (l<16)%nat ->
  flag st (id (enable b l)) = (active (choice st b 8) &&
    (selected st (choice st b 8) =? Z.of_nat l)).
Proof.
  intros J I. destruct (chain b 8 J ltac:(lia)) as [X Y].
  pose proof (RobPort.each_apply _ _ (proj2 (proj1 (andb_true_iff _ _)
      (RobPort.each_apply _ _ checked b J))) l I) as R.
  unfold row in R. apply andb_true_iff in R as [A D].
  pose proof (equal _ _ _ _ _ A Y ltac:(lia)) as C.
  exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _
    (certified _ _ _ D) (proj2 X) C)).
Qed.
End Circuit.
End RobBank.
