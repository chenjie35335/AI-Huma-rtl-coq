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
From Huma Require Import HumaDutRobDoneSpan HumaDutRobDoneCursor HumaDutRobDonePort.
Module RobAdvance.
Import RobSpan.
Definition ext st := word st 260316 * 128 + RobCursor.head st.
Definition ht := join 8 7 (node 260316) (node 260315).
Definition lane i := Tap 58583 8 (Some (Z.of_nat i)) 296 549.
Definition lit i := tap_expr 1 (lane i).
Definition add i := VExprBinOp VBinAdd ht (RV.lit 8 (Z.of_nat i)).
Definition total st i := (ext st + Z.of_nat i) mod 256.
Definition mask st := word st 58583.
Fixpoint chosen m (n:nat) :=
  match n with
  | O => if fire m 0 then None else Some O
  | S i => if RobSpan.last m i then Some (S i) else chosen m i
  end.
Definition chosen8 m := if fire m 7 then Some 8%nat else chosen m 7.
Definition advance st n := match chosen (mask st) n with
  | Some i => total st i | None => 0 end.
Lemma table : RobPort.each 256 (fun u =>
  let m := Z.of_nat u in match chosen8 m with
  | Some i => Nat.eqb i (RobSpan.length m) | None => false end) = true.
Proof. vm_compute;reflexivity. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation E := (ev d st).
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma extension : G 8 ht (ext st).
Proof.
  destruct (good_tap d st H 1 (Tap 260316 1 None 865 1257) ltac:(lia)
    ltac:(vm_compute;auto)) as [X A].
  destruct (good_tap d st H 7 (Tap 260315 7 None 865 1256) ltac:(lia)
    ltac:(vm_compute;auto)) as [Y D].
  pose proof (join_value d st 1 7 _ _ _ _ ltac:(lia) ltac:(lia) A D) as J.
  rewrite (joined 1 7 _ _ ltac:(lia) ltac:(lia) X Y) in J.
  change (0<=word st 260316<2) in X. change (0<=word st 260315<128) in Y.
  split; [unfold ext,RobCursor.head;lia|exact J].
Qed.
Lemma added i k n : (i<=8)%nat ->
  row_at cells 10 n = Some (assignment k 8 (add i)) -> G 8 (node k) (total st i).
Proof.
  intros I T. destruct extension as [X A]. split; [apply Z.mod_pos_bound;lia|].
  apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,add,RV.resize,RV.cast. cbn [evalExpr].
  unfold ev in A. rewrite A.
  change (value 8 (Z.land (((ext st mod 2^8 + Z.of_nat i mod 2^8) mod 2^8) mod 2^8) (Z.ones 8))
          = value 8 ((ext st+Z.of_nat i) mod 2^8)).
  rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small _ _ X), (Z.mod_small (Z.of_nat i) (2^8)) by lia.
  reflexivity.
Qed.
Lemma test i : (i<8)%nat -> E (lit i) = value 1 (Z.b2z (fire (mask st) i)).
Proof.
  intro I. assert (P:proper 1 (lane i)).
  { split;[vm_compute;auto|cbn [lane offset size];lia]. }
  destruct (good_tap d st H 1 _ ltac:(lia) P) as [R T].
  change (0<=bitSlice (mask st) (Z.of_nat i) (Z.of_nat i+1)<2) in R.
  unfold fire. rewrite <- Reclaim.extract by lia.
  assert (X:Z.b2z (bitSlice (mask st) (Z.of_nat i) (Z.of_nat i+1) =? 1) =
    bitSlice (mask st) (Z.of_nat i) (Z.of_nat i+1)).
  { destruct (Z.eq_dec (bitSlice (mask st) (Z.of_nat i) (Z.of_nat i+1)) 1) as [->|N]; [reflexivity|].
    replace (bitSlice (mask st) (Z.of_nat i) (Z.of_nat i+1)) with 0 by lia. reflexivity. }
  rewrite X. exact T.
Qed.
Lemma changed k p q t i : (S i<8)%nat ->
  row_at cells 298 q = Some (eqn t (VExprUniOp VUniNot (lit (S i)))) ->
  row_at cells 302 p = Some (eqn k (VExprBinOp VBinBAnd (lit i) (node t))) ->
  B k (RobSpan.last (mask st) i).
Proof.
  intros I Q P.
  assert (F:B t (negb (fire (mask st) (S i)))).
  { apply (compute _ _ H _ _ _ _ _ _ Q). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
    pose proof (test _ I) as A. unfold ev in A. rewrite A.
    destruct (fire _ _); reflexivity. }
  apply (compute _ _ H _ _ _ _ _ _ P). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
  pose proof (test i ltac:(lia)) as A. unfold ev in A. unfold node. cbn [evalExpr].
  unfold PhysicalGuard.read in F. rewrite A,F. unfold RobSpan.last.
  destruct (fire (mask st) i), (fire (mask st) (S i));reflexivity.
Qed.
Lemma endpoint k p n i a b x y : (i<8)%nat ->
  row_at cells p n = Some (assignment k 8 (VExprCond (lit i) a b)) ->
  G 8 a x -> G 8 b y -> G 8 (node k) (if fire (mask st) i then x else y).
Proof.
  intros I P [X A] [Y D]. split;[destruct (fire _ _);assumption|].
  apply (compute _ _ H _ _ _ _ _ _ P). apply resize_same; [lia|destruct (fire _ _);assumption|].
  pose proof (test _ I) as T. unfold ev in *. cbn [evalExpr]. rewrite T,A,D.
  destruct (fire _ _);reflexivity.
Qed.
Lemma stage k p n gate a b i :
  row_at cells p n = Some (assignment k 8 (VExprCond (node gate) (node a) (node b))) ->
  B gate (RobSpan.last (mask st) i) -> G 8 (node a) (total st (S i)) ->
  G 8 (node b) (advance st i) -> G 8 (node k) (advance st (S i)).
Proof.
  intros P T A D. pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ P ltac:(lia) T A D) as M.
  unfold advance in *. cbn [chosen]. destruct (RobSpan.last (mask st) i);exact M.
Qed.
Lemma chain : G 8 (node 295631) (total st (RobSpan.count st)).
Proof.
  pose proof (proj1 (good_tap d st H 8 (Tap 58583 8 None 296 549) ltac:(lia)
    ltac:(vm_compute;auto))) as R.
  change (0<=mask st<256) in R.
  pose proof (RobPort.each_apply _ _ table (Z.to_nat (mask st)) ltac:(lia)) as T.
  cbv beta zeta in T. rewrite Z2Nat.id in T by lia.
  pose proof (added 0 89918 1205 ltac:(lia) ltac:(vm_compute;reflexivity)) as A0.
  pose proof (added 1 89920 1206 ltac:(lia) ltac:(vm_compute;reflexivity)) as A1.
  pose proof (added 2 89922 1207 ltac:(lia) ltac:(vm_compute;reflexivity)) as A2.
  pose proof (added 3 89924 1208 ltac:(lia) ltac:(vm_compute;reflexivity)) as A3.
  pose proof (added 4 89927 1209 ltac:(lia) ltac:(vm_compute;reflexivity)) as A4.
  pose proof (added 5 89929 1210 ltac:(lia) ltac:(vm_compute;reflexivity)) as A5.
  pose proof (added 6 89931 1211 ltac:(lia) ltac:(vm_compute;reflexivity)) as A6.
  pose proof (added 7 89933 1212 ltac:(lia) ltac:(vm_compute;reflexivity)) as A7.
  pose proof (added 8 89935 1213 ltac:(lia) ltac:(vm_compute;reflexivity)) as A8.
  assert (M0:G 8 (node 295649) (advance st 0)).
  { pose proof (endpoint 295649 298 1074 0 (RV.lit 8 0) (node 89918) 0 _ ltac:(lia)
      ltac:(vm_compute;reflexivity) ltac:(split;[lia|reflexivity]) A0) as M.
    unfold advance. cbn [chosen]. destruct (fire (mask st) 0);exact M. }
  pose proof (stage 295646 306 468 89904 89920 295649 0
    ltac:(vm_compute;reflexivity) (changed 89904 743 928 89903 0 ltac:(lia)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) A1 M0) as M1.
  pose proof (stage 295644 309 221 89906 89922 295646 1
    ltac:(vm_compute;reflexivity) (changed 89906 744 929 89905 1 ltac:(lia)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) A2 M1) as M2.
  pose proof (stage 295642 316 48 89908 89924 295644 2
    ltac:(vm_compute;reflexivity) (changed 89908 745 930 89907 2 ltac:(lia)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) A3 M2) as M3.
  pose proof (stage 295639 322 745 89910 89927 295642 3
    ltac:(vm_compute;reflexivity) (changed 89910 746 931 89909 3 ltac:(lia)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) A4 M3) as M4.
  pose proof (stage 295637 325 192 89912 89929 295639 4
    ltac:(vm_compute;reflexivity) (changed 89912 747 932 89911 4 ltac:(lia)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) A5 M4) as M5.
  pose proof (stage 295635 329 474 89915 89931 295637 5
    ltac:(vm_compute;reflexivity) (changed 89915 748 933 89914 5 ltac:(lia)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) A6 M5) as M6.
  pose proof (stage 295633 334 155 89917 89933 295635 6
    ltac:(vm_compute;reflexivity) (changed 89917 749 934 89916 6 ltac:(lia)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) A7 M6) as M7.
  pose proof (endpoint 295631 339 317 7 (node 89935) (node 295633) _ _ ltac:(lia)
    ltac:(vm_compute;reflexivity) A8 M7) as V.
  change (G 8 (node 295631) (total st (RobSpan.length (mask st)))).
  unfold chosen8 in T. unfold advance in V.
  destruct (fire (mask st) 7);[|destruct (chosen (mask st) 7);[|discriminate]];
    apply Nat.eqb_eq in T; rewrite <- T; exact V.
Qed.
End Circuit.
End RobAdvance.
