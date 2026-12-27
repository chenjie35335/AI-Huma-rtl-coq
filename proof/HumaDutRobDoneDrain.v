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
From Huma Require Import HumaDutRobDoneSpan HumaDutRobDoneAdvance HumaDutRobDonePort.
Module RobDrain.
Import RobSpan RobAdvance.
Definition sub i := VExprBinOp VBinSub (node 256600) (RV.lit 8 (Z.of_nat i)).
Definition total st i := (Done.count st - Z.of_nat i) mod 256.
Definition advance st n := match chosen (mask st) n with
  | Some i => total st i | None => 0 end.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation E := (ev d st).
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma added i k n : (i<=8)%nat ->
  row_at cells 8 n = Some (assignment k 8 (sub i)) -> G 8 (node k) (total st i).
Proof.
  intros I T. destruct (Done.count_value _ _ H) as [X A]. split; [apply Z.mod_pos_bound;lia|].
  apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,sub,RV.resize,RV.cast. cbn [evalExpr].
  unfold ev in A. rewrite A.
  change (value 8 (Z.land (((Done.count st mod 2^8 - Z.of_nat i mod 2^8) mod 2^8) mod 2^8) (Z.ones 8))
          = value 8 ((Done.count st-Z.of_nat i) mod 2^8)).
  rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small _ _ X), (Z.mod_small (Z.of_nat i) (2^8)) by lia.
  reflexivity.
Qed.
Lemma stage k p n gate a b i :
  row_at cells p n = Some (assignment k 8 (VExprCond (node gate) (node a) (node b))) ->
  B gate (RobSpan.last (mask st) i) -> G 8 (node a) (total st (S i)) ->
  G 8 (node b) (advance st i) -> G 8 (node k) (advance st (S i)).
Proof.
  intros P T A D. pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ P ltac:(lia) T A D) as M.
  unfold advance in *. cbn [chosen]. destruct (RobSpan.last (mask st) i);exact M.
Qed.
Lemma chain : G 8 (node 295630) (total st (RobSpan.count st)).
Proof.
  pose proof (proj1 (good_tap d st H 8 (Tap 58583 8 None 296 549) ltac:(lia)
    ltac:(vm_compute;auto))) as R.
  change (0<=mask st<256) in R.
  pose proof (RobPort.each_apply _ _ RobAdvance.table (Z.to_nat (mask st)) ltac:(lia)) as T.
  cbv beta zeta in T. rewrite Z2Nat.id in T by lia.
  pose proof (added 0 89919 988 ltac:(lia) ltac:(vm_compute;reflexivity)) as A0.
  pose proof (added 1 89921 989 ltac:(lia) ltac:(vm_compute;reflexivity)) as A1.
  pose proof (added 2 89923 990 ltac:(lia) ltac:(vm_compute;reflexivity)) as A2.
  pose proof (added 3 89925 991 ltac:(lia) ltac:(vm_compute;reflexivity)) as A3.
  pose proof (added 4 89928 992 ltac:(lia) ltac:(vm_compute;reflexivity)) as A4.
  pose proof (added 5 89930 993 ltac:(lia) ltac:(vm_compute;reflexivity)) as A5.
  pose proof (added 6 89932 994 ltac:(lia) ltac:(vm_compute;reflexivity)) as A6.
  pose proof (added 7 89934 995 ltac:(lia) ltac:(vm_compute;reflexivity)) as A7.
  pose proof (added 8 89936 996 ltac:(lia) ltac:(vm_compute;reflexivity)) as A8.
  assert (M0:G 8 (node 295647) (advance st 0)).
  { pose proof (endpoint _ _ H 295647 298 1073 0 (RV.lit 8 0) (node 89919) 0 _ ltac:(lia)
      ltac:(vm_compute;reflexivity) ltac:(split;[lia|reflexivity]) A0) as M.
    unfold advance. cbn [chosen]. destruct (fire (mask st) 0);exact M. }
  pose proof (stage 295645 306 467 89904 89921 295647 0
    ltac:(vm_compute;reflexivity) (changed _ _ H 89904 743 928 89903 0 ltac:(lia)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) A1 M0) as M1.
  pose proof (stage 295643 309 220 89906 89923 295645 1
    ltac:(vm_compute;reflexivity) (changed _ _ H 89906 744 929 89905 1 ltac:(lia)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) A2 M1) as M2.
  pose proof (stage 295641 316 47 89908 89925 295643 2
    ltac:(vm_compute;reflexivity) (changed _ _ H 89908 745 930 89907 2 ltac:(lia)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) A3 M2) as M3.
  pose proof (stage 295638 322 744 89910 89928 295641 3
    ltac:(vm_compute;reflexivity) (changed _ _ H 89910 746 931 89909 3 ltac:(lia)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) A4 M3) as M4.
  pose proof (stage 295636 325 191 89912 89930 295638 4
    ltac:(vm_compute;reflexivity) (changed _ _ H 89912 747 932 89911 4 ltac:(lia)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) A5 M4) as M5.
  pose proof (stage 295634 329 473 89915 89932 295636 5
    ltac:(vm_compute;reflexivity) (changed _ _ H 89915 748 933 89914 5 ltac:(lia)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) A6 M5) as M6.
  pose proof (stage 295632 334 154 89917 89934 295634 6
    ltac:(vm_compute;reflexivity) (changed _ _ H 89917 749 934 89916 6 ltac:(lia)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) A7 M6) as M7.
  pose proof (endpoint _ _ H 295630 339 316 7 (node 89936) (node 295632) _ _ ltac:(lia)
    ltac:(vm_compute;reflexivity) A8 M7) as V.
  change (G 8 (node 295630) (total st (RobSpan.length (mask st)))).
  unfold chosen8 in T. unfold advance in V.
  destruct (fire (mask st) 7);[|destruct (chosen (mask st) 7);[|discriminate]];
    apply Nat.eqb_eq in T; rewrite <- T; exact V.
Qed.
End Circuit.
End RobDrain.
