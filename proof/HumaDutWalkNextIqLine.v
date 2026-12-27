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
From Huma Require Import HumaDutWalkNextBareGroup HumaDutWalkNextBarePhase HumaDutMatchFtqLogic.
Module WalkLine.
Definition idx i := nth i [160129;160140;160151;160162;160174;160185;160196;160206] 0.
Definition inside_id i := nth i [160131;160141;160152;160163;160175;160186;160197;160208] 0.
Definition pc := Tap 159121 32 (Some 2) 464 812.
Definition top i := Tap (idx i) 5 (Some 4) 465 (405+i).
Definition cert i :=
  row_at cells 465 (405+i) = Some (assignment (idx i) 5 (VExprBinOp VBinAdd
    (join 5 4 (RV.lit 1 0) (tap_expr 4 pc)) (RV.lit 5 (Z.of_nat i)))) /\
  row_at cells 468 (258+2*i) = Some (eqn (inside_id i) (VExprUniOp VUniNot (tap_expr 1 (top i)))) /\
  row_at cells 471 (374+i) = Some (eqn (WalkGroup.other i) (VExprCond (node 159123)
    (RV.lit 1 (Z.b2z (Nat.eqb i 0))) (node (inside_id i)))).
Lemma table i : (i<8)%nat -> cert i.
Proof. do 8 (destruct i;[intro;vm_compute;repeat split;reflexivity|]);lia. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma index_value i : (i<8)%nat -> word st (idx i) = pick st 4 pc + Z.of_nat i.
Proof.
  intro I. destruct (table i I) as [T _].
  destruct (good_tap d st H 4 pc ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [B X].
  assert (L:located 465 (405+i) (idx i) 5) by (unfold located;rewrite T;split;reflexivity).
  apply (WalkBare.measured _ _ H _ _ _ _ _ L).
  split; [lia|]. apply (compute _ _ H _ _ _ _ _ _ T).
  pose proof (proj2 (evaluate d st (Cat (Zero 1) (Wire 4 pc)) H
    ltac:(vm_compute;repeat constructor;discriminate))) as Y.
  change (ev d st (join 5 4 (RV.lit 1 0) (tap_expr 4 pc)) = value 5 (parts 0 (pick st 4 pc) 1 4)) in Y.
  unfold ev,RV.resize,RV.cast in Y|-*. cbn [evalExpr]. rewrite Y.
  change (value 5 (Z.land (((parts 0 (pick st 4 pc) 1 4 mod 2^5 +
     Z.of_nat i mod 2^5) mod 2^5) mod 2^5) (Z.ones 5)) = value 5 (pick st 4 pc + Z.of_nat i)).
  unfold parts.
  rewrite Z.land_ones,!Z.mod_mod,Z.mod_0_l,Z.shiftl_0_l,Z.lor_0_l by lia.
  rewrite (Z.mod_small _ _ B),(Z.mod_small (pick st 4 pc) (2^5)),(Z.mod_small (Z.of_nat i) (2^5)),Z.mod_small by lia. reflexivity.
Qed.
Lemma in_line i : (i<8)%nat -> flag st (WalkGroup.other i)=true ->
  pick st 4 pc + Z.of_nat i < 16.
Proof.
  intros I U. destruct (table i I) as [T [A B]].
  pose proof (proj1 (good_tap d st H 4 pc ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))) as P.
  assert (V:proper 1 (top i)).
  { unfold proper,top. cbn [key size offset page index]. split;[unfold located;rewrite T;split;reflexivity|lia]. }
  assert (F:PhysicalGuard.read d st (inside_id i) (negb (pick st 1 (top i)=?1))).
  { pose proof (RobFlags.bit_at _ _ H _ V) as Z0. apply (compute _ _ H _ _ _ _ _ _ A).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in Z0. rewrite Z0.
    destruct (pick st 1 (top i)=?1);reflexivity. }
  assert (C:good d st 1 (RV.lit 1 (Z.b2z (Nat.eqb i 0))) (Z.b2z (Nat.eqb i 0))).
  { destruct (Nat.eqb i 0);split;try reflexivity;cbn;lia. }
  pose proof (ReadTree.select_bit _ _ H _ _ _ _ _ _ _ (Nat.eqb i 0) _ B
    (tap_bit _ _ H 159123 190 125 ltac:(vm_compute;auto)) C (ReadTree.good_bit _ _ _ _ F)) as Y.
  rewrite (ReadRoute.bit_value _ _ _ _ Y) in U.
  destruct (flag st 159123).
  - apply Nat.eqb_eq in U. lia.
  - change (negb (bitSlice (word st (idx i)) 4 5 =? 1) = true) in U.
    rewrite (index_value i I),bitSlice_alt in U by lia.
    apply negb_true_iff in U. apply Z.eqb_neq in U. unfold bitSlice' in U.
    change ((pick st 4 pc+Z.of_nat i)/16 mod 2<>1) in U. destruct (Z_lt_ge_dec (pick st 4 pc+Z.of_nat i) 16);[assumption|]. exfalso. apply U. assert (D:(pick st 4 pc+Z.of_nat i)/16=1) by (symmetry;apply Z.div_unique with (r:=pick st 4 pc+Z.of_nat i-16);lia). rewrite D. reflexivity.
Qed.
Lemma response l :
  0<=l<8 -> Z.shiftr (cut (WalkGroup.source st) 386 8) l mod 2^1=1 ->
  let va := cut (WalkGroup.source st) 415 32 in va mod 64 + 4*l < 64.
Proof.
  intros L E va. assert (I:(Z.to_nat l<8)%nat) by lia. set (i:=Z.to_nat l) in *.
  destruct (WalkGroup.checks _ I) as (M & J & p & n & Y).
  assert (U:flag st (WalkGroup.other i)=true).
  { pose proof (slice _ _ WalkGroup.group (386+Z.of_nat i) 1 (Some (WalkGroup.lane_tap i)) H
      (proj1 WalkGroup.layout) ltac:(lia) ltac:(lia) ltac:(change (386 + Z.of_nat i + 1 <= 447);lia) M) as X.
    assert (F:flag st (WalkGroup.lane i)=true).
    { unfold flag. apply Z.eqb_eq.
      change (cut (val st WalkGroup.group) (386+Z.of_nat i) 1=word st (WalkGroup.lane i)) in X.
      rewrite <- X,<- (WalkGroup.signal d st H). unfold i. rewrite Z2Nat.id by lia.
      rewrite <- (WalkPhase.nested _ 386 8 l 1) by lia.
      unfold cut at 1. rewrite bitSlice_alt by lia. unfold bitSlice'.
      change ((cut (WalkGroup.source st) 386 8)/2^l mod 2^(l+1-l)=1).
      replace (l+1-l) with 1 by lia. now rewrite <- Z.shiftr_div_pow2 by lia. }
    pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ J
      (tap_bit _ _ H 159120 482 383 ltac:(vm_compute;auto)) (tap_bit _ _ H _ _ _ Y)) as B.
    rewrite (ReadRoute.bit_value _ _ _ _ B) in F. exact (proj2 (proj1 (andb_true_iff _ _) F)). }
  pose proof (in_line i I U) as S.
  change (bitSlice (word st 159121) 2 6 + Z.of_nat i <16) in S.
  rewrite bitSlice_alt in S by lia. unfold bitSlice' in S.
  change (word st 159121/4 mod 16 + Z.of_nat i <16) in S.
  pose proof (tap_bit _ _ H 159120 482 383 ltac:(vm_compute;auto)) as G.
  rewrite (WalkGroup.valid_lane _ _ H l L E) in G.
  assert (Z0:good d st 32 (RV.lit 32 0) 0) by (split;[cbn;lia|reflexivity]).
  assert (V : va = word st 159121).
  { unfold va. rewrite (proj1 (WalkGroup.fields _ _ H)).
    exact (MatchFtqBus.same _ _ _ _ _ (mux d st H 160128 483 720 32 159120
      (node 159121) (RV.lit 32 0) true (word st 159121) 0 ltac:(vm_compute;reflexivity)
      ltac:(lia) G (PhysicalPc.get d st H 159121 32 464 812 ltac:(vm_compute;auto)) Z0)). }
  rewrite <- V in S. unfold i in S. rewrite Z2Nat.id in S by lia.
  pose proof (Z.div_mod va 4 ltac:(lia)). pose proof (Z.mod_pos_bound va 4 ltac:(lia)).
  pose proof (Z.div_mod (va/4) 16 ltac:(lia)). pose proof (Z.mod_pos_bound (va/4) 16 ltac:(lia)).
  assert (K:va mod 64=va mod 4+4*(va/4 mod 16)).
  { symmetry. apply Z.mod_unique with (q:=va/4/16). lia. lia. }
  lia.
Qed.
End Run.
End WalkLine.
