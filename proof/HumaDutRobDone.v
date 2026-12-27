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
From Huma Require Import HumaDutRobDoneLanes HumaDutRobDonePrefix HumaDutRobDoneGrant
  HumaDutWbBase HumaDutIrqWinner.
Import RobPermit RobPrefix.
Module RobDone.
Definition asserted st i := flag st (prefix_pin i).
Definition sample st i := Z.b2z (asserted st i).
Definition single st := CsrIrq.taken st || flag st 58453.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Lemma prefix_value i : (i<8)%nat ->
  good d st 1 (node (prefix_pin i)) (sample st i) /\
  (asserted st i = true -> checked st i).
Proof.
  intro I. destruct (RobPrefix.bits _ _ H i I) as [x [X A]].
  unfold sample,asserted. rewrite (ReadRoute.bit_value _ _ _ _ X).
  split;[split;[destruct x;cbn;lia|exact X]|exact A].
Qed.
Lemma prefix_bit i : (i<8)%nat ->
  Z.testbit (word st 58582) (Z.of_nat i) = true ->
  flag st 58461 = true /\ checked st i.
Proof.
  intro I.
  assert (P : packed d st 1 8 IrqWindow.mask (map (sample st) Reclaim.indices)).
  { exact (packed8 d st 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(lia)
    (proj1 (prefix_value 7 ltac:(lia))) (proj1 (prefix_value 6 ltac:(lia)))
    (proj1 (prefix_value 5 ltac:(lia))) (proj1 (prefix_value 4 ltac:(lia)))
    (proj1 (prefix_value 3 ltac:(lia))) (proj1 (prefix_value 2 ltac:(lia)))
    (proj1 (prefix_value 1 ltac:(lia))) (proj1 (prefix_value 0 ltac:(lia)))). }
  destruct P as (_ & _ & x & E & Bits).
  assert (T : nth_error (map (sample st) Reclaim.indices) (7-i) = Some (sample st i))
    by (do 8 (destruct i;[reflexivity|]);lia).
  destruct (Bits _ _ T) as [_ M]. specialize (M 0 ltac:(lia)).
  replace (0+8-(Z.of_nat (7-i)+1)*1) with (Z.of_nat i) in M by lia.
  pose proof (tap_bit _ _ H 58461 278 656 ltac:(vm_compute;auto)) as G.
  assert (R : rd d st 58582 = value 8 (if flag st 58461 then x mod 2^8 else 0)).
  { apply (compute _ _ H 58582 8 295 230 (VExprCond (node 58461) IrqWindow.mask (RV.lit 8 0)) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E. unfold PhysicalGuard.read in G.
    rewrite G,E. destruct (flag st 58461); [|reflexivity].
    change (value 8 (Z.land ((x mod 2^8) mod 2^8) (Z.ones 8)) = value 8 (x mod 2^8)).
    now rewrite Z.land_ones, !Z.mod_mod by lia. }
  unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ R).
  cbn [value hbits zof Frame.bits]. destruct (flag st 58461);[|rewrite Z.bits_0;discriminate].
  change (Z.testbit (x mod 2^8) (Z.of_nat i) = true -> true=true /\ checked st i).
  rewrite Z.mod_pow2_bits_low,M by lia. intro Q. split; [reflexivity|].
  apply (proj2 (prefix_value _ I)). unfold sample in Q. destruct (asserted st i); [reflexivity|discriminate].
Qed.
End Circuit.

(* IRQ retirement is a head-only event. It can bypass pend_mask in
   rob_core_cpt.sv. All non-IRQ slots through the selected index must
   have cleared every completion group. *)
Definition permission st i :=
  flag st 236994 = false /\ Z.of_nat i < count st /\
  (CsrIrq.taken st = true -> i = 0%nat) /\
  (CsrIrq.taken st = false -> forall k, (k<=i)%nat -> ready st k) /\
  (single st = false -> flag st 58461 = true /\ checked st i) /\
  (flag st 58453 = true -> i = 0%nat /\ flag st 58446 = true /\
     (flag st 58214 = true -> flag st 158364 = false)).

Theorem event start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots j) in
  Priority.event (env j) (env (S j)) st i ->
  permission st i.
Proof.
  intros L st V. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  destruct (IrqWindow.event _ _ _ _ _ L V) as [_ Win].
  destruct (RobGrant.window d st H Win) as [Mis Pos].
  destruct V as [_ [_ Mask]].
  assert (Bound : (i<8)%nat).
  { destruct (Frame.typed d st H 296 549 58583 8 ltac:(vm_compute;auto)) as [_ [x [R X]]].
    unfold EdgeRetire.rob_valid,word in Mask. rewrite X in Mask.
    change (bitSlice x (Z.of_nat i) (Z.of_nat i+1)=1) in Mask.
    apply Z.eqb_eq in Mask. rewrite Reclaim.extract in Mask by lia.
    destruct (Nat.lt_ge_cases i 8);[assumption|].
    rewrite <- (Z.mod_small x _ R), Z.mod_pow2_bits_high in Mask by lia. discriminate. }
  unfold EdgeRetire.rob_valid in Mask. apply Z.eqb_eq in Mask.
  rewrite Reclaim.extract, (RobGrant.single_mask d st H) in Mask by lia.
  unfold permission,single. split;[exact Mis|].
  destruct (CsrIrq.taken st || flag st 58453) eqn:Single.
  - assert (i=0%nat) by (do 8 (destruct i;[try reflexivity;discriminate|]);lia).
    subst i. split; [exact Pos|]. split;[auto|]. split.
    + intros IRQ k K. replace k with O by lia. rewrite IRQ in Single.
      exact (conj Pos (proj1 (RobGrant.head d st H Single))).
    + split; [discriminate|]. intros A. exact (conj eq_refl (proj2 (RobGrant.head d st H A))).
  - destruct (prefix_bit d st H i Bound Mask) as [P Q].
    apply orb_false_iff in Single as [T F].
    split; [exact (proj1 (proj1 (proj1 (proj1 (Q i (Nat.le_refl i))))))|].
    split; [congruence|]. split.
    + intros _ k K. exact (proj1 (proj1 (proj1 (Q k K)))).
    + split; [auto|congruence].
Qed.
End RobDone.
