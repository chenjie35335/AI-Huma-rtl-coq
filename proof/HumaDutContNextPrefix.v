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
From Huma Require Import HumaDutRobDone.
Module ContPrefix.
(* Exact prefix values depend on the actual ROB permit wires. The reverse
   direction cannot be obtained from RobDone.permission alone. *)
Definition all st i := forall k, (k<=i)%nat -> flag st (permit k) = true.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Definition full w e (P:Prop) :=
  exists v, good d st w e v /\ (v = 2^w-1 <-> P).
Lemma leaf k P : implies_one d st k P -> full 1 (node k) (flag st k = true).
Proof.
  intros [b [B _]]. exists (Z.b2z b). rewrite (ReadRoute.bit_value _ _ _ _ B).
  split;[split;[destruct b;cbn;lia|exact B]|destruct b;cbn;intuition discriminate].
Qed.
Lemma pad w : 0<w -> full w (RV.lit w (2^w-1)) True.
Proof.
  intro W. exists (2^w-1). pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia)).
  split;[split;[lia|reflexivity]|tauto].
Qed.
Lemma combine w n a b P Q :
  0<w -> 0<n<2^32 ->
  full w a P -> full n b Q ->
  full (w+n) (join (w+n) n a b) (P /\ Q).
Proof.
  intros W N [x [[X E1] A]] [y [[Y E2] B0]].
  exists (parts x y w n). pose proof (join_value d st _ _ _ _ _ _ W N E1 E2) as E0.
  assert (R : parts x y w n = x*2^n+y) by (apply Done.joined;lia).
  split; [split;[rewrite R,Z.pow_add_r by lia;nia|exact E0]|].
  rewrite R,Z.pow_add_r,<-A,<-B0 by lia. split;intros;nia.
Qed.
Lemma test_prefix k p n e P i :
  full 8 e P ->
  row_at cells p n = Some (eqn k (VExprUniOp VUniAnd e)) ->
  (P <-> all st i) -> (flag st k = true <-> all st i).
Proof.
  intros [x [[X A] J]] R T.
  assert (B : PhysicalGuard.read d st k (szNormS (Build_SZ x 8 false) =? -1)).
  { apply (compute _ _ H _ _ _ _ _ _ R). unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits].
    unfold ev in A. rewrite A.
    change (value 1 (Z.land ((Z.b2z (szNormS (Build_SZ x 8 false) =? -1) mod 2) mod 2) 1) =
      value 1 (Z.b2z (szNormS (Build_SZ x 8 false) =? -1))).
    destruct (_ =? -1);reflexivity. }
  rewrite (ReadRoute.bit_value _ _ _ _ B), Z.eqb_eq, <- T, <- J.
  split;[|intros ->;reflexivity].
  change ((x mod 2^8 + 128) mod 256 - 128 = -1 -> x = 255).
  rewrite (Z.mod_small _ _ X). change (0<=x<256) in X.
  pose proof (Z.div_mod (x+128) 256 ltac:(lia)). lia.
Qed.
Lemma exact0 : RobDone.asserted st 0 = true <-> all st 0.
Proof.
  split;[intros V k K;replace k with O by lia;exact V|intros V;exact (V O ltac:(lia))].
Qed.
Lemma exact1 : RobDone.asserted st 1 = true <-> all st 1.
Proof. apply (test_prefix 58575 288 215 _ _ 1
    (combine 6 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (pad 6 ltac:(lia)) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane1 _ _ H)) (leaf _ _ (lane0 _ _ H))))
    ltac:(vm_compute;reflexivity)).
  split.
  - intros A k K. do 2 (destruct k;[tauto|]). lia.
  - intro V. repeat split; apply V; lia.
Qed.
Lemma exact2 : RobDone.asserted st 2 = true <-> all st 2.
Proof. apply (test_prefix 58576 288 217 _ _ 2
    (combine 6 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 5 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (pad 5 ltac:(lia)) (leaf _ _ (lane2 _ _ H))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane1 _ _ H)) (leaf _ _ (lane0 _ _ H))))
    ltac:(vm_compute;reflexivity)).
  split.
  - intros A k K. do 3 (destruct k;[tauto|]). lia.
  - intro V. repeat split; apply V; lia.
Qed.
Lemma exact3 : RobDone.asserted st 3 = true <-> all st 3.
Proof. apply (test_prefix 58577 288 219 _ _ 3
    (combine 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
    (pad 4 ltac:(lia)) (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane3 _ _ H)) (leaf _ _ (lane2 _ _ H))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane1 _ _ H)) (leaf _ _ (lane0 _ _ H)))))
    ltac:(vm_compute;reflexivity)).
  split.
  - intros A k K. do 4 (destruct k;[tauto|]). lia.
  - intro V. repeat split; apply V; lia.
Qed.
Lemma exact4 : RobDone.asserted st 4 = true <-> all st 4.
Proof. apply (test_prefix 58578 288 221 _ _ 4
    (combine 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 3 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (pad 3 ltac:(lia)) (leaf _ _ (lane4 _ _ H))) (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane3 _ _ H)) (leaf _ _ (lane2 _ _ H))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane1 _ _ H)) (leaf _ _ (lane0 _ _ H)))))
    ltac:(vm_compute;reflexivity)).
  split.
  - intros A k K. do 5 (destruct k;[tauto|]). lia.
  - intro V. repeat split; apply V; lia.
Qed.
Lemma exact5 : RobDone.asserted st 5 = true <-> all st 5.
Proof. apply (test_prefix 58579 288 223 _ _ 5
    (combine 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (pad 2 ltac:(lia)) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane5 _ _ H)) (leaf _ _ (lane4 _ _ H)))) (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane3 _ _ H)) (leaf _ _ (lane2 _ _ H))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane1 _ _ H)) (leaf _ _ (lane0 _ _ H)))))
    ltac:(vm_compute;reflexivity)).
  split.
  - intros A k K. do 6 (destruct k;[tauto|]). lia.
  - intro V. repeat split; apply V; lia.
Qed.
Lemma exact6 : RobDone.asserted st 6 = true <-> all st 6.
Proof. apply (test_prefix 58580 288 225 _ _ 6
    (combine 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (pad 1 ltac:(lia)) (leaf _ _ (lane6 _ _ H))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane5 _ _ H)) (leaf _ _ (lane4 _ _ H)))) (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane3 _ _ H)) (leaf _ _ (lane2 _ _ H))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane1 _ _ H)) (leaf _ _ (lane0 _ _ H)))))
    ltac:(vm_compute;reflexivity)).
  split.
  - intros A k K. do 7 (destruct k;[tauto|]). lia.
  - intro V. repeat split; apply V; lia.
Qed.
Lemma exact7 : RobDone.asserted st 7 = true <-> all st 7.
Proof. apply (test_prefix 58581 288 227 _ _ 7
    (combine 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane7 _ _ H)) (leaf _ _ (lane6 _ _ H))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane5 _ _ H)) (leaf _ _ (lane4 _ _ H)))) (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane3 _ _ H)) (leaf _ _ (lane2 _ _ H))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane1 _ _ H)) (leaf _ _ (lane0 _ _ H)))))
    ltac:(vm_compute;reflexivity)).
  split.
  - intros A k K. do 8 (destruct k;[tauto|]). lia.
  - intro V. repeat split; apply V; lia.
Qed.
Lemma exact_prefix i : (i<8)%nat -> (RobDone.asserted st i = true <-> all st i).
Proof.
  intro I. do 8 (destruct i; [first [exact exact0|exact exact1|exact exact2|exact exact3|exact exact4|exact exact5|exact exact6|exact exact7]|]). lia.
Qed.
Lemma bit_iff i : (i<8)%nat ->
  (Z.testbit (word st 58582) (Z.of_nat i) = true <->
   flag st 58461 = true /\ all st i).
Proof.
  intro I.
  assert (P : packed d st 1 8 IrqWindow.mask (map (RobDone.sample st) Reclaim.indices)).
  { exact (packed8 d st 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(lia)
    (proj1 (RobDone.prefix_value d st H 7 ltac:(lia))) (proj1 (RobDone.prefix_value d st H 6 ltac:(lia)))
    (proj1 (RobDone.prefix_value d st H 5 ltac:(lia))) (proj1 (RobDone.prefix_value d st H 4 ltac:(lia)))
    (proj1 (RobDone.prefix_value d st H 3 ltac:(lia))) (proj1 (RobDone.prefix_value d st H 2 ltac:(lia)))
    (proj1 (RobDone.prefix_value d st H 1 ltac:(lia))) (proj1 (RobDone.prefix_value d st H 0 ltac:(lia)))). }
  destruct P as (_ & _ & x & E & Bits).
  assert (T : nth_error (map (RobDone.sample st) Reclaim.indices) (7-i) = Some (RobDone.sample st i))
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
  cbn [value hbits zof Frame.bits]. destruct (flag st 58461).
  - change (Z.testbit (x mod 2^8) (Z.of_nat i) = true <-> true=true /\ all st i).
    rewrite Z.mod_pow2_bits_low,M by lia. unfold RobDone.sample.
    rewrite <- (exact_prefix i I). destruct (RobDone.asserted st i);cbn;intuition discriminate.
  - rewrite Z.bits_0. intuition discriminate.
Qed.
Theorem preceding i k :
  (i<8)%nat -> (k<=i)%nat ->
  EdgeRetire.rob_valid st i = 1 -> EdgeRetire.rob_valid st k = 1.
Proof.
  intros I K. unfold EdgeRetire.rob_valid.
  
  intro A. apply Z.eqb_eq in A. apply Z.eqb_eq. rewrite !Reclaim.extract, (RobGrant.single_mask _ _ H) in A |- * by lia.
  destruct (_ || _)%bool.
  - destruct i; [replace k with O by lia;exact A|].
    do 7 (destruct i; [discriminate|]). lia.
  - apply (bit_iff i I) in A as [B Q].
    apply (bit_iff k ltac:(lia)). split;[exact B|]. intros j J. apply Q;lia.
Qed.
End Circuit.

Theorem event_closed start env snapshots j i k :
  DutTrace.legal start env snapshots (S j) ->
  (k<=i)%nat ->
  let old := fst (snapshots j) in
  Priority.event (env j) (env (S j)) old i ->
  Priority.event (env j) (env (S j)) old k /\ RobDone.permission old k.
Proof.
  intros L K old [A [B C]].
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  assert (I : (i<8)%nat).
  { destruct (Frame.typed d old H 296 549 58583 8 ltac:(vm_compute;auto)) as [_ [x [R X]]].
    unfold EdgeRetire.rob_valid,word in C. rewrite X in C.
    change (bitSlice x (Z.of_nat i) (Z.of_nat i+1)=1) in C.
    apply Z.eqb_eq in C. rewrite Reclaim.extract in C by lia.
    destruct (Nat.lt_ge_cases i 8);[assumption|].
    rewrite <- (Z.mod_small x _ R), Z.mod_pow2_bits_high in C by lia. discriminate. }
  pose proof (preceding d old H i k I K C) as V.
  split;[exact (conj A (conj B V))|].
  exact (RobDone.event _ _ _ _ k L (conj A (conj B V))).
Qed.
End ContPrefix.
