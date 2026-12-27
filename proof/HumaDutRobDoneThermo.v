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
 HumaDutRobDone HumaDutWbBase HumaDutIrqWinner.
Module RobThermo.
Import RobPermit RobPrefix RobDone.
Definition accepted st i := forall k, (k<=i)%nat -> flag st (permit k) = true.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Definition full w e (P:Prop) :=
  exists v, good d st w e v /\ (v = 2^w-1 <-> P).
Lemma leaf k P : implies_one d st k P -> full 1 (node k) (flag st k = true).
Proof.
  intros [b [X _]]. exists (Z.b2z b). split.
  - split; [destruct b; cbn;lia|exact X].
  - rewrite (ReadRoute.bit_value d st _ _ X). destruct b; split; intro; try reflexivity; discriminate.
Qed.
Lemma pad w : 0<w -> full w (RV.lit w (2^w-1)) True.
Proof.
  intro W. exists (2^w-1). pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia)).
  split;[split;[lia|reflexivity]|split;auto].
Qed.
Lemma combine w n a b P Q :
  0<w -> 0<n<2^32 -> full w a P -> full n b Q ->
  full (w+n) (join (w+n) n a b) (P /\ Q).
Proof.
  intros W N [x [[X E1] A]] [y [[Y E2] B0]].
  exists (parts x y w n). pose proof (join_value d st _ _ _ _ _ _ W N E1 E2) as E0.
  assert (R : parts x y w n = x*2^n+y) by (apply joined;lia).
  split; [split;[rewrite R,Z.pow_add_r by lia;nia|exact E0]|].
  rewrite <- A, <- B0, R,Z.pow_add_r by lia. split; [intro;split|intros [? ?]]; nia.
Qed.
Lemma test_prefix k p n e P i :
  full 8 e P -> row_at cells p n = Some (eqn k (VExprUniOp VUniAnd e)) ->
  (P <-> accepted st i) -> (flag st k = true <-> accepted st i).
Proof.
  intros [x [[X A] J]] R G.
  assert (T:PhysicalGuard.read d st k (szNormS (Build_SZ x 8 false) =? -1)).
  { apply (compute _ _ H _ _ _ _ _ _ R). unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits].
    unfold ev in A. rewrite A.
    change (value 1 (Z.land ((Z.b2z (szNormS (Build_SZ x 8 false) =? -1) mod 2) mod 2) 1) =
      value 1 (Z.b2z (szNormS (Build_SZ x 8 false) =? -1))).
    destruct (_ =? -1);reflexivity. }
  rewrite (ReadRoute.bit_value _ _ _ _ T), Z.eqb_eq, <- G, <- J.
  change ((x mod 2^8 + 128) mod 256 - 128 = -1 <-> x=255).
  rewrite (Z.mod_small _ _ X). change (0<=x<256) in X.
  pose proof (Z.div_mod (x+128) 256 ltac:(lia)). split; [lia|intros ->;reflexivity].
Qed.
Lemma prefix0 : asserted st 0 = true <-> accepted st 0.
Proof.
  split.
  - intros T k K. replace k with O by lia. exact T.
  - intro T. exact (T 0%nat ltac:(lia)).
Qed.
Lemma prefix1 : asserted st 1 = true <-> accepted st 1.
Proof.
  apply (test_prefix 58575 288 215 _ _ 1
    (combine 6 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (pad 6 ltac:(lia)) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane1 _ _ H)) (leaf _ _ (lane0 _ _ H))))
    ltac:(vm_compute;reflexivity)).
  split.
  - intros A k K. do 2 (destruct k; [tauto|]). lia.
  - intro G. repeat split; exact I || apply G; lia.
Qed.
Lemma prefix2 : asserted st 2 = true <-> accepted st 2.
Proof.
  apply (test_prefix 58576 288 217 _ _ 2
    (combine 6 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 5 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (pad 5 ltac:(lia)) (leaf _ _ (lane2 _ _ H))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane1 _ _ H)) (leaf _ _ (lane0 _ _ H))))
    ltac:(vm_compute;reflexivity)).
  split.
  - intros A k K. do 3 (destruct k; [tauto|]). lia.
  - intro G. repeat split; exact I || apply G; lia.
Qed.
Lemma prefix3 : asserted st 3 = true <-> accepted st 3.
Proof.
  apply (test_prefix 58577 288 219 _ _ 3
    (combine 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
    (pad 4 ltac:(lia)) (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane3 _ _ H)) (leaf _ _ (lane2 _ _ H))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane1 _ _ H)) (leaf _ _ (lane0 _ _ H)))))
    ltac:(vm_compute;reflexivity)).
  split.
  - intros A k K. do 4 (destruct k; [tauto|]). lia.
  - intro G. repeat split; exact I || apply G; lia.
Qed.
Lemma prefix4 : asserted st 4 = true <-> accepted st 4.
Proof.
  apply (test_prefix 58578 288 221 _ _ 4
    (combine 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 3 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (pad 3 ltac:(lia)) (leaf _ _ (lane4 _ _ H))) (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane3 _ _ H)) (leaf _ _ (lane2 _ _ H))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane1 _ _ H)) (leaf _ _ (lane0 _ _ H)))))
    ltac:(vm_compute;reflexivity)).
  split.
  - intros A k K. do 5 (destruct k; [tauto|]). lia.
  - intro G. repeat split; exact I || apply G; lia.
Qed.
Lemma prefix5 : asserted st 5 = true <-> accepted st 5.
Proof.
  apply (test_prefix 58579 288 223 _ _ 5
    (combine 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (pad 2 ltac:(lia)) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane5 _ _ H)) (leaf _ _ (lane4 _ _ H)))) (combine 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane3 _ _ H)) (leaf _ _ (lane2 _ _ H))) (combine 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (leaf _ _ (lane1 _ _ H)) (leaf _ _ (lane0 _ _ H)))))
    ltac:(vm_compute;reflexivity)).
  split.
  - intros A k K. do 6 (destruct k; [tauto|]). lia.
  - intro G. repeat split; exact I || apply G; lia.
Qed.
Lemma prefix6 : asserted st 6 = true <-> accepted st 6.
Proof.
  apply (test_prefix 58580 288 225 _ _ 6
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
  - intros A k K. do 7 (destruct k; [tauto|]). lia.
  - intro G. repeat split; exact I || apply G; lia.
Qed.
Lemma prefix7 : asserted st 7 = true <-> accepted st 7.
Proof.
  apply (test_prefix 58581 288 227 _ _ 7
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
  - intros A k K. do 8 (destruct k; [tauto|]). lia.
  - intro G. repeat split; exact I || apply G; lia.
Qed.
Lemma bits i : (i<8)%nat -> (asserted st i = true <-> accepted st i).
Proof. intro I. do 8 (destruct i; [first [exact prefix0|exact prefix1|exact prefix2|exact prefix3|exact prefix4|exact prefix5|exact prefix6|exact prefix7]|]). lia. Qed.

Lemma prefix_bit i : (i<8)%nat ->
  Z.testbit (word st 58582) (Z.of_nat i) = (flag st 58461 && asserted st i).
Proof.
  intro I.
  assert (P : packed d st 1 8 IrqWindow.mask (map (sample st) Reclaim.indices)).
  { exact (packed8 d st 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(lia)
    (proj1 (prefix_value d st H 7 ltac:(lia))) (proj1 (prefix_value d st H 6 ltac:(lia)))
    (proj1 (prefix_value d st H 5 ltac:(lia))) (proj1 (prefix_value d st H 4 ltac:(lia)))
    (proj1 (prefix_value d st H 3 ltac:(lia))) (proj1 (prefix_value d st H 2 ltac:(lia)))
    (proj1 (prefix_value d st H 1 ltac:(lia))) (proj1 (prefix_value d st H 0 ltac:(lia)))). }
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
  cbn [value hbits zof Frame.bits]. destruct (flag st 58461);[|rewrite Z.bits_0;reflexivity].
  change (Z.testbit (x mod 2^8) (Z.of_nat i) = asserted st i).
  rewrite Z.mod_pow2_bits_low,M by lia. unfold sample. destruct (asserted st i); reflexivity.
Qed.
Theorem issued i : (i<8)%nat ->
  (EdgeRetire.rob_valid st i = 1 <->
   if single st then i = 0%nat else flag st 58461 = true /\ accepted st i).
Proof.
  intro I. unfold EdgeRetire.rob_valid,single. rewrite <- Z.eqb_eq, Reclaim.extract,
    (RobGrant.single_mask d st H) by lia.
  destruct (CsrIrq.taken st || flag st 58453).
  - do 8 (destruct i;[split;intro;try reflexivity;discriminate|]);lia.
  - now rewrite (prefix_bit _ I), andb_true_iff,(bits _ I).
Qed.
Lemma ordered i k : (i<8)%nat -> (k<=i)%nat ->
  EdgeRetire.rob_valid st i = 1 -> EdgeRetire.rob_valid st k = 1.
Proof.
  intros I K. rewrite (issued i I), (issued k ltac:(lia)).
  destruct (single st); [lia|]. intros [G A]. split; [exact G|].
  intros l L. apply A. lia.
Qed.
End Circuit.
Theorem event start env snapshots j i k :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots j) in (k<=i)%nat ->
  Priority.event (env j) (env (S j)) st i ->
  Priority.event (env j) (env (S j)) st k.
Proof.
  intros L st K [R [A M]].
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  split; [exact R|]. split; [exact A|].
  refine (ordered d st H i k _ K M).
  destruct (Frame.typed d st H 296 549 58583 8 ltac:(vm_compute;auto)) as [_ [x [W X]]].
  unfold EdgeRetire.rob_valid,word in M. rewrite X in M.
  change (bitSlice x (Z.of_nat i) (Z.of_nat i+1)=1) in M.
  apply Z.eqb_eq in M. rewrite Reclaim.extract in M by lia.
  destruct (Nat.lt_ge_cases i 8);[assumption|].
  rewrite <- (Z.mod_small x _ W), Z.mod_pow2_bits_high in M by lia. discriminate.
Qed.
End RobThermo.
