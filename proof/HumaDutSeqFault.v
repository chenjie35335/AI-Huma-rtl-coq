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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutReadTree.
Import NpcFault.
Module SeqFault.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation R := (rd d st).
Local Notation G := (Select.good d st).
Local Notation F := (flag st).
Local Notation pin := (NpcFault.pin d st H).
Lemma no_align_fault : word st 99521 = 0 -> word st 215646 = 0.
Proof.
  intro No.
  assert (Z0 : G 1 (RV.lit 1 0) 0) by (split;[cbn;lia|reflexivity]).
  pose proof (Select.packed8 d st 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(lia)
    (pin 213766 830 389 ltac:(vm_compute;auto)) Z0
    (pin 213686 830 388 ltac:(vm_compute;auto))
    (pin 224154 190 106 ltac:(vm_compute;auto))
    (pin 214139 247 369 ltac:(vm_compute;auto)) Z0
    (pin 214080 247 368 ltac:(vm_compute;auto))
    (pin 214000 247 367 ltac:(vm_compute;auto))) as A.
  pose proof (Select.packed8 d st 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(lia)
    Z0 (pin 213889 828 788 ltac:(vm_compute;auto))
    Z0 (pin 213830 828 787 ltac:(vm_compute;auto))
    (pin 224209 246 101 ltac:(vm_compute;auto))
    (pin 224069 824 595 ltac:(vm_compute;auto))
    (pin 224101 193 304 ltac:(vm_compute;auto))
    (pin 215646 831 154 ltac:(vm_compute;auto))) as C.
  destruct (Pack.branch d st 1 8 hi lo _ _ ltac:(lia) A C) as (_ & _ & x & E & Bits).
  destruct (Bits 15%nat (word st 215646) eq_refl) as [W Bit].
  specialize (Bit 0 ltac:(lia)).
  change (Z.testbit x 0 = Z.testbit (word st 215646) 0) in Bit.
  assert (V : R 99521 = value 1 (Z.b2z (negb (x mod 2^16 =? 0)))).
  { apply (compute _ _ H 99521 1 831 429 (VExprUniOp VUniOr (join 16 8 hi lo)) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. change (ev d st (join 16 8 hi lo) = value 16 x) in E. unfold ev in E. rewrite E.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (x mod 2^16 =? 0))))) =
      value 1 (Z.b2z (negb (x mod 2^16 =? 0)))).
    destruct (x mod 2^16 =? 0);reflexivity. }
  rewrite (proj2 (get _ _ H 99521 1 831 429 ltac:(vm_compute;auto))),No in V.
  destruct (x mod 2^16 =? 0) eqn:Q;[|discriminate V]. apply Z.eqb_eq in Q.
  rewrite <- (Z.mod_pow2_bits_low x 16 0 ltac:(lia)),Q in Bit.
  change (0 <= word st 215646 < 2) in W.
  assert (T : word st 215646 = 0 \/ word st 215646 = 1) by lia.
  destruct T as [T|T]; [exact T|rewrite T in Bit;discriminate].
Qed.
Lemma clear :
  PhysicalGuard.active st -> word st 208728 = 0 -> word st 99521 = 0 ->
  F 215609 = false.
Proof.
  intros A I N. pose proof (NpcFetch.normal_fetch d st H A I N) as Fetch.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as Y.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as Q.
  assert (V : B 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) (proj1 A)).
  pose proof (gate_and _ _ H 215624 830 393 209125 215609 _ _ ltac:(vm_compute;reflexivity)
    Y (tap_bit _ _ H 215609 829 884 ltac:(vm_compute;auto))) as X.
  pose proof (gate_and _ _ H 215635 830 873 104581 215624 _ _ ltac:(vm_compute;reflexivity) V X) as P.
  pose proof (gate_drop _ _ H 215646 831 154 208728 215635 _ _ ltac:(vm_compute;reflexivity) Q P) as W.
  pose proof (ReadRoute.bit_value _ _ _ _ W) as E.
  unfold flag at 1 2 3 in E. rewrite I,Fetch,(no_align_fault N) in E. exact (eq_sym E).
Qed.
Lemma check k p n q sq t pt nt u pu nu :
  row_at cells p n = Some (assignment k 1 (VExprCond (node q) (node t) (node u))) ->
  row_at cells pt nt = Some (assignment t 1 (VExprCond (node sq) (node u) (RV.lit 1 1))) ->
  located pu nu u 1 -> forall x y, B q x -> B sq y -> F k = false ->
  F u = false /\ (x = true -> y = true).
Proof.
  intros T U P x y X Y C. pose proof (tap_bit _ _ H _ _ _ P) as A.
  assert (O : G 1 (RV.lit 1 1) (Z.b2z true)) by (split;[cbn;lia|reflexivity]).
  pose proof (ReadTree.select_bit d st H _ _ _ _ _ _ _ _ true U Y (ReadTree.good_bit _ _ _ _ A) O) as J.
  pose proof (ReadRoute.bit_value _ _ _ _ (ReadRoute.logic_mux _ _ H _ _ _ _ _ _ _ _ _ T X J A)) as E.
  rewrite E in C. destruct x,y,(F u);try discriminate C;split;congruence.
Qed.
Lemma cascade k p n q c t pt nt r pr nr u pu nu :
  row_at cells p n = Some (assignment k 1 (VExprCond (node q) (node t) (node u))) ->
  row_at cells pt nt = Some (assignment t 1 (VExprCond (node c) (node r) (node u))) ->
  row_at cells pr nr = Some (assignment r 1 (VExprCond (node 215170) (node u) (RV.lit 1 1))) ->
  located pu nu u 1 -> forall x y, B q x -> B c y -> F k = false ->
  F u = false /\ (x = true -> y = true -> F 215170 = true).
Proof.
  intros T U V P x y X Y C. pose proof (tap_bit _ _ H _ _ _ P) as A.
  assert (O : G 1 (RV.lit 1 1) (Z.b2z true)) by (split;[cbn;lia|reflexivity]).
  pose proof (ReadTree.select_bit d st H _ _ _ _ _ _ _ _ true V
    (tap_bit _ _ H 215170 478 199 ltac:(vm_compute;auto)) (ReadTree.good_bit _ _ _ _ A) O) as J.
  pose proof (ReadRoute.logic_mux _ _ H _ _ _ _ _ _ _ _ _ U Y J A) as Z0.
  pose proof (ReadRoute.bit_value _ _ _ _ (ReadRoute.logic_mux _ _ H _ _ _ _ _ _ _ _ _ T X Z0 A)) as E.
  rewrite E in C. destruct x,y,(F 215170),(F u);try discriminate C;split;congruence.
Qed.
End Run.
End SeqFault.
