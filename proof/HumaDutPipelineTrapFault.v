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
From Huma Require Import HumaDutModeNextCause HumaDutFaultVector.
Module PipelineTrapFault.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation R := (rd d st).
Local Notation G := (Select.good d st).
Local Notation pin := (NpcFault.pin d st H).
Lemma idle: word st 99521=0 -> ModeNextCause.exception st=0 /\ flag st 215646=false.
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
  assert (V : R 99521 = value 1 (Z.b2z (negb (x mod 2^16 =? 0)))).
  { apply (compute _ _ H 99521 1 831 429 (VExprUniOp VUniOr (join 16 8 hi lo)) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. change (ev d st (join 16 8 hi lo) = value 16 x) in E. unfold ev in E. rewrite E.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (x mod 2^16 =? 0))))) =
      value 1 (Z.b2z (negb (x mod 2^16 =? 0)))).
    destruct (x mod 2^16 =? 0);reflexivity. }
  rewrite (proj2 (get _ _ H 99521 1 831 429 ltac:(vm_compute;auto))),No in V.
  destruct (x mod 2^16 =? 0) eqn:Q;[|discriminate V]. apply Z.eqb_eq in Q.
  assert (F:forall n v, (n<16)%nat ->
    0<=v<2^1 /\ (forall j, 0<=j<1 -> Z.testbit x (j + 2*8 - (Z.of_nat n + 1)*1) = Z.testbit v j) ->
    (v =? 1)=false).
  { intros n v B [W Bit]. specialize (Bit 0 ltac:(lia)).
    rewrite <- (Z.mod_pow2_bits_low x 16 (0+2*8-(Z.of_nat n+1)*1) ltac:(lia)),Q,Z.bits_0 in Bit by lia.
    change (0<=v<2) in W. assert (v=0 \/ v=1) by lia. destruct H0 as [->| ->];[reflexivity|discriminate]. }
  unfold ModeNextCause.exception,flag.
  rewrite (F 0%nat _ ltac:(lia) (Bits 0%nat (word st 213766) eq_refl)).
  rewrite (F 2%nat _ ltac:(lia) (Bits 2%nat (word st 213686) eq_refl)).
  rewrite (F 3%nat _ ltac:(lia) (Bits 3%nat (word st 224154) eq_refl)).
  rewrite (F 4%nat _ ltac:(lia) (Bits 4%nat (word st 214139) eq_refl)).
  rewrite (F 6%nat _ ltac:(lia) (Bits 6%nat (word st 214080) eq_refl)).
  rewrite (F 7%nat _ ltac:(lia) (Bits 7%nat (word st 214000) eq_refl)).
  rewrite (F 9%nat _ ltac:(lia) (Bits 9%nat (word st 213889) eq_refl)).
  rewrite (F 11%nat _ ltac:(lia) (Bits 11%nat (word st 213830) eq_refl)).
  rewrite (F 12%nat _ ltac:(lia) (Bits 12%nat (word st 224209) eq_refl)).
  rewrite (F 13%nat _ ltac:(lia) (Bits 13%nat (word st 224069) eq_refl)).
  rewrite (F 14%nat _ ltac:(lia) (Bits 14%nat (word st 224101) eq_refl)).
  rewrite (F 15%nat _ ltac:(lia) (Bits 15%nat (word st 215646) eq_refl)).
  split;reflexivity.
Qed.
Lemma zero k p n : located p n k 1 -> flag st k=false -> word st k=0.
Proof.
 intros P G0. pose proof (proj1 (get d st H _ _ _ _ P)) as B.
 change (0<=word st k<2) in B. unfold flag in G0. apply Z.eqb_neq in G0. lia.
Qed.
Theorem exact:flag st 99521=true <-> ModeNextCause.exception st<>0 \/ flag st 215646=true.
Proof.
 split.
 - intro T. unfold ModeNextCause.exception.
   destruct (flag st 224209) eqn:F224209;[left;discriminate|].
   destruct (flag st 224154) eqn:F224154;[left;discriminate|].
   destruct (flag st 224101) eqn:F224101;[left;discriminate|].
   destruct (flag st 224069) eqn:F224069;[left;discriminate|].
   destruct (flag st 215646) eqn:F215646;[right;reflexivity|].
   destruct (flag st 214139) eqn:F214139;[left;discriminate|].
   destruct (flag st 214080) eqn:F214080;[left;discriminate|].
   destruct (flag st 214000) eqn:F214000;[left;discriminate|].
   destruct (flag st 213889) eqn:F213889;[left;discriminate|].
   destruct (flag st 213830) eqn:F213830;[left;discriminate|].
   destruct (flag st 213766) eqn:F213766;[left;discriminate|].
   destruct (flag st 213686) eqn:F213686;[left;discriminate|].
   pose proof (FaultVector.clear d st H
    (zero 213766 830 389 ltac:(vm_compute;auto) F213766)
    (zero 213686 830 388 ltac:(vm_compute;auto) F213686)
    (zero 224154 190 106 ltac:(vm_compute;auto) F224154)
    (zero 214139 247 369 ltac:(vm_compute;auto) F214139)
    (zero 214080 247 368 ltac:(vm_compute;auto) F214080)
    (zero 214000 247 367 ltac:(vm_compute;auto) F214000)
    (zero 213889 828 788 ltac:(vm_compute;auto) F213889)
    (zero 213830 828 787 ltac:(vm_compute;auto) F213830)
    (zero 224209 246 101 ltac:(vm_compute;auto) F224209)
    (zero 224069 824 595 ltac:(vm_compute;auto) F224069)
    (zero 224101 193 304 ltac:(vm_compute;auto) F224101)
    (zero 215646 831 154 ltac:(vm_compute;auto) F215646)
   ) as G0. unfold flag in T. rewrite G0 in T. discriminate.
 - intro X. destruct (flag st 99521) eqn:T;[reflexivity|].
   destruct (idle (zero 99521 831 429 ltac:(vm_compute;auto) T)). destruct X;congruence.
Qed.
End Circuit.
End PipelineTrapFault.
