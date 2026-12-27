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
Import LoadLogic.
Module ModeNextFault.
(* Bit 2 of the exact 16-bit exception vector is the illegal instruction
   fault. Preserve all other bits symbolically, including concurrent faults. *)
Definition hi := Select.tree 1 (node 213766) (RV.lit 1 0) (node 213686) (node 224154)
  (node 214139) (RV.lit 1 0) (node 214080) (node 214000).
Definition lo := Select.tree 1 (RV.lit 1 0) (node 213889) (RV.lit 1 0) (node 213830)
  (node 224209) (node 224069) (node 224101) (node 215646).
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation R := (rd d st).
Local Notation G := (Select.good d st).
Lemma pin k p n : located p n k 1 -> G 1 (node k) (word st k).
Proof. intro P. exact (get _ _ H _ _ _ _ P). Qed.
Lemma no_illegal : word st 99521 = 0 -> word st 224069 = 0.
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
  destruct (Bits 13%nat (word st 224069) eq_refl) as [W Bit].
  specialize (Bit 0 ltac:(lia)).
  change (Z.testbit x 2 = Z.testbit (word st 224069) 0) in Bit.
  assert (V : R 99521 = value 1 (Z.b2z (negb (x mod 2^16 =? 0)))).
  { apply (compute _ _ H 99521 1 831 429 (VExprUniOp VUniOr (join 16 8 hi lo)) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. change (ev d st (join 16 8 hi lo) = value 16 x) in E. unfold ev in E. rewrite E.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (x mod 2^16 =? 0))))) =
      value 1 (Z.b2z (negb (x mod 2^16 =? 0)))).
    destruct (x mod 2^16 =? 0);reflexivity. }
  rewrite (proj2 (get _ _ H 99521 1 831 429 ltac:(vm_compute;auto))),No in V.
  destruct (x mod 2^16 =? 0) eqn:Q;[|discriminate V]. apply Z.eqb_eq in Q.
  rewrite <- (Z.mod_pow2_bits_low x 16 2 ltac:(lia)),Q in Bit.
  change (0 <= word st 224069 < 2) in W.
  assert (T : word st 224069 = 0 \/ word st 224069 = 1) by lia.
  destruct T as [T|T]; [exact T|rewrite T in Bit;discriminate].
Qed.
End Circuit.
End ModeNextFault.
