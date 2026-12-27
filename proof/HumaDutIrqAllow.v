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
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic HumaDutIrqTarget HumaDutTrapPriority HumaDutWbBase.
From Huma Require Import HumaDutIrqPack HumaDutModeTrace HumaCsrChecker.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
Local Open Scope Z_scope.
Module IrqAllow.
Definition gm st := global_m (word st 235493) (word st 235490).
Definition gs st := global_s (word st 235493) (word st 235490).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation E := (ev d st).
Lemma tap k p n i :
  located p n k 32 -> 0<=i<32 ->
  E (IrqPack.single k 32 p n i) = value 1 (Z.b2z (candidate_bit (word st k) i)).
Proof.
  intros A I. unfold candidate_bit. rewrite Z.mod_pow2_bits_low by lia.
  exact (IrqPack.one d st H _ _ _ _ _ A I ltac:(lia)).
Qed.
Lemma modes k p n a b c pa na pb nb pc nc (dut:bool) :
  located p n k 2 ->
  row_at cells pa na = Some (eqn a (VExprBinOp (if dut then VBinNEq else VBinLt) (node k) (RV.lit 2 3))) ->
  row_at cells pb nb = Some (eqn b (VExprUniOp VUniNot (node k))) ->
  row_at cells pc nc = Some (eqn c (test (node k) (RV.lit 2 1))) ->
  B a (negb (word st k =? 3)) /\ B b (word st k =? 0) /\ B c (word st k =? 1).
Proof.
  intros L M Z0 S. destruct (PhysicalPc.get d st H _ _ _ _ L) as [N X]. unfold rd in X.
  assert (R : word st k=0 \/ word st k=1 \/ word st k=2 \/ word st k=3) by lia.
  split;[apply (compute _ _ H _ _ _ _ _ _ M)|split;[apply (compute _ _ H _ _ _ _ _ _ Z0)|apply (compute _ _ H _ _ _ _ _ _ S)]].
  all: unfold test,ev,node,RV.resize,RV.cast;cbn [evalExpr];rewrite X;
    destruct R as [-> | [-> | [-> | ->]]];destruct dut;reflexivity.
Qed.
Lemma op k p n a b x y (isOr dut:bool) :
  row_at cells p n = Some (eqn k (VExprBinOp
    (if isOr then if dut then VBinLOr else VBinBOr else if dut then VBinLAnd else VBinBAnd) a b)) ->
  E a = value 1 (Z.b2z x) -> E b = value 1 (Z.b2z y) ->
  B k (if isOr then x || y else x && y).
Proof.
  intros T X Y. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite X,Y.
  destruct isOr,dut,x,y;reflexivity.
Qed.
Lemma dut :
  B 56965 (gm st) /\ B 56969 (gs st).
Proof.
  destruct (modes 235493 848 852 56964 56966 56967 8 890 8 891 8 892 true
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity)) as [M [U S]].
  pose proof (tap 235490 848 849 3 ltac:(vm_compute;auto) ltac:(lia)) as A.
  pose proof (tap 235490 848 849 1 ltac:(vm_compute;auto) ltac:(lia)) as F.
  pose proof (op 56968 32 418 (node 56967) (IrqPack.single 235490 32 848 849 1) _ _ false true ltac:(vm_compute;reflexivity) S F) as G.
  split.
  - exact (op 56965 32 417 (node 56964) (IrqPack.single 235490 32 848 849 3) _ _ true true ltac:(vm_compute;reflexivity) M A).
  - exact (op 56969 94 705 (node 56966) (node 56968) _ _ true true ltac:(vm_compute;reflexivity) U G).
Qed.
Lemma reference :
  B 208527 (global_m (word st 232776) (word st 232778)) /\ B 208637 (global_s (word st 232776) (word st 232778)).
Proof.
  destruct (modes 232776 846 810 208516 213928 208616 11 66 11 69 11 67 false
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity)) as [M [U S]].
  pose proof (tap 232778 846 812 3 ltac:(vm_compute;auto) ltac:(lia)) as A.
  pose proof (tap 232778 846 812 1 ltac:(vm_compute;auto) ltac:(lia)) as F.
  pose proof (op 208617 42 279 (node 208616) (IrqPack.single 232778 32 846 812 1) _ _ false false ltac:(vm_compute;reflexivity) S F) as G.
  split.
  - exact (op 208527 42 276 (node 208516) (IrqPack.single 232778 32 846 812 3) _ _ true false ltac:(vm_compute;reflexivity) M A).
  - exact (op 208637 94 946 (node 213928) (node 208617) _ _ true false ltac:(vm_compute;reflexivity) U G).
Qed.
End Circuit.
Theorem captured start env snapshots j d :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  observed d st -> PhysicalGuard.read d st 208527 (gm old) /\ PhysicalGuard.read d st 208637 (gs old).
Proof.
  intros L old st H. destruct (ModeTrace.captured _ _ _ _ L) as [P [_ Q]].
  fold old st in P,Q. pose proof (reference _ _ H) as R. rewrite P,Q in R. exact R.
Qed.
End IrqAllow.
