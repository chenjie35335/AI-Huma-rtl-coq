From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
Module FtqPcIndex.
Definition tag n := Tap 57950 147 (Some (if n =? 6 then 79 else 76)) 217 42.
Definition addr st n := pick st n (tag n).
Definition inv n := VExprUniOp VUniNeg (RV.resize (n+1)
  (join (n+1) n (RV.lit 1 0) (tap_expr n (tag n)))).
Definition upper k n := VExprPriSelectConstRange (node k) (RV.num n) (RV.num n).
Definition bound k n := VExprBinOp VBinGe (sign (node k)) (sign (RV.lit (n+1) (2^n))).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma decode n x : n=3 \/ n=6 -> 0<=x<2^n ->
  ev d st (tap_expr n (tag n)) = value n x ->
  ev d st (RV.resize (n+1) (inv n)) = value (n+1) (2^(n+1)-1-x).
Proof.
  intros N X A. unfold ev,inv,join,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite A.
  assert (K : x = Z.of_nat (Z.to_nat x)) by lia.
  rewrite K. remember (Z.to_nat x) as i.
  destruct N as [-> | ->].
  - change (0<=x<8) in X. do 8 (destruct i;[reflexivity|]);lia.
  - change (0<=x<64) in X. do 64 (destruct i;[reflexivity|]);lia.
Qed.
Lemma valid k n x : n=3 \/ n=6 -> 0<=x<2^n ->
  rd d st k = value (n+1) (2^(n+1)-1-x) ->
  ev d st (low k n) = value n (2^n-1-x) /\ ev d st (upper k n) = value 1 1 /\
  ev d st (RV.resize 1 (bound k n)) = value 1 1.
Proof.
  intros N X A. unfold ev,low,upper,bound,sign,RV.resize,RV.cast,node. cbn [evalExpr].
  unfold rd in A. rewrite A.
  assert (K : x = Z.of_nat (Z.to_nat x)) by lia.
  rewrite K. remember (Z.to_nat x) as i.
  destruct N as [-> | ->].
  - change (0<=x<8) in X. do 8 (destruct i;[repeat split|]);lia.
  - change (0<=x<64) in X. do 64 (destruct i;[repeat split|]);lia.
Qed.
Record port := Port { index : link; allowed : link; raw : link; mid : link; result : link; fill : Z; pos : nat }.
Definition shift n w bank p := VExprBinOp VBinShr bank (VExprBinOp VBinMul (low (id (index p)) n) (RV.num w)).
Definition wired n w bank p :=
  drives (index p) (n+1) (inv n) /\
  drives (allowed p) 1 (bound (id (index p)) n) /\
  drives (raw p) w (shift n w bank p) /\
  drives (mid p) w (VExprCond (op (allowed p)) (op (raw p)) (node (fill p))) /\
  drives (result p) w (VExprCond (upper (id (index p)) n) (op (mid p)) (node (fill p + 1))) /\
  input_at (fill p) 0 (pos p) /\ input_at (fill p + 1) 0 (S (pos p)).
Lemma address n : n=3 \/ n=6 -> 0<=addr st n<2^n.
Proof.
  intro N. assert (J : proper n (tag n)) by (destruct N as [->| ->];vm_compute;repeat constructor;discriminate).
  exact (proj1 (good_tap d st H n _ ltac:(lia) J)).
Qed.
Lemma access n w bank p x : n=3 \/ n=6 -> 0<w -> wired n w bank p -> routed d st ->
  0<=x<2^w ->
  (ev d st (low (id (index p)) n) = value n (2^n-1-addr st n) ->
    ev d st (RV.resize w (shift n w bank p)) = value w x) ->
  good d st w (op (result p)) x.
Proof.
  intros N W (I & C & X & M & Y & T & F) U B A.
  assert (J : proper n (tag n)) by (destruct N as [->| ->];vm_compute;repeat constructor;discriminate).
  destruct (good_tap _ _ H n _ ltac:(lia) J) as [R E].
  pose proof (compute _ _ H _ _ _ _ _ _ I (decode _ _ N R E)) as D.
  destruct (valid _ _ _ N R D) as [Q [G L]].
  pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
  pose proof (compute _ _ H _ _ _ _ _ _ X (A Q)) as Raw.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M W B K Raw (U _ _ _ T)) as Mid.
  exact (conj B (mux_value _ _ H _ _ _ _ _ _ _ _ Y W B G Mid (U _ _ _ F))).
Qed.
End Circuit.
End FtqPcIndex.
