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
From Huma Require Import HumaDutFtqPcBank HumaDutFtqPcIndex HumaDutFtqPcRead HumaDutRobDoneIssueData.
Import FtqPcBank FtqPcIndex FtqPcRead.
Module NpcDeepIndex.
Section Ports.
Variable tag: Z -> tap.
Definition addr st n := pick st n (tag n).
Definition inv n := VExprUniOp VUniNeg (RV.resize (n+1)
  (join (n+1) n (RV.lit 1 0) (tap_expr n (tag n)))).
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
Definition wired n w bank p :=
  drives (index p) (n+1) (inv n) /\
  drives (allowed p) 1 (bound (id (index p)) n) /\
  drives (raw p) w (shift n w bank p) /\
  drives (mid p) w (VExprCond (op (allowed p)) (op (raw p)) (node (fill p))) /\
  drives (result p) w (VExprCond (upper (id (index p)) n) (op (mid p)) (node (fill p + 1))) /\
  input_at (fill p) 0 (pos p) /\ input_at (fill p + 1) 0 (S (pos p)).
Hypothesis proper_tag : forall n, n=3 \/ n=6 -> proper n (tag n).
Lemma address n : n=3 \/ n=6 -> 0<=addr st n<2^n.
Proof.
  intro N. assert (J : proper n (tag n)) by (exact (proper_tag n N)).
  exact (proj1 (good_tap d st H n _ ltac:(lia) J)).
Qed.
Lemma access n w bank p x : n=3 \/ n=6 -> 0<w -> wired n w bank p -> routed d st ->
  0<=x<2^w ->
  (ev d st (low (id (index p)) n) = value n (2^n-1-addr st n) ->
    ev d st (RV.resize w (shift n w bank p)) = value w x) ->
  good d st w (op (result p)) x.
Proof.
  intros N W (I & C & X & M & Y & T & F) U B A.
  assert (J : proper n (tag n)) by (exact (proper_tag n N)).
  destruct (good_tap _ _ H n _ ltac:(lia) J) as [R E].
  pose proof (compute _ _ H _ _ _ _ _ _ I (decode _ _ N R E)) as D.
  destruct (valid _ _ _ _ _ N R D) as [Q [G L]].
  pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
  pose proof (compute _ _ H _ _ _ _ _ _ X (A Q)) as Raw.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M W B K Raw (U _ _ _ T)) as Mid.
  exact (conj B (mux_value _ _ H _ _ _ _ _ _ _ _ Y W B G Mid (U _ _ _ F))).
Qed.
End Circuit.
End Ports.
Section Data.
Variable tag: Z -> tap.
Hypothesis proper_tag : forall n, n=3 \/ n=6 -> proper n (tag n).
Variables d st:State.
Hypothesis H:observed d st.
Definition pc := nth (Z.to_nat (addr tag st 6*8 + addr tag st 3)) (contents st) 0.
Lemma port_value p q z :
  routed d st -> ev d st vector = value 16384 z ->
  wired tag 6 256 vector p -> wired tag 3 32 (op (result p)) q ->
  good d st 32 (op (result q)) (cell z (addr tag st 6) (addr tag st 3)).
Proof.
  intros U V P Q.
  pose proof (address tag d st H proper_tag 6 (or_intror eq_refl)) as A.
  pose proof (address tag d st H proper_tag 3 (or_introl eq_refl)) as B.
  assert (W:0<=row z (addr tag st 6)<2^256) by (apply Z.mod_pos_bound;lia).
  pose proof (access tag d st H proper_tag 6 256 vector p (row z (addr tag st 6)) (or_intror eq_refl) ltac:(lia) P U W (read_row d st p _ _ _ A V)) as R.
  apply (access tag _ _ H proper_tag 3 32 _ q _ (or_introl eq_refl) ltac:(lia) Q U).
  - apply Z.mod_pos_bound;lia.
  - intro I. apply (FetchLine.shift d st (op (result p)) (low (id (index q)) 3) (row z (addr tag st 6)) (7-addr tag st 3) R). split;[change (0<=addr tag st 3<8) in B;change (0<=7-addr tag st 3<8);lia|exact I].
Qed.
Theorem read p q : routed d st -> wired tag 6 256 vector p -> wired tag 3 32 (op (result p)) q ->
  word st (id (result q)) = pc.
Proof.
  intros U P Q. destruct (packed_vector d st H) as [_ [L [z [V T]]]].
  pose proof (address tag d st H proper_tag 6 (or_intror eq_refl)) as A.
  pose proof (address tag d st H proper_tag 3 (or_introl eq_refl)) as B.
  change (0<=addr tag st 6<64) in A. change (0<=addr tag st 3<8) in B.
  assert (N : nth_error (contents st) (Z.to_nat (addr tag st 6*8+addr tag st 3)) = Some pc).
  { apply nth_error_nth'. lia. }
  destruct (T _ _ N) as [Y X].
  pose proof (unpack _ _ _ _ A B Y X) as W.
  pose proof (proj2 (port_value _ _ _ U V P Q)) as M.
  rewrite W in M.
  change (rd d st (id (result q)) = value 32 pc) in M.
  unfold word. rewrite (WbBase.observed_pin _ _ _ _ _ M). reflexivity.
Qed.
End Data.
End NpcDeepIndex.
