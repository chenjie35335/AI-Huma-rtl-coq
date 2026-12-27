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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
Module StateNextBase.
(* Lane seven completes the prefix of the existing x0 argument. *)
Definition lane7 := Chain 7
  (L 58063 217 49) (L 173868 221 250) (L 173869 316 65) (L 173870 221 251)
  (L 173871 322 763) (L 359806 325 211) (L 359804 221 570) (L 234219 847 897)
  (L 234211 847 889) (L 173897 13 370) (L 173898 57 2) (L 173879 110 478) (L 358722 156 488).
Lemma checked7 : table lane7 (bank lane6).
Proof. vm_compute; repeat constructor; discriminate. Qed.
Lemma x0 start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  word (fst (snapshots (S j))) 358722 = 0.
Proof.
  intro Legal.
  destruct (DutEdge.at_edge _ _ _ _ Legal) as [a [J U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ Legal)) as [d [H [A B]]].
  destruct (Frame.at_edge _ _ _ _ Legal) as [f F].
  destruct (B _ _ _ Retire.reset_row) as [z [Z V]].
  destruct (bool1 z Z) as [r ->].
  assert (Reset : rd d (fst (snapshots j)) 2 = value 1 (Z.b2z r)) by exact (eq_trans (A _ _ _ Retire.reset_row) V).
  pose proof (ReadZero.zero_after _ _ _ _ Legal 7%nat ltac:(lia)) as X.
  rewrite ReadLanes.zero_entry in X by lia.
  change (word (fst (snapshots (S j))) 358723 = 0) in X.
  destruct (typed _ _ F 133 775 358723 32 ltac:(vm_compute;auto)) as [P [x [_ E]]].
  assert (Prev : rd f (fst (snapshots (S j))) (id (bank lane6)) = value 32 0).
  { unfold word in X. rewrite E in X. change (x=0) in X. subst x. exact (eq_trans P E). }
  pose proof (advance _ _ _ _ _ H F J U r Reset _ _ checked7 Prev) as Y.
  change (rd f (fst (snapshots (S j))) 358722 = value 32 0) in Y.
  unfold word. rewrite (WbBase.observed_pin _ _ _ _ _ Y). reflexivity.
Qed.

Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Definition full w e P :=
  exists x, good d st w e x /\ (x = 2^w-1 <-> P).
Lemma pair w n a b P Q :
  0<w -> 0<n<2^32 ->
  full w a P -> full n b Q ->
  full (w+n) (join (w+n) n a b) (P /\ Q).
Proof.
  intros W N [x [[X E1] A]] [y [[Y E2] B]].
  exists (parts x y w n). pose proof (join_value d st _ _ _ _ _ _ W N E1 E2) as E0.
  assert (R : parts x y w n = x*2^n+y) by (apply Done.joined;lia).
  split; [split;[rewrite R,Z.pow_add_r by lia;nia|exact E0]|].
  rewrite <- A, <- B, R, Z.pow_add_r by lia. split; [intros; split|intros [-> ->]]; nia.
Qed.

Lemma reduce e P :
  full 32 e P ->
  row_at cells 160 554 = Some (eqn 174724 (VExprUniOp VUniAnd e)) ->
  exists b, PhysicalGuard.read d st 174724 b /\ (b = true <-> P).
Proof.
  intros [x [[X A] J]] R. exists (szNormS (Build_SZ x 32 false) =? -1). split.
  - apply (compute _ _ H _ _ _ _ _ _ R). unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits].
    unfold ev in A. rewrite A.
    change (value 1 (Z.land ((Z.b2z (szNormS (Build_SZ x 32 false) =? -1) mod 2) mod 2) 1) =
      value 1 (Z.b2z (szNormS (Build_SZ x 32 false) =? -1))).
    destruct (_ =? -1);reflexivity.
  - rewrite <- J,Z.eqb_eq.
    change ((x mod 2^32 + 2147483648) mod 4294967296 - 2147483648 = -1 <-> x = 4294967295).
    rewrite (Z.mod_small _ _ X). change (0<=x<4294967296) in X.
    pose proof (Z.mod_pos_bound (x+2147483648) 4294967296 ltac:(lia)).
    pose proof (Z.div_mod (x+2147483648) 4294967296 ltac:(lia)). lia.
Qed.

Lemma compare k p n a b x y :
  row_at cells p n = Some (eqn k (test a b)) ->
  good d st 32 a x -> good d st 32 b y ->
  full 1 (node k) (x=y).
Proof.
  intros T [B A] [C D]. exists (Z.b2z (x =? y)). split.
  - split; [destruct (x =? y);cbn;lia|].
    apply (compute _ _ H _ _ _ _ _ _ T).
    unfold ev,test,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite A,D.
    change (value 1 (Z.land ((Z.b2z (x mod 2^32 =? y mod 2^32) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? y))).
    rewrite (Z.mod_small _ _ B), (Z.mod_small _ _ C). destruct (x=?y); reflexivity.
  - rewrite <- (Z.eqb_eq x y). destruct (x=?y);cbn;intuition discriminate.
Qed.

Lemma tap32 k p n : located p n k 32 -> good d st 32 (node k) (word st k).
Proof.
  intro L. exact (good_tap d st H 32 (Tap k 32 None p n) ltac:(lia) (conj L eq_refl)).
Qed.
Lemma check k n a pa na b pb nb :
  row_at cells 158 n = Some (eqn k (test (node a) (node b))) ->
  located pa na a 32 -> located pb nb b 32 ->
  full 1 (node k) (word st a = word st b).
Proof. intros T A B. exact (compare k _ _ _ _ _ _ T (tap32 _ _ _ A) (tap32 _ _ _ B)). Qed.

Lemma check_zero :
  full 1 (node 173899) (word st 358722 = 0).
Proof.
  apply (compare 173899 158 198 (node 358722) (RV.lit 32 0) _ _ ltac:(vm_compute;reflexivity)).
  - exact (tap32 358722 156 488 ltac:(vm_compute;auto)).
  - split; [cbn;lia|reflexivity].
Qed.
End Circuit.
End StateNextBase.
