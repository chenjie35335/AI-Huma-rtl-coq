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
From Huma Require Import HumaDutLoadCore HumaDutEdgeRetire HumaDutCsrReadonly.
Import LoadLogic CsrReadonly.
Module CsrWrite.
Definition hold st :=
  (write st 0x301 = true -> word st 323818 = word st 235483) /\
  (write st 0xf14 = true -> word st 323818 = word st 235482).
Definition mask32 k :=
  EdgeRetire.twice 16 (EdgeRetire.twice 8 (EdgeRetire.twice 4
    (EdgeRetire.twice 2 (EdgeRetire.twice 1 (node k))))).
Section Transfer.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation G := (good d st).
Local Notation E := (ev d st).
Lemma all_bits k :
  B k true -> E (mask32 k) = value 32 (2^32-1).
Proof.
  intro T. unfold ev,mask32,EdgeRetire.twice,join,RV.cast,node.
  cbn [evalExpr]. unfold PhysicalGuard.read in T. rewrite T. reflexivity.
Qed.
Lemma same k y : G 32 (node k) y -> word st k = y.
Proof.
  intros [_ X]. unfold ev,node in X. cbn [evalExpr] in X.
  unfold wfind,declfind in X. cbn [hpos] in X. destruct (haccessO d k);[|discriminate].
  change (sfind k st = value 32 y) in X. unfold word. now rewrite X.
Qed.
Lemma drive k p n e x :
  row_at cells p n = Some (assignment k 32 e) ->
  0 <= x < 2^32 -> E e = value 32 x -> G 32 (node k) x.
Proof.
  intros R X A. split; [exact X|]. apply (compute _ _ H _ _ _ _ _ _ R).
  exact (resize_same d st 32 e x ltac:(lia) X A).
Qed.
Lemma pass_mask k p n e m x :
  row_at cells p n = Some (assignment k 32 (VExprBinOp VBinBAnd e m)) ->
  G 32 e x -> E m = value 32 (2^32-1) -> G 32 (node k) x.
Proof.
  intros T [W X] M. apply (drive _ _ _ _ _ T W).
  unfold ev in *. cbn [evalExpr]. rewrite X,M.
  change (Sret (HMapBits (szBAnd (Build_SZ x 32 false) (Build_SZ (2^32-1) 32 false))) = value 32 x).
  now rewrite (mask 32 x ltac:(lia) W).
Qed.
Lemma clear_mask k p n e m x :
  row_at cells p n = Some (assignment k 32 (VExprBinOp VBinBAnd e m)) ->
  G 32 e x -> E m = value 32 0 -> G 32 (node k) 0.
Proof.
  intros T [_ X] M. apply (drive _ _ _ _ 0 T ltac:(lia)).
  unfold ev in *. cbn [evalExpr]. rewrite X,M.
  change (value 32 (Z.land ((x mod 2^32) mod 2^32) 0) = value 32 0).
  now rewrite Z.land_0_r.
Qed.
Lemma path g q a b c e f n1 n2 n3 n4 n5 x :
  row_at cells 309 n1 = Some (assignment a 32 (VExprBinOp VBinBAnd (node 323818) (mask32 g))) ->
  row_at cells 309 n2 = Some (assignment b 32 (VExprUniOp VUniNeg (RV.resize 32 (mask32 g)))) ->
  row_at cells 316 n3 = Some (assignment c 32 (VExprBinOp VBinBAnd (node q) (node b))) ->
  row_at cells 316 n4 = Some (assignment e 32 (VExprBinOp VBinBAnd (node a) (mask32 g))) ->
  row_at cells 322 n5 = Some (assignment f 32 (VExprBinOp VBinBOr (node c) (node e))) ->
  B g true -> G 32 (node q) x -> word st f = word st 323818.
Proof.
  intros T1 T2 T3 T4 T5 A Q.
  assert (W : G 32 (node 323818) (word st 323818)) by
    exact (good_tap _ _ H 32 (Tap 323818 32 None 198%nat 9%nat) ltac:(lia) ltac:(vm_compute;auto)).
  pose proof (all_bits _ A) as M.
  pose proof (pass_mask _ _ _ _ _ _ T1 W M) as Y.
  assert (N : G 32 (node b) 0).
  { apply (drive _ _ _ _ 0 T2 ltac:(lia)).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st). now rewrite M. }
  pose proof (clear_mask _ _ _ _ _ _ T3 Q (proj2 N)) as J.
  pose proof (pass_mask _ _ _ _ _ _ T4 Y M) as K.
  apply same. apply (drive _ _ _ _ _ T5 (proj1 W)).
  destruct J as [_ J]. destruct K as [_ K]. unfold ev. cbn [evalExpr]. fold (ev d st).
  rewrite J,K.
  change (value 32 (Z.lor 0 ((word st 323818 mod 2^32) mod 2^32)) = value 32 (word st 323818)).
  now rewrite Z.lor_0_l,Z.mod_mod,(Z.mod_small _ _ (proj1 W)) by lia.
Qed.
Lemma misa :
  write st 0x301 = true -> word st 57455 = word st 323818.
Proof.
  intro T.
  pose proof (CsrReadonly.select _ _ H 57301 952 769 ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (tap_bit _ _ H 57254 302 524 ltac:(vm_compute;auto)) as E.
  pose proof (gate_and _ _ H 57302 306 249 57254 57301 _ _
    ltac:(vm_compute;reflexivity) E A) as B1. unfold write in T. rewrite T in B1.
  apply (path 57302 235483 57451 57452 57453 57454 57455 59 60 17 16 724 (word st 235483));
    [vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| |].
  - exact B1.
  - exact (good_tap _ _ H 32 (Tap 235483 32 None 848%nat 842%nat) ltac:(lia) ltac:(vm_compute;auto)).
Qed.
Lemma hart :
  write st 0xf14 = true -> word st 57448 = word st 323818.
Proof.
  intro T.
  pose proof (CsrReadonly.select _ _ H 57299 951 3860 ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (tap_bit _ _ H 57254 302 524 ltac:(vm_compute;auto)) as E.
  pose proof (gate_and _ _ H 57300 306 248 57254 57299 _ _
    ltac:(vm_compute;reflexivity) E A) as B1. unfold write in T. rewrite T in B1.
  apply (path 57300 235482 57444 57445 57446 57447 57448 56 57 15 14 723 (word st 235482));
    [vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| |].
  - exact B1.
  - exact (good_tap _ _ H 32 (Tap 235482 32 None 848%nat 841%nat) ltac:(lia) ltac:(vm_compute;auto)).
Qed.
Theorem same_write : stable_pair st <-> hold st.
Proof.
  unfold stable_pair,unchanged,hold. split; intros [X Y];split;intro T.
  - rewrite <- (misa T). exact (X T).
  - rewrite <- (hart T). exact (Y T).
  - rewrite (misa T). exact (X T).
  - rewrite (hart T). exact (Y T).
Qed.
End Transfer.
End CsrWrite.
