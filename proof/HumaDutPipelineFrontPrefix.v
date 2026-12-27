From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard
  HumaDutFrame HumaDutStore HumaDutBus HumaDutReadZero HumaDutSelect HumaDutLoadCore
  HumaDutStqWrite HumaDutRobFlags HumaDutReadRoute HumaDutReadTree HumaDutCsrIrq
  HumaDutArbBus HumaDutWalkNextBareGroup HumaDutWalkNextIqLine
  HumaDutNpcDeepJalIqPins HumaDutNpcDeepJalIqAbsent HumaDutNpcDeepJalIqGroup.
From coqutil.Z Require Import BitOps.
Import ListNotations Frame NativeStore Bus Select LoadLogic.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Module PipelineFrontPrefix.
Import NpcDeepJalIqPins.
Lemma channel l : 0<=l<8 ->
  ReadZero.id (en (path l))=WalkGroup.lane (Z.to_nat l).
Proof.
  intros B. unfold path. remember (Z.to_nat l) as i.
  do 8 (destruct i;[reflexivity|]);lia.
Qed.
Section Sample.
Variables d st:State.
Hypothesis H:observed d st.

(* In the generated RV32 g_word branch a single-word response enables
   lane zero only. Otherwise the carry of the five-bit word index
   determines where the cache line ends. *)
Lemma enabled i : (i<8)%nat ->
  flag st (WalkGroup.other i) =
    if flag st 159123 then Nat.eqb i 0 else negb (pick st 1 (WalkLine.top i)=?1).
Proof.
  intro I. destruct (WalkLine.table _ I) as [T [A B]].
  assert (V:proper 1 (WalkLine.top i)).
  { unfold proper,WalkLine.top. cbn [key size offset page index].
    split;[unfold located;rewrite T;split;reflexivity|lia]. }
  assert (F:PhysicalGuard.read d st (WalkLine.inside_id i) (negb (pick st 1 (WalkLine.top i)=?1))).
  { pose proof (RobFlags.bit_at _ _ H _ V) as X. apply (compute _ _ H _ _ _ _ _ _ A).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in X. rewrite X.
    destruct (pick st 1 (WalkLine.top i)=?1);reflexivity. }
  assert (C:good d st 1 (RV.lit 1 (Z.b2z (Nat.eqb i 0))) (Z.b2z (Nat.eqb i 0))).
  { destruct (Nat.eqb i 0);split;try reflexivity;cbn;lia. }
  exact (ReadRoute.bit_value _ _ _ _ (ReadTree.select_bit _ _ H _ _ _ _ _ _ _ (Nat.eqb i 0) _ B
    (tap_bit _ _ H 159123 190 125 ltac:(vm_compute;auto)) C (ReadTree.good_bit _ _ _ _ F))).
Qed.

Lemma earlier i j : (i<8)%nat -> (j<=i)%nat ->
  flag st (WalkGroup.other i)=true -> flag st (WalkGroup.other j)=true.
Proof.
  intros I J X. assert (K:(j<8)%nat) by lia.
  pose proof (WalkLine.in_line _ _ H _ I X) as B.
  rewrite (enabled _ I) in X. rewrite (enabled _ K). destruct (flag st 159123).
  - apply Nat.eqb_eq in X. apply Nat.eqb_eq. lia.
  - change (negb (bitSlice (word st (WalkLine.idx j)) 4 5 =? 1)=true).
    rewrite (WalkLine.index_value _ _ H _ K),bitSlice_alt by lia. unfold bitSlice'.
    pose proof (proj1 (good_tap _ _ H 4 WalkLine.pc ltac:(lia)
      ltac:(vm_compute;repeat constructor;discriminate))) as P.
    change (negb ((pick st 4 WalkLine.pc+Z.of_nat j)/16 mod 2 =? 1)=true).
    rewrite Z.div_small by lia. reflexivity.
Qed.

Lemma bit_value l : 0<=l<8 ->
  StqWrite.cut (NpcDeepJalIqGroup.source st) (264+l) 1 =
    Z.b2z (flag st 159120 && flag st (WalkGroup.other (Z.to_nat l))).
Proof.
  intro B. assert (I:(Z.to_nat l<8)%nat) by lia.
  destruct (WalkGroup.checks _ I) as (_ & J & p & n & Y).
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ J
    (tap_bit _ _ H 159120 482 383 ltac:(vm_compute;auto)) (tap_bit _ _ H _ _ _ Y)) as X.
  assert (W:ArbBus.width NpcDeepJalIqGroup.group=617) by reflexivity.
  refine (eq_trans (ArbBus.slice d st _ (264+l) 1 _ H NpcDeepJalIqGroup.group_valid
    ltac:(lia) ltac:(lia) ltac:(rewrite W;lia) (NpcDeepJalIqAbsent.field_en _ B)) _).
  change (word st (ReadZero.id (en (path l))) = Z.b2z (flag st 159120 && flag st (WalkGroup.other (Z.to_nat l)))).
  rewrite (channel _ B). unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ X)). reflexivity.
Qed.
End Sample.
Theorem source d st l u : observed d st -> 0<=l<8 -> 0<=u<=l ->
  StqWrite.cut (NpcDeepJalIqGroup.source st) (264+l) 1=1 ->
  StqWrite.cut (NpcDeepJalIqGroup.source st) (264+u) 1=1.
Proof.
  intros H B U. rewrite (bit_value d st H l B),(bit_value d st H u ltac:(lia)).
  destruct (flag st 159120);[|discriminate].
  destruct (flag st (WalkGroup.other (Z.to_nat l))) eqn:F;[|discriminate].
  rewrite (earlier d st H (Z.to_nat l) (Z.to_nat u) ltac:(lia) ltac:(lia) F). reflexivity.
Qed.
End PipelineFrontPrefix.

