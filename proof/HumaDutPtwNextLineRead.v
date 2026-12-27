From Coq Require Import btauto.Btauto.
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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutCapture HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextLine.
From Huma Require Import HumaDutPtwNextLineCheck.
Module PtwLineRead.
Import MatchFtqBus ArbBus PtwLine.
Definition content st n := val st (fields n).
Definition lit st n := Z.testbit (word st 159859) (Z.of_nat n).
Lemma expanded st n :
  val st (copies n) = if lit st n then 2^29-1 else 0.
Proof.
  assert (W:0<=pick st 1 (which n)<2) by (pose proof (bitSlice_bounds (Z.of_nat n) (Z.of_nat n+1)
    (word st 159859)) as X;replace (Z.max 0 (Z.of_nat n+1-Z.of_nat n)) with 1 in X by lia;exact X).
  assert (E:lit st n = (pick st 1 (which n)=?1)).
  { symmetry. exact (Reclaim.extract _ (Z.of_nat n) ltac:(lia)). }
  rewrite E. unfold copies. cbn [val repeat_bit].
  assert (B:pick st 1 (which n)=0 \/ pick st 1 (which n)=1) by lia.
  destruct B as [X|X];rewrite X;reflexivity.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma selected n : (n<64)%nat -> PtwLineCheck.checks n ->
  good d st 29 (ReadZero.op (lane (row n))) (if lit st n then content st n else 0).
Proof.
  intros N T. destruct (PtwLineCheck.ports _ N T) as [[A _] F].
  pose proof (ArbBus.evaluate d st _ H (fields_ok _ F)) as V.
  pose proof (ArbBus.evaluate d st _ H (mask_ok n N)) as W.
  change (good d st 29 (ArbBus.expr (fields n)) (content st n)) in V.
  change (good d st 29 (ArbBus.expr (copies n)) (val st (copies n))) in W.
  rewrite expanded in W.
  pose proof (wiring d st H _ _ _ _ _ _ A ltac:(lia)
    (clear_bits d st 29 ltac:(lia) _ _ _ _ V W)) as G.
  destruct (lit st n).
  - change (2^29-1) with (Z.ones 29) in G.
    rewrite Z.land_ones,(Z.mod_small _ _ (proj1 V)) in G by lia. exact G.
  - rewrite Z.land_0_r in G. exact G.
Qed.
Variable j:Z.
Hypotheses (J:0<=j<64)
   (Mask:forall i,0<=i<64 -> Z.testbit (word st 159859) i=(i=?j))
   (C:forall n,(n<64)%nat -> PtwLineCheck.checks n).
Lemma chain n : (n<64)%nat ->
  good d st 29 (ReadZero.op (top (row n)))
    (if j<=?Z.of_nat n then content st (Z.to_nat j) else 0).
Proof.
  induction n as [|n IH];intro N;pose proof (selected _ N (C _ N)) as X.
  - unfold lit in X. rewrite Mask in X by lia. change (ReadZero.op (top (row 0))) with (ReadZero.op (lane (row 0))).
    destruct (Z.eq_dec j 0) as [->|D];[exact X|].
    rewrite (proj2 (Z.leb_gt j (Z.of_nat O)) ltac:(lia)). rewrite (proj2 (Z.eqb_neq (Z.of_nat O) j) ltac:(lia)) in X. exact X.
  - specialize (IH ltac:(lia)). pose proof (proj2 (proj1 (PtwLineCheck.ports _ N (C _ N)))) as T.
    pose proof (wiring d st H _ 29 _ _ _ _ T ltac:(lia)
       (set_bits d st 29 ltac:(lia) _ _ _ _ IH X)) as W.
    unfold lit in W. rewrite Mask in W by lia.
    destruct (Z.leb_spec j (Z.of_nat n)), (Z.eqb_spec (Z.of_nat (S n)) j),
      (Z.leb_spec j (Z.of_nat (S n)));try lia;rewrite ?Z.lor_0_l,?Z.lor_0_r in W;try exact W.
    replace (Z.to_nat j) with (S n) by lia. exact W.
Qed.
End Run.
End PtwLineRead.
