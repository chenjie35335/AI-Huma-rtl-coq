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
From Huma Require Import HumaDutPtwNextLineCheck0 HumaDutPtwNextLineCheck1 HumaDutPtwNextLineCheck2
  HumaDutPtwNextLineCheck3 HumaDutPtwNextLineRead HumaDutPtwNextOneHot HumaDutPtwNextLayout
  HumaDutPtwNextRows HumaDutPtwNextCache HumaDutPtwNextThreshold HumaDutPtwNextTranslated HumaDutCsrIrq.
Module PtwLineHit.
Import PtwLine PtwLineRead PtwLineCheck.
Lemma check n : (n<64)%nat -> checks n.
Proof.
  destruct PtwLineCheck0.block as (A0&A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11&A12&A13&A14&A15).
  destruct PtwLineCheck1.block as (B0&B1&B2&B3&B4&B5&B6&B7&B8&B9&B10&B11&B12&B13&B14&B15).
  destruct PtwLineCheck2.block as (C0&C1&C2&C3&C4&C5&C6&C7&C8&C9&C10&C11&C12&C13&C14&C15).
  destruct PtwLineCheck3.block as (D0&D1&D2&D3&D4&D5&D6&D7&D8&D9&D10&D11&D12&D13&D14&D15).
  do 64 (destruct n;[intro;assumption|]);lia.
Qed.
Lemma lookup d st q : observed d st -> PtwRows.hit st=Some q ->
  word st 159992=content st (Z.to_nat (PtwCache.idx q)).
Proof.
  intros H F. pose proof (proj1 (PtwLayout.member _ (PtwLayout.selected_in _ _ _ F))) as N.
  pose proof (chain _ _ H _ N (proj2 (PtwOneHot.selected _ _ _ H F)) check 63%nat ltac:(lia)) as V.
  rewrite (proj2 (Z.leb_le (PtwCache.idx q) (Z.of_nat 63)) ltac:(lia)) in V.
  exact (MatchFtqBus.same _ _ _ _ _ V).
Qed.
Theorem hit d st q : observed d st -> flag st 177152=false -> PtwRows.hit st=Some q ->
  PtwThreshold.payload st=content st (Z.to_nat (PtwCache.idx q)).
Proof.
  intros H X Q.
  pose proof (tap_bit _ _ H 160006 156 334 ltac:(vm_compute;auto)) as A.
  pose proof (CsrIrq.lor _ _ H 177152 393 171 160006 329870 _ _ ltac:(vm_compute;reflexivity)
     A (tap_bit _ _ H 329870 391 749 ltac:(vm_compute;auto))) as B.
  rewrite (ReadRoute.bit_value _ _ _ _ B),orb_false_iff in X. rewrite (proj1 X) in A.
  pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H 160008 406 679 29 160006
    (ArbBus.expr PtwTranslated.request) (node 159992) false _ (word st 159992)
    ltac:(vm_compute;reflexivity) ltac:(lia) A (ArbBus.evaluate d st PtwTranslated.request H
      ltac:(vm_compute;repeat constructor;discriminate))
    (PhysicalPc.get _ _ H 159992 29 403 381 ltac:(vm_compute;auto)))) as P.
  exact (eq_trans P (lookup _ _ _ H Q)).
Qed.
End PtwLineHit.
