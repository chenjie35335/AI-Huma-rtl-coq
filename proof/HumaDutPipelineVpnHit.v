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
From Huma Require Import HumaDutPtwNextLineHit HumaDutPtwNextLineArray HumaDutStqWrite
  HumaDutWalkNextBarePhase HumaDutPtwNextLineMask.
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutPtwNextLineLayout HumaDutPtwNextLineSource HumaDutPtwNextLineRefill
  HumaDutPtwNextWrite HumaDutPtwNextArray HumaDutPtwNextMask HumaDutPtwNextRecent HumaDutPtwNextPpn
  HumaDutMatchDiagTrace HumaDutMatchFtqEdge HumaDutPrfEdge HumaDutStq HumaDutPtwNextRefill.
From Huma Require Import HumaDutWalkNextBareTrace HumaDutPtwNextLineWrite HumaDutPtwNextOneHot HumaDutPtwNextPayload
  HumaDutPtwNextCanonical HumaDutPtwNextIwalk HumaDutInput HumaDutRetire.
From Huma Require Import HumaDutPtwNextLineHistory HumaDutPipelineVpnLayout HumaDutPipelineItlbGate HumaDutPtwNextHot.
From Huma Require Import HumaDutPipelineVpnGate HumaDutPtwNextDirect.
Module PipelineVpnHit.
Import PipelineItlbGate PipelineVpnLayout PipelineVpnGate Bus.
Lemma neq d st k p n e f x y :
  observed d st ->
  row_at cells p n=Some (assignment k 1 (VExprBinOp VBinNEq e f)) ->
  good d st 10 e x -> good d st 10 f y ->
  PhysicalGuard.read d st k (negb (x=?y)).
Proof.
  intros H T [X A] [Y C]. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,C. rewrite A,C.
  change (value 1 (Z.land ((Z.b2z (negb ((x mod 2^10) =? (y mod 2^10))) mod 2) mod 2) 1) =
    value 1 (Z.b2z (negb (x =? y)))).
  rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). destruct (x =? y); reflexivity.
Qed.
Lemma compare d st y a b v:observed d st -> check y a b v -> flag st (key y)=true ->
 bitSlice (pick st 20 v) 10 20=bitSlice (word st 158937) 10 20.
Proof.
 intros H [T [C [B [V O]]]].
 pose proof (neq _ _ _ _ _ _ _ _ _ H C (good_tap _ _ H 10 (high v) ltac:(lia) V)
   (good_tap _ _ H 10 (high req) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))) as K.
 pose proof (ReadTree.select_bit _ _ H _ _ _ _ _ _ _ false _ T K
   ltac:(split;[cbn;lia|reflexivity]) (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H _ _ _ B))) as X.
 rewrite (ReadRoute.bit_value _ _ _ _ X).
 destruct (pick st 10 (high v)=?pick st 10 (high req)) eqn:P;[|discriminate].
 apply Z.eqb_eq in P. unfold pick at 1. rewrite O. exact (fun _=>P).
Qed.
Lemma early d st:observed d st -> flag st 160006=true ->
 bitSlice (word st 262132) 10 20=bitSlice (word st 158937) 10 20.
Proof.
 intros H A. exact (compare _ _ _ _ _ _ H direct (proj2 (PtwDirect.hit _ _ H 160006 156 334 159372 330098 133 604 124 448
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A))).
Qed.
Lemma cell d st i:observed d st -> (i<64)%nat ->
 Z.testbit (ArbBus.val st PtwHot.hits) (Z.of_nat i)=true -> bitSlice (content st i) 10 20=bitSlice (word st 158937) 10 20.
Proof.
 intros H I. pose proof (gate i I) as G. pose proof (pin i I) as Z. destruct (gates i) as [x y].
 destruct G as (A&B&C&D&F).
 rewrite <-(Reclaim.extract _ (Z.of_nat i) ltac:(lia)).
 pose proof (ArbBus.slice d st PtwHot.hits (Z.of_nat i) 1 (Some x) H (proj1 PtwHot.layout) ltac:(lia) ltac:(lia)
    ltac:(rewrite (proj2 PtwHot.layout);lia) A) as U.
 change (bitSlice (ArbBus.val st PtwHot.hits) (Z.of_nat i) (Z.of_nat i+1)=pick st 1 x) in U. rewrite U.
 pose proof (PtwNext.land _ _ H _ _ _ _ _ _ _ B (RobFlags.bit_at _ _ H _ C)
    (tap_bit _ _ H _ _ _ D)) as V.
 cbn [fst snd] in F,V. unfold pick at 1. rewrite F. change (flag st (key x)=true -> bitSlice (content st i) 10 20=bitSlice (word st 158937) 10 20). rewrite (ReadRoute.bit_value _ _ _ _ V).
 intros M. pose proof (proj1 (andb_true_iff _ _) M) as P.
 exact (compare _ _ _ _ _ _ H Z (proj2 P)).
Qed.
Lemma selected d st q:observed d st -> PtwRows.hit st=Some q ->
 bitSlice (content st (Z.to_nat (PtwCache.idx q))) 10 20=bitSlice (word st 158937) 10 20.
Proof.
 intros H F. pose proof (proj1 (PtwLayout.member _ (PtwLayout.selected_in _ _ _ F))) as N.
 pose proof (PtwOneHot.marked _ _ _ F ltac:(lia)) as A.
 rewrite (proj1 (PtwHot.circuit _ _ H)),Z.land_spec in A. apply andb_true_iff in A.
 replace (PtwCache.idx q) with (Z.of_nat (Z.to_nat (PtwCache.idx q))) in * by lia.
 rewrite Nat2Z.id. apply (cell _ _ (Z.to_nat (PtwCache.idx q)) H ltac:(lia)). exact (proj1 A).
Qed.
End PipelineVpnHit.

