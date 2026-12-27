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
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextAddress HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextSelect.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextPacked HumaDutPtwNextSelectCheck
  HumaDutWalkNextBarePhase HumaDutWalkNextBareIdle HumaDutPtwNextLookupRecords.
From Huma Require Import HumaDutPtwNextPpn HumaDutPtwNextResult HumaDutPtwNextPayload
  HumaDutPtwNextAligned HumaDutPtwNextObserved HumaDutPtwNextKeep HumaDutPtwNextValid
  HumaDutPtwNextPage HumaDutPtwNextDirect.
From Huma Require HumaWalkChecker.
From Huma Require Import HumaDutCsrIrq HumaDutPtwNextTranslated.
From Huma Require Import HumaDutPtwNextGate HumaDutPtwNextHit HumaDutPtwNextAccess HumaDutPtwNextPhysical.
From Huma Require HumaWalkChecker HumaPtw HumaPtwAccess.
From Huma Require Import HumaDutPtwNextRefFault.
From Huma Require Import HumaDutPtwNextHot HumaDutPtwNextCache HumaDutPtwNextLayout
  HumaDutPtwNextRows HumaDutPtwNextWays.
Module PtwOneHot.
Lemma least x i j : 0<=i<j -> Z.testbit x j=true -> Z.testbit (-x) j=true ->
  Z.testbit x i=false.
Proof.
  intros I X Y. apply Z.testbit_true in X,Y;try lia.
  set (z:=2^j) in *. assert (A:z>0) by (unfold z;apply Z.lt_gt;apply Z.pow_pos_nonneg;lia).
  pose proof (Z.div_mod x z ltac:(lia)) as P. pose proof (Z.div_mod (-x) z ltac:(lia)) as Q.
  pose proof (Z.mod_pos_bound x z ltac:(lia)). pose proof (Z.mod_pos_bound (-x) z ltac:(lia)).
  assert (S:-1<= x/z + -x/z <=0) by nia.
  pose proof (Z.div_mod (x/z) 2 ltac:(lia)). pose proof (Z.div_mod (-x/z) 2 ltac:(lia)).
  assert (T:x/z + -x/z=0) by lia.
  assert (U:x mod 2^j=0) by (fold z;nia).
  rewrite <- (Z.mod_pow2_bits_low x j i ltac:(lia)),U,Z.bits_0. reflexivity.
Qed.
Lemma marked st xs q : PtwCache.selected st xs=Some q -> 0<=PtwCache.idx q ->
  Z.testbit (word st 159859) (PtwCache.idx q)=true.
Proof.
  induction xs as [|h xs IH];[discriminate|]. cbn [PtwCache.selected].
  destruct (pick st 1 (PtwCache.mask h)=?1) eqn:K;[|exact IH].
  intro X. injection X as <-. intro J. change ((bitSlice (word st 159859) (PtwCache.idx h) (PtwCache.idx h+1)=?1)=true) in K.
  rewrite Reclaim.extract in K by lia. exact K.
Qed.
Lemma selected d st q : observed d st -> PtwRows.hit st=Some q ->
  flag st 159860=true /\ forall i,0<=i<64 -> Z.testbit (word st 159859) i=(i=?PtwCache.idx q).
Proof.
  intros H F. destruct (PtwHot.circuit _ _ H) as [E Y].
  pose proof (proj1 (PtwLayout.member _ (PtwLayout.selected_in _ _ _ F))) as N.
  pose proof (marked _ _ _ F ltac:(lia)) as A.
  rewrite E,Z.land_spec,Z.mod_pow2_bits_low in A by lia. apply andb_true_iff in A as [B C].
  split.
  - rewrite Y. apply negb_true_iff. apply Z.eqb_neq. intro Z0. rewrite Z0,Z.bits_0 in B. discriminate.
  - intros i I. rewrite E,Z.land_spec,Z.mod_pow2_bits_low by lia.
    destruct (Z.eqb_spec i (PtwCache.idx q)) as [->|D];[rewrite B,C;reflexivity|].
    destruct (Z.lt_ge_cases i (PtwCache.idx q)).
    + rewrite (least _ i (PtwCache.idx q) ltac:(lia) B C). reflexivity.
    + destruct (Z.testbit (ArbBus.val st PtwHot.hits) i) eqn:R;[|reflexivity].
      destruct (Z.testbit (-ArbBus.val st PtwHot.hits) i) eqn:T;[|reflexivity].
      pose proof (least _ (PtwCache.idx q) i ltac:(lia) R T). congruence.
Qed.
End PtwOneHot.
