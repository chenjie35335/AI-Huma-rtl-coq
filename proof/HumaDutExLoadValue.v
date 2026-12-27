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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutStqWrite HumaDutExLoadRob HumaDutExLoadWidth
  HumaDutExLoadTree HumaDutExLoadTimeline.
Module ExLoadValue.
Import StqWrite ExLoadTree.
Local Opaque shape.
Definition write st p o := if o =? 38 then ExLoadWidth.paddr st (meta p)
  else if o =? 0 then ExLoadWidth.width st (meta p) else word st (id (raw p)).
Lemma split_size x i : 0<=i -> cut x i 6 = cut x (i+3) 3 * 8 + cut x i 3.
Proof.
  intro I. unfold cut. rewrite !bitSlice_alt by lia. unfold bitSlice'.
  replace (i+6-i) with 6 by lia. replace (i+3+3-(i+3)) with 3 by lia.
  replace (i+3-i) with 3 by lia. rewrite Z.pow_add_r by lia.
  rewrite <- Z.div_div by (try lia;apply Z.pow_nonzero;lia).
  set (a := x/2^i). change (a mod 64 = (a/8 mod 8)*8 + a mod 8).
  symmetry. apply Z.mod_unique with (q := a/8/8).
  - left. pose proof (Z.mod_pos_bound a 8 ltac:(lia)).
    pose proof (Z.mod_pos_bound (a/8) 8 ltac:(lia)). lia.
  - pose proof (Z.div_mod a 8 ltac:(lia)). pose proof (Z.div_mod (a/8) 8 ltac:(lia)). lia.
Qed.
Section Sample.
Variables d st : State.
Hypothesis H : observed d st.
Lemma piece p o w a : valid p -> 0<=o -> 0<w -> o+w<=13312 ->
  find shape o w = Some a ->
  cut (ArbBus.val st (vector p)) o w = ArbBus.read st w (src p a).
Proof.
  intros V O W B F. rewrite <- (total p) in B.
  exact (ArbBus.slice d st _ _ _ _ H (ready _ V) O W B (project _ _ _ _ _ F)).
Qed.
Lemma slice p q o w : valid p -> 0<=q<128 -> ExLoadTimeline.supported o w ->
  cut (ArbBus.val st (vector p)) (ExLoadRob.start q + o) w = write st p o.
Proof.
  intros V Q S. destruct (fields _ Q) as (L & U & D & A).
  set (j:=ExLoadRob.start q) in *.
  assert (B : 0<=j /\ j+104<=13312) by (unfold j,ExLoadRob.start;lia).
  destruct S as [[-> ->]|[[-> ->]|[-> ->]]].
  - exact (piece p (j+38) 32 PA V ltac:(lia) ltac:(lia) ltac:(lia) A).
  - rewrite Z.add_0_r,split_size by lia.
    rewrite (piece p j 3 Pad V ltac:(lia) ltac:(lia) ltac:(lia) L),
      (piece p (j+3) 3 Size V ltac:(lia) ltac:(lia) ltac:(lia) U).
    change (pick st 3 (t (ExLoadWidth.bytes (meta p)) 4 0) * 8 + 0 = write st p 0).
    rewrite Z.add_0_r. reflexivity.
  - exact (piece p (j+6) 32 Data V ltac:(lia) ltac:(lia) ltac:(lia) D).
Qed.
End Sample.
End ExLoadValue.
