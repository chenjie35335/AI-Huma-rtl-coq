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
From Huma Require Import HumaDutExLoadMaskCore HumaDutExLoadTree HumaDutExLoadBits
  HumaDutExLoadAudit HumaDutExLoadSteps HumaDutExLoadRob HumaDutExLoadTimeline
  HumaDutExLoadValue HumaDutStqWrite.
Module ExLoadUpdate.
Import ExLoadBits ExLoadAudit ExLoadSteps StqWrite.
Local Opaque ExLoadTree.shape.
Definition write st p o := match act p with
  | Clear _ => 0 | Write b => ExLoadValue.write st b o end.
Definition offset q o := ExLoadRob.start q + o.
Lemma equal x y q o w : 0 <= q < 128 -> ExLoadTimeline.supported o w ->
  (forall i, 0 <= i < 13312 -> covers q i = true -> test x i = test y i) ->
  cut x (offset q o) w = cut y (offset q o) w.
Proof.
  intros Q V R. unfold ExLoadTimeline.supported in V.
  assert (L:0<=ExLoadRob.start q /\ ExLoadRob.start q+104<=13312) by (unfold ExLoadRob.start;lia).
  unfold cut,offset. rewrite !bitSlice_alt by lia. unfold bitSlice'.
  replace (ExLoadRob.start q + o + w - (ExLoadRob.start q + o)) with w by lia.
  rewrite <- !Z.shiftr_div_pow2 by lia.
  apply Z.bits_inj. intro i. destruct (Z_lt_ge_dec i 0);[now rewrite !Z.testbit_neg_r by lia|].
  destruct (Z_lt_ge_dec i w);[|now rewrite !Z.mod_pow2_bits_high by lia].
  rewrite !Z.mod_pow2_bits_low,!Z.shiftr_spec by lia. apply R;[lia|].
  unfold covers. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt. lia.
Qed.
Lemma common a q i : covers q i = true -> covers a i = (a =? q).
Proof.
  unfold covers,ExLoadRob.start. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt.
  intro C. apply Bool.eq_true_iff_eq. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt,Z.eqb_eq. lia.
Qed.
Lemma zero q o w : 0<=q<128 -> ExLoadTimeline.supported o w -> cut 0 (offset q o) w = 0.
Proof.
  intros Q V. unfold ExLoadTimeline.supported in V. unfold cut,offset,ExLoadRob.start.
  rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_0_l,Z.mod_0_l by (apply Z.pow_nonzero;lia).
  reflexivity.
Qed.
Section Eval.
Variables d st : State.
Hypothesis H : observed d st.
Lemma negative m c : ExLoadMask.wired m ->
  drives c 13312 (invert (RV.resize 13312 (op (ExLoadMask.wide m)))) ->
  models d st 13312 (op c) (fun i => negb (covers (ExLoadMask.target st m) i)).
Proof.
  intros M C. apply (referenced _ _ H _ _ _ (width_of _ _ _ C)).
  exact (ExLoadBits.drive _ _ H _ 13312 _ _ ltac:(lia) C
    (inverted _ _ _ _ _ (sized _ _ 13312 _ _ ltac:(lia) (ExLoadBits.mask _ _ H _ M)))).
Qed.
Lemma updated x e p z q o w : valid x e p -> Select.good d st 13312 e z ->
  0<=q<128 -> ExLoadTimeline.supported o w ->
  cut (word st (id (fresh x))) (offset q o) w =
    if ExLoadMask.target st (selector p) =? q then write st p o else cut z (offset q o) w.
Proof.
  intros [M E] G Q V. pose proof (from_good _ _ _ _ _ G) as B.
  pose proof (ExLoadBits.mask _ _ H _ M) as K.
  unfold write. destruct (act p) as [c|b].
  - destruct E as [C D]. pose proof (ExLoadBits.drive _ _ H _ 13312 _ _ ltac:(lia) D
      (conjunction _ _ _ _ _ _ _ B (negative _ _ M C))) as T.
    destruct (_ =? q) eqn:R.
    + rewrite <- (zero _ _ _ Q V). apply equal;[exact Q|exact V|].
      intros i I U. rewrite (T i I), (common _ _ _ U),R,andb_false_r. unfold test. now rewrite Z.bits_0.
    + apply equal;[exact Q|exact V|]. intros i I U.
      rewrite (T i I),(common _ _ _ U),R. now rewrite andb_true_r.
  - destruct E as [C D]. pose proof (ArbBus.evaluate _ _ _ H (ExLoadTree.ready _ C)) as A.
    rewrite ExLoadTree.total in A. pose proof (from_good _ _ _ _ _ A) as F.
    pose proof (ExLoadBits.drive _ _ H _ 13312 _ _ ltac:(lia) D
      (disjunction _ _ _ _ _ _ _ (conjunction _ _ _ _ _ _ _ K F)
       (conjunction _ _ _ _ _ _ _ (inverted _ _ _ _ _ K) B))) as T.
    destruct (_ =? q) eqn:R.
    + rewrite <- (ExLoadValue.slice d st H _ _ _ _ C Q V). apply equal;[exact Q|exact V|].
      intros i I U. rewrite (T i I),(common _ _ _ U),R. cbn [andb negb]. now rewrite orb_false_r.
    + apply equal;[exact Q|exact V|]. intros i I U. rewrite (T i I),(common _ _ _ U),R. reflexivity.
Qed.
End Eval.
End ExLoadUpdate.
