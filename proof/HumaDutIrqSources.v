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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic HumaDutIrqTarget HumaDutTrapPriority HumaDutWbBase.
From Huma Require Import HumaCsr HumaCsrChecker HumaDutCauseCode HumaDutIrqEnabled
  HumaDutIrqAllow HumaDutIrqCandidates HumaDutIrqPack HumaDutIrqDeleg HumaDutEdge.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
Local Open Scope Z_scope.
Module IrqSources.
Import IrqAllow IrqEnabled IrqCandidates.
Definition mg st := gate (gm st) (source_m (enabled st)).
Definition sg st := gate (gs st) (source_s (enabled st)).
Definition u st := gate (gm st) (HumaCsr.split (source_s (enabled st)) (source_s (deleg st)) false).
Definition dg st := gate (gs st) (HumaCsr.split (source_s (enabled st)) (source_s (deleg st)) true).
Definition domain st := irq_domain (mg st) (u st) (sg st).
Definition dut_event st := dut_irq (mg st) (sg st).
Definition spec_event st := spec_irq (mg st) (u st) (dg st).
Definition eligible st i := candidate_bit (word st 235487) i && candidate_bit (word st 235486) i.
Lemma field st i : 0 <= i < 32 -> Z.testbit 0xaaa i = true ->
  candidate_bit (enabled st) i = eligible st i.
Proof.
  intros I T. unfold eligible,candidate_bit,enabled.
  rewrite !Z.mod_pow2_bits_low,!Z.land_spec,T,andb_true_r by lia. reflexivity.
Qed.
Lemma no_m_deleg st i : IrqDeleg.valid st -> 0 <= i < 32 -> Z.testbit 0x222 i = false ->
  candidate_bit (word st 235491) i = false.
Proof.
  intros V I T. unfold candidate_bit. rewrite Z.mod_pow2_bits_low,<- V,Z.land_spec,T,andb_false_r by lia.
  reflexivity.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis V:IrqDeleg.valid st.
Local Notation B := (PhysicalGuard.read d st).
Definition mip := IrqPack.single 235487 32 848 846.
Definition mie := IrqPack.single 235486 32 848 845.
Definition mid := IrqPack.single 235491 32 848 850.
Lemma req k n i : 0<=i<32 ->
  row_at cells 8 n = Some (eqn k (VExprBinOp VBinBAnd (mip i) (mie i))) ->
  B k (eligible st i).
Proof.
  intros I R. exact (TrapLogic.band d st H _ _ _ _ _ _ _ R
    (tap _ _ H 235487 848 846 i ltac:(vm_compute;auto) I)
    (tap _ _ H 235486 848 845 i ltac:(vm_compute;auto) I)).
Qed.
Lemma pair im is0 a b c e f g h r na nb nc ne nf ng nh nr :
  0<=im<32 -> 0<=is0<32 -> Z.testbit 0x222 im = false ->
  row_at cells 8 na = Some (eqn a (VExprBinOp VBinBAnd (mip im) (mie im))) ->
  row_at cells 8 nb = Some (eqn b (VExprBinOp VBinBAnd (mip is0) (mie is0))) ->
  row_at cells 8 nc = Some (eqn c (VExprUniOp VUniNeg (RV.resize 1 (mid im)))) ->
  row_at cells 32 ne = Some (eqn e (VExprBinOp VBinBAnd (node a) (mid im))) ->
  row_at cells 32 nf = Some (PhysicalGuard.gate f a c) ->
  row_at cells 94 ng = Some (eqn g (VExprBinOp VBinBOr (node e) (node b))) ->
  row_at cells 94 nh = Some (PhysicalGuard.gate h f 56965) ->
  row_at cells 104 nr = Some (PhysicalGuard.gate r g 56969) ->
  flag st h = gm st && eligible st im /\ flag st r = gs st && eligible st is0.
Proof.
  intros I J N A B0 C E F G K R.
  pose proof (req _ _ _ I A) as M. pose proof (req _ _ _ J B0) as S.
  pose proof (tap _ _ H 235491 848 850 im ltac:(vm_compute;auto) I) as L.
  rewrite (no_m_deleg _ _ V I N) in L.
  pose proof (TrapLogic.inv _ _ H _ _ _ _ false C L) as X.
  pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ false E M L) as Y.
  pose proof (gate_and d st H _ _ _ _ _ _ _ F M X) as Z.
  pose proof (gate_or d st H _ _ _ _ _ _ _ G Y S) as P.
  destruct (IrqAllow.dut d st H) as [Q W].
  split.
  - rewrite (ReadRoute.bit_value _ _ _ _ (gate_and d st H _ _ _ _ _ _ _ K Z Q)).
    rewrite andb_true_r. apply andb_comm.
  - rewrite (ReadRoute.bit_value _ _ _ _ (gate_and d st H _ _ _ _ _ _ _ R P W)).
    rewrite andb_false_r. apply andb_comm.
Qed.
Theorem sources_match : CauseCode.m st = mg st /\ CauseCode.s st = sg st.
Proof.
  destruct (pair 3 1 56970 56972 56973 56971 56974 56976 56975 56977 906 907 913 438 441 722 725 629
    ltac:(lia) ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as [M1 S1].
  destruct (pair 7 5 56978 56981 56982 56980 56983 56985 56984 56986 908 909 914 439 442 723 726 630
    ltac:(lia) ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as [M2 S2].
  destruct (pair 11 9 56987 56989 56990 56988 56991 56993 56992 56994 910 911 915 440 443 724 727 631
    ltac:(lia) ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as [M3 S3].
  unfold CauseCode.m,CauseCode.s,mg,sg,gate,source_m,source_s. cbn [sw ti ex].
  rewrite M1,M2,M3,S1,S2,S3. rewrite !field by (first [lia|reflexivity]). split;reflexivity.
Qed.
Theorem pending : flag st 56995 = any (mg st) /\ flag st 56996 = any (sg st).
Proof.
  destruct sources_match as [M S]. rewrite <- M, <- S. exact (CauseCode.pending d st H).
Qed.
End Circuit.
Lemma agreement st : dut_event st = spec_event st <-> domain st = true.
Proof.
  exact (irq_agreement (source_m (enabled st)) (source_s (enabled st)) (source_s (deleg st))
    (gm st) (gs st) (global_enable _ _)).
Qed.
End IrqSources.
