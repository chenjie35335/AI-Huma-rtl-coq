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
From Huma Require Import HumaDutStqPack HumaDutStqWrite HumaDutExLoadRob HumaDutExLoadSteps
  HumaDutExLoadFlops HumaDutExLoadFields HumaDutExLoadRetire HumaDutExLoadOrder.
Module ExLoadTimeline.
Import StqPack ExLoadRob ExLoadSteps ExLoadOrder StqWrite.
Local Opaque array stages.
Definition reset st := negb (flag st PhysicalGuard.running) || flag st 89879.
Definition event st := if reset st then Some 0 else newest st stages.
Lemma cleared startState env snapshots j :
  DutTrace.legal startState env snapshots j ->
  let st := fst (snapshots j) in clear st = reset st.
Proof.
  intros L st. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A B]]].
  destruct (B _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  assert (I : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (A _ _ _ Retire.reset_row) V).
  assert (R : flag st PhysicalGuard.running = b).
  { destruct (Retire.reset_path _ _ b H I) as [_ T]. fold st in T.
    unfold flag,word. rewrite T. destruct b;reflexivity. }
  unfold clear,reset. rewrite R. apply (ReadRoute.bit_value d st).
  pose proof (ArbKill.invert d st H 194032 12 1238 2 b ltac:(vm_compute;reflexivity) I) as N.
  apply (compute _ _ H 176959 1 288 209 (VExprBinOp VBinLOr (node 194032) (node 89879))
    _ ltac:(vm_compute;reflexivity)).
  pose proof (tap_bit d st H 89879 287 110 ltac:(vm_compute;auto)) as F.
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in F,N.
  fold st. rewrite F,N. destruct (flag st 89879),b;reflexivity.
Qed.
Lemma packed st q o w :
  0 <= q < 128 -> 0 <= o -> 0 < w -> o+w <= 104 ->
  cut (pack st array) (start q+o) w = cut (item st q) o w.
Proof.
  intros Q O W B. assert (A:0 <= start q /\ start q + 104 <= 13312) by (unfold start;lia).
  unfold cut. rewrite !bitSlice_alt by lia. unfold bitSlice',item.
  replace (start q+o+w-(start q+o)) with w by lia.
  replace (o+w-o) with w by lia. rewrite <- !Z.shiftr_div_pow2 by lia.
  apply Z.bits_inj. intro k. destruct (Z_lt_ge_dec k 0).
  - now rewrite !Z.testbit_neg_r by lia.
  - destruct (Z_lt_ge_dec k w).
    + rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.shiftr_spec by lia.
      rewrite Z.mod_pow2_bits_low,Z.shiftr_spec,Z.mod_pow2_bits_low by lia. f_equal;lia.
    + now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
Definition supported o w := (o=38 /\ w=32) \/ (o=0 /\ w=6) \/ (o=6 /\ w=32).
Fixpoint replay (snapshots:nat->IFF) q o w j :=
  match j with
  | O => cut (item (fst (snapshots O)) q) o w
  | S k => match event (fst (snapshots k)) with
           | Some x => cut x (start q+o) w
           | None => replay snapshots q o w k end
  end.
Lemma tracks startState env snapshots j q o w :
  DutTrace.legal startState env snapshots j -> 0 <= q < 128 -> supported o w ->
  ExLoadFields.field snapshots j q o w = replay snapshots q o w j.
Proof.
  induction j as [|j IH];intros L Q S0;[reflexivity|].
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  cbn [ExLoadFields.field replay]. rewrite (ExLoadOrder.on_trace _ _ _ _ P).
  unfold ExLoadSteps.last. rewrite (cleared _ _ _ _ P). fold (event (fst (snapshots j))).
  destruct (event (fst (snapshots j)));[reflexivity|].
  rewrite <- (IH P Q S0),<- (ExLoadFields.projected _ _ _ _ _ _ _ P Q S0).
  apply packed;unfold supported in S0;lia.
Qed.
Definition read snapshots j i o w :=
  replay snapshots (ExLoadRetire.robno (fst (snapshots j)) i) o w j.
Theorem on_trace startState env snapshots j i o w :
  DutTrace.legal startState env snapshots j -> (i<8)%nat -> supported o w ->
  ExLoadFields.read snapshots j i o w = read snapshots j i o w.
Proof.
  intros L I V. exact (tracks _ _ _ _ _ _ _ L (proj1 (ExLoadRetire.on_trace _ _ _ _ _ L I)) V).
Qed.
End ExLoadTimeline.
