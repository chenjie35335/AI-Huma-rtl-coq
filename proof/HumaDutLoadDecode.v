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

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.
Module LoadDecode.
Definition accepted st := negb (flag st 208728) && flag st 209125.
Definition store st := hit st 8227 || (hit st 4131 || hit st 35).
Definition load st := hit st 20483 || (hit st 16387 || (hit st 8195 || (hit st 4099 || hit st 3))).
Definition fault st := flag st 213849 || flag st 213711.
Definition memory st := accepted st && (store st || load st).
Definition writing st := accepted st && store st.
Definition failed st := memory st && fault st.
Definition enabled st := accepted st && load st && negb (fault st).
Definition size st :=
  if hit st 20483 then 16 else if hit st 16387 then 8 else if hit st 8195 then 32
  else if hit st 4099 then 16 else if hit st 3 then 8 else 0.
Definition raw_size st :=
  if hit st 8227 then 32 else if hit st 4131 then 16 else if hit st 35 then 8 else size st.
Definition allowed st := memory st && negb (writing st).
Definition active_size st := if allowed st then raw_size st else 0.
Lemma exclusive st : store st = true -> load st = false.
Proof.
  unfold store,load,hit. generalize (decode st mod 2^32). intro c.
  rewrite !orb_true_iff. intros [E|[E|E]]; apply Z.eqb_eq in E; subst; reflexivity.
Qed.
Lemma no_store st : enabled st = true -> store st = false.
Proof.
  unfold enabled. rewrite !andb_true_iff. intros [[_ L] _].
  destruct (store st) eqn:W; [rewrite (exclusive st W) in L;discriminate|reflexivity].
Qed.
Lemma on_size st : enabled st = true -> active_size st = size st.
Proof.
  intro E. pose proof (no_store _ E) as S.
  unfold enabled in E. rewrite !andb_true_iff in E. destruct E as [[A L] _].
  unfold active_size,allowed,memory,writing,raw_size. rewrite A,S,L.
  unfold store in S. rewrite !orb_false_iff in S. destruct S as [X [Y Z0]]. now rewrite X,Y,Z0.
Qed.
Section Logic.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation G := (good d st).
Lemma decode_paths :
  PhysicalGuard.active st ->
  B 209290 (memory st) /\ B 213086 (writing st) /\ B 7237 (failed st) /\
  B 100077 (enabled st) /\ G 7 (node 100027) (active_size st) /\
  G 7 (node 209380) (if accepted st then raw_size st else 0).
Proof.
  intros [A _].
  assert (X104581 : B 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A).
  pose proof (tap_bit _ _ H 208728 160%nat 14%nat ltac:(vm_compute;auto)) as X208728.
  pose proof (tap_bit _ _ H 209125 191%nat 81%nat ltac:(vm_compute;auto)) as X209125.
  pose proof (tap_bit _ _ H 213849 828%nat 353%nat ltac:(vm_compute;auto)) as X213849.
  pose proof (tap_bit _ _ H 213711 828%nat 675%nat ltac:(vm_compute;auto)) as X213711.
  pose proof (decode_eq _ _ H 209169 198%nat 102%nat 8227 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209169.
  pose proof (decode_eq _ _ H 209176 198%nat 103%nat 4131 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209176.
  pose proof (decode_eq _ _ H 209190 198%nat 104%nat 35 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209190.
  pose proof (decode_eq _ _ H 209193 198%nat 105%nat 20483 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209193.
  pose proof (decode_eq _ _ H 209204 198%nat 106%nat 16387 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209204.
  pose proof (decode_eq _ _ H 209215 198%nat 107%nat 8195 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209215.
  pose proof (decode_eq _ _ H 209216 198%nat 108%nat 4099 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209216.
  pose proof (decode_eq _ _ H 209231 198%nat 109%nat 3 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209231.
  pose proof (gate_or _ _ H 209239 217%nat 140%nat 209216 209231 _ _ ltac:(vm_compute;reflexivity) X209216 X209231) as X209239.
  pose proof (gate_or _ _ H 209240 221%nat 660%nat 209215 209239 _ _ ltac:(vm_compute;reflexivity) X209215 X209239) as X209240.
  pose proof (gate_or _ _ H 209245 246%nat 94%nat 209204 209240 _ _ ltac:(vm_compute;reflexivity) X209204 X209240) as X209245.
  pose proof (gate_or _ _ H 209250 247%nat 361%nat 209193 209245 _ _ ltac:(vm_compute;reflexivity) X209193 X209245) as X209250.
  pose proof (gate_or _ _ H 209263 250%nat 393%nat 209190 209250 _ _ ltac:(vm_compute;reflexivity) X209190 X209250) as X209263.
  pose proof (gate_or _ _ H 209264 251%nat 340%nat 209176 209263 _ _ ltac:(vm_compute;reflexivity) X209176 X209263) as X209264.
  pose proof (gate_or _ _ H 209265 266%nat 175%nat 209169 209264 _ _ ltac:(vm_compute;reflexivity) X209169 X209264) as X209265.
  pose proof (gate_and _ _ H 209278 267%nat 719%nat 209125 209265 _ _ ltac:(vm_compute;reflexivity) X209125 X209265) as X209278.
  pose proof (gate_and _ _ H 209287 268%nat 143%nat 104581 209278 _ _ ltac:(vm_compute;reflexivity) X104581 X209278) as X209287.
  pose proof (gate_drop _ _ H 209290 268%nat 519%nat 208728 209287 _ _ ltac:(vm_compute;reflexivity) X208728 X209287) as X209290.
  pose proof (gate_or _ _ H 213041 217%nat 139%nat 209176 209190 _ _ ltac:(vm_compute;reflexivity) X209176 X209190) as X213041.
  pose proof (gate_or _ _ H 213049 221%nat 659%nat 209169 213041 _ _ ltac:(vm_compute;reflexivity) X209169 X213041) as X213049.
  pose proof (gate_and _ _ H 213059 246%nat 93%nat 209125 213049 _ _ ltac:(vm_compute;reflexivity) X209125 X213049) as X213059.
  pose proof (gate_and _ _ H 213074 247%nat 360%nat 104581 213059 _ _ ltac:(vm_compute;reflexivity) X104581 X213059) as X213074.
  pose proof (gate_drop _ _ H 213086 250%nat 392%nat 208728 213074 _ _ ltac:(vm_compute;reflexivity) X208728 X213074) as X213086.
  change (B 209290 (negb (flag st 208728) && (flag st 209125 &&
    (hit st 8227 || (hit st 4131 || (hit st 35 || load st)))))) in X209290.
  rewrite (orb_assoc _ _ (load st)), (orb_assoc _ _ (load st)), andb_assoc in X209290.
  change (B 209290 (memory st)) in X209290.
  change (B 213086 (negb (flag st 208728) && (flag st 209125 && store st))) in X213086.
  rewrite andb_assoc in X213086. change (B 213086 (writing st)) in X213086.
  split; [exact X209290|]. split; [exact X213086|].
  pose proof (gate_or _ _ H 7233 828%nat 784%nat 213849 213711 _ _ ltac:(vm_compute;reflexivity) X213849 X213711) as X7233.
  pose proof (gate_and _ _ H 7234 828%nat 895%nat 209290 7233 _ _ ltac:(vm_compute;reflexivity) X209290 X7233) as X7234.
  pose proof (gate_and _ _ H 7235 829%nat 304%nat 104581 7234 _ _ ltac:(vm_compute;reflexivity) X104581 X7234) as X7235.
  pose proof (gate_drop _ _ H 7237 829%nat 878%nat 208728 7235 _ _ ltac:(vm_compute;reflexivity) X208728 X7235) as X7237.
  assert (F : B 7237 (failed st)).
  { revert X7237. unfold failed,memory,accepted,fault.
    destruct (flag st 208728); cbn;auto. }
  split; [exact F|]. split.
  pose proof (gate_neg _ _ H 18873 830%nat 386%nat 7237 _ ltac:(vm_compute;reflexivity) F) as X18873.
  pose proof (gate_drop _ _ H 99412 830%nat 866%nat 213086 18873 _ _ ltac:(vm_compute;reflexivity) X213086 X18873) as X99412.
  pose proof (gate_and _ _ H 99468 831%nat 147%nat 209290 99412 _ _ ltac:(vm_compute;reflexivity) X209290 X99412) as X99468.
  pose proof (gate_and _ _ H 99984 831%nat 423%nat 104581 99468 _ _ ltac:(vm_compute;reflexivity) X104581 X99468) as X99984.
  pose proof (gate_drop _ _ H 100077 832%nat 203%nat 208728 99984 _ _ ltac:(vm_compute;reflexivity) X208728 X99984) as X100077.
  { revert X100077. unfold enabled,failed,writing,memory,accepted.
    generalize (exclusive st). generalize (store st) (load st) (fault st).
    destruct (flag st 208728), (flag st 209125); intros [] [] [] J; cbn;auto;
      specialize (J eq_refl);discriminate. }
  pose proof (mux _ _ H 209305 217%nat 141%nat 7 209231 (RV.lit 7 8) (RV.lit 7 0) _ 8 0
    ltac:(vm_compute;reflexivity) ltac:(lia) X209231 ltac:(split;[change (0 <= 8 < 128);lia|reflexivity]) ltac:(split;[change (0 <= 0 < 128);lia|reflexivity])) as X209305.
  pose proof (mux _ _ H 209310 221%nat 661%nat 7 209216 (RV.lit 7 16) (node 209305) _ 16 _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209216 ltac:(split;[change (0 <= 16 < 128);lia|reflexivity]) X209305) as X209310.
  pose proof (mux _ _ H 209315 246%nat 95%nat 7 209215 (RV.lit 7 32) (node 209310) _ 32 _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209215 ltac:(split;[change (0 <= 32 < 128);lia|reflexivity]) X209310) as X209315.
  pose proof (mux _ _ H 209331 247%nat 362%nat 7 209204 (RV.lit 7 8) (node 209315) _ 8 _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209204 ltac:(split;[change (0 <= 8 < 128);lia|reflexivity]) X209315) as X209331.
  pose proof (mux _ _ H 209333 250%nat 394%nat 7 209193 (RV.lit 7 16) (node 209331) _ 16 _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209193 ltac:(split;[change (0 <= 16 < 128);lia|reflexivity]) X209331) as X209333.
  pose proof (mux _ _ H 209338 251%nat 341%nat 7 209190 (RV.lit 7 8) (node 209333) _ 8 _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209190 ltac:(split;[change (0 <= 8 < 128);lia|reflexivity]) X209333) as X209338.
  pose proof (mux _ _ H 209354 266%nat 176%nat 7 209176 (RV.lit 7 16) (node 209338) _ 16 _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209176 ltac:(split;[change (0 <= 16 < 128);lia|reflexivity]) X209338) as X209354.
  pose proof (mux _ _ H 209357 267%nat 720%nat 7 209169 (RV.lit 7 32) (node 209354) _ 32 _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209169 ltac:(split;[change (0 <= 32 < 128);lia|reflexivity]) X209354) as X209357.
  change (G 7 (node 209357) (raw_size st)) in X209357.
  pose proof (mux _ _ H 209363 268%nat 144%nat 7 209125 (node 209357) (RV.lit 7 0) _ _ 0
    ltac:(vm_compute;reflexivity) ltac:(lia) X209125 X209357 ltac:(split;[change (0 <= 0 < 128);lia|reflexivity])) as X209363.
  pose proof (mux _ _ H 209378 268%nat 520%nat 7 104581 (node 209363) (RV.lit 7 0) _ _ 0
    ltac:(vm_compute;reflexivity) ltac:(lia) X104581 X209363 ltac:(split;[change (0 <= 0 < 128);lia|reflexivity])) as X209378.
  pose proof (mux _ _ H 209380 269%nat 638%nat 7 208728 (RV.lit 7 0) (node 209378) _ 0 _
    ltac:(vm_compute;reflexivity) ltac:(lia) X208728 ltac:(split;[change (0 <= 0 < 128);lia|reflexivity]) X209378) as X209380.
  pose proof (mux _ _ H 99428 270%nat 468%nat 7 213086 (RV.lit 7 0) (node 209380) _ 0 _
    ltac:(vm_compute;reflexivity) ltac:(lia) X213086 ltac:(split;[change (0 <= 0 < 128);lia|reflexivity]) X209380) as X99428.
  pose proof (mux _ _ H 99482 277%nat 137%nat 7 209290 (node 99428) (RV.lit 7 0) _ _ 0
    ltac:(vm_compute;reflexivity) ltac:(lia) X209290 X99428 ltac:(split;[change (0 <= 0 < 128);lia|reflexivity])) as X99482.
  pose proof (mux _ _ H 99990 278%nat 699%nat 7 104581 (node 99482) (RV.lit 7 0) _ _ 0
    ltac:(vm_compute;reflexivity) ltac:(lia) X104581 X99482 ltac:(split;[change (0 <= 0 < 128);lia|reflexivity])) as X99990.
  pose proof (mux _ _ H 100027 279%nat 556%nat 7 208728 (RV.lit 7 0) (node 99990) _ 0 _
    ltac:(vm_compute;reflexivity) ltac:(lia) X208728 ltac:(split;[change (0 <= 0 < 128);lia|reflexivity]) X99990) as X100027.
  split.
  - revert X100027. unfold active_size,allowed,writing,memory,accepted,raw_size,size.
    destruct (flag st 208728), (flag st 209125), (store st), (load st); cbn;auto.
  - revert X209380. unfold accepted.
    destruct (flag st 208728), (flag st 209125); exact (fun H => H).
Qed.
Lemma decode_logic :
  PhysicalGuard.active st ->
  B 209290 (memory st) /\ B 213086 (writing st) /\ B 7237 (failed st) /\
  B 100077 (enabled st) /\ G 7 (node 100027) (active_size st).
Proof.
  intro A. destruct (decode_paths A) as (M & W & F & E & T & _).
  exact (conj M (conj W (conj F (conj E T)))).
Qed.
End Logic.
End LoadDecode.
