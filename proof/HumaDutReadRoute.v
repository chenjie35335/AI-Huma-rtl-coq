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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode HumaDutReadZero HumaDutReadTree HumaDutReadTree15 HumaDutReadTree20.
Module ReadRoute.
Import Bus ReadZero ReadTree LoadLogic Select.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st 5).
Local Notation B := (PhysicalGuard.read d st).
Local Notation F := (flag st).
Lemma bit_value k b : B k b -> F k = b.
Proof.
  intros A. unfold flag,word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ A)).
  destruct b;reflexivity.
Qed.
Lemma issued k q t u p n a b c e :
  row_at cells p n = Some (eqn k (VExprCond (node 208728) (RV.lit 1 0) (node q))) ->
  row_at cells a b = Some (PhysicalGuard.gate q 104581 t) ->
  row_at cells c e = Some (PhysicalGuard.gate t 209125 u) ->
  B u (F u) -> DutTrace.signal st k 1 1 ->
  F 208728 = false /\ F 104581 = true /\ F 209125 = true /\ F u = true.
Proof.
  intros K Q T R S.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as X.
  pose proof (tap_bit _ _ H 104581 105 113 ltac:(vm_compute;auto)) as Y.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as Z0.
  pose proof (gate_and _ _ H _ _ _ _ _ _ _ T Z0 R) as U.
  pose proof (gate_and _ _ H _ _ _ _ _ _ _ Q Y U) as V.
  pose proof (gate_drop _ _ H _ _ _ _ _ _ _ K X V) as A.
  pose proof (Retire.unique _ _ _ _ _ (PhysicalGuard.field _ _ _ _ A) S) as M.
  destruct (F 208728),(F 104581),(F 209125),(F u);try discriminate;auto.
Qed.
Lemma logic_mux k p n q a b x y z :
  row_at cells p n = Some (assignment k 1 (VExprCond (node q) (node a) (node b))) ->
  B q x -> B a y -> B b z -> B k (if x then y else z).
Proof. intros T X Y Z0. exact (select_bit _ _ H _ _ _ _ _ _ _ _ _ T X (good_bit _ _ _ _ Y) (good_bit _ _ _ _ Z0)). Qed.
Lemma wrap k m n q r s t j l w x :
  row_at cells r s = Some (assignment m 5 (VExprCond (node 209125) (node q) (RV.lit 5 0))) ->
  row_at cells t j = Some (assignment n 5 (VExprCond (node 104581) (node m) (RV.lit 5 0))) ->
  row_at cells l w = Some (assignment k 5 (VExprCond (node 208728) (RV.lit 5 0) (node n))) ->
  B 209125 true -> B 104581 true -> B 208728 false -> G (node q) x -> G (node k) x.
Proof.
  intros M N K X Y Z0 Q.
  assert (E : G (RV.lit 5 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux _ _ H _ _ _ 5 _ _ _ _ _ _ M ltac:(lia) X Q E) as P.
  pose proof (mux _ _ H _ _ _ 5 _ _ _ _ _ _ N ltac:(lia) Y P E) as R.
  exact (mux _ _ H _ _ _ 5 _ _ _ _ _ _ K ltac:(lia) Z0 E R).
Qed.

Lemma sfence (g s b : bool) x raw f :
  (g=true -> raw=x) ->
  G f (if g then (if s then (if b then x else 0) else raw) else (if b then x else 0)) ->
  G f (if (if g then (if s then b else true) else b) then x else 0).
Proof. intros K Q. destruct g;[rewrite (K eq_refl) in Q;destruct s|]; exact Q. Qed.
Lemma csr (g c b : bool) x raw f :
  (g=true -> raw=x) ->
  G f (if g then (if c then raw else if b then x else 0) else if b then x else 0) ->
  G f (if (if g then c || b else b) then x else 0).
Proof. intros K Q. destruct g;[rewrite (K eq_refl) in Q;destruct c|]; exact Q. Qed.
Lemma csr_write (g a c b : bool) x raw f :
  (g=true -> raw=x) ->
  G f (if g then (if a then (if c then raw else if b then x else 0) else if b then x else 0) else if b then x else 0) ->
  G f (if (if g then (if a then c || b else b) else b) then x else 0).
Proof. intros K Q. destruct g;[rewrite (K eq_refl) in Q;destruct a,c|]; exact Q. Qed.
Lemma finish k x : G (node k) x -> DutTrace.signal st k 5 x.
Proof. intros [X A]. exact (conj X (WbBase.observed_pin _ _ _ _ _ A)). Qed.
Lemma route20 : DutTrace.signal st 100689 1 1 ->
  LoadDecode.accepted st = true /\ F 104581 = true /\
  DutTrace.signal st 100701 5 (bitSlice (word st 209152) 20 25).
Proof.
  intro S.
  pose proof (tap_bit _ _ H 74417 330 98 ltac:(vm_compute;auto)) as B74417.
  destruct (issued 100689 99862 99261 74417 343 486 339 650 335 168
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B74417 S) as (I & R & V & U).
  clear B74417.
  split; [unfold LoadDecode.accepted; now rewrite I,V|]. split; [exact R|].
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as B209125.
  pose proof (tap_bit _ _ H 104581 105 113 ltac:(vm_compute;auto)) as B104581.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as B208728.
  rewrite V in B209125. rewrite R in B104581. rewrite I in B208728.
  pose proof (good_tap _ _ H 5 Decode20.field ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as Field.
  pose proof (ReadTree.select _ _ H _ _ _ Decode20.projection_rows Field) as A.
  pose proof (wrap 214502 214479 214487 214468 335 169 339 651 343 487 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    B209125 B104581 B208728 A) as G214502.
  set (x := pick st 5 Decode20.field).
  set (z := if any st (ReadTree.tests Decode20.selectors) then x else 0).
  change (G (node 214502) z) in G214502.
  pose proof (ReadTree.asserted _ _ H _ Decode20.enable_rows) as B65894.
  pose proof (ReadTree.select _ _ H _ _ _ Decode20.address_rows G214502) as Tail.
  rewrite <- Decode20.flags in Tail.
  change (B 65894 (any st (ReadTree.tests Decode20.enables))) in B65894.
  assert (G65908 : G (node 65908) (if any st (ReadTree.tests Decode20.enables) then x else 0)).
  { destruct (any st (ReadTree.tests Decode20.enables)) eqn:E; [unfold z in Tail; rewrite (Decode20.complete _ E) in Tail|]; exact Tail. }
  pose proof (tap_bit _ _ H 209449 198 117 ltac:(vm_compute;auto)) as B209449.
  assert (R209449 : F 209449 = true -> z = x).
  { intro K. unfold z. assert (T : any st (ReadTree.tests Decode20.selectors) = true).
    { apply existsb_exists. exists 209449. split;[vm_compute;auto 14|exact K]. } now rewrite T. }
  pose proof (tap_bit _ _ H 223448 94 947 ltac:(vm_compute;auto)) as B223448.
  pose proof (select_bit _ _ H 74311 325 534 223448 (node 65894) (RV.lit 1 1) _ _ true
    ltac:(vm_compute;reflexivity) B223448 (good_bit _ _ _ _ B65894) ltac:(split;[cbn;lia|reflexivity])) as B74311.
  pose proof (logic_mux 74417 330 98 209449 74311 65894 _ _ _ ltac:(vm_compute;reflexivity) B209449 B74311 B65894) as B74417.
  pose proof (mux _ _ H 74324 424 6 5 223448 (node 65908) (node 214502) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B223448 G65908 G214502) as G74324.
  pose proof (mux _ _ H 74430 427 707 5 209449 (node 74324) (node 65908) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B209449 G74324 G65908) as G74430a.
  pose proof (sfence _ _ _ _ _ _ R209449 G74430a) as G74430.
  rewrite <- (bit_value _ _ B74417) in G74430. rewrite U in G74430.
  pose proof (wrap 100701 99276 99870 74430 431 442 433 639 436 936 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    B209125 B104581 B208728 G74430) as G100701.
  exact (finish _ _ G100701).
Qed.
Lemma route15 : DutTrace.signal st 100671 1 1 ->
  LoadDecode.accepted st = true /\ F 104581 = true /\
  DutTrace.signal st 100686 5 (bitSlice (word st 209152) 15 20).
Proof.
  intro S.
  pose proof (tap_bit _ _ H 94409 821 146 ltac:(vm_compute;auto)) as B94409.
  destruct (issued 100671 99839 99247 94409 821 385 821 307 821 229
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B94409 S) as (I & R & V & U).
  clear B94409.
  split; [unfold LoadDecode.accepted; now rewrite I,V|]. split; [exact R|].
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as B209125.
  pose proof (tap_bit _ _ H 104581 105 113 ltac:(vm_compute;auto)) as B104581.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as B208728.
  rewrite V in B209125. rewrite R in B104581. rewrite I in B208728.
  pose proof (good_tap _ _ H 5 Decode15.field ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as Field.
  pose proof (ReadTree.select _ _ H _ _ _ Decode15.projection_rows Field) as A.
  pose proof (wrap 210259 210243 210257 210236 419 82 424 7 427 708 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    B209125 B104581 B208728 A) as G210259.
  set (x := pick st 5 Decode15.field).
  set (z := if any st (ReadTree.tests Decode15.selectors) then x else 0).
  change (G (node 210259) z) in G210259.
  pose proof (ReadTree.asserted _ _ H _ Decode15.enable_rows) as B65711.
  pose proof (ReadTree.select _ _ H _ _ _ Decode15.address_rows G210259) as Tail.
  rewrite <- Decode15.flags in Tail.
  change (B 65711 (any st (ReadTree.tests Decode15.enables))) in B65711.
  assert (G65724 : G (node 65724) (if any st (ReadTree.tests Decode15.enables) then x else 0)).
  { destruct (any st (ReadTree.tests Decode15.enables)) eqn:E; [unfold z in Tail; rewrite (Decode15.complete _ E) in Tail|]; exact Tail. }
  pose proof (tap_bit _ _ H 209449 198 117 ltac:(vm_compute;auto)) as B209449.
  assert (R209449 : F 209449 = true -> z = x).
  { intro K. unfold z. assert (T : any st (ReadTree.tests Decode15.selectors) = true).
    { apply existsb_exists. exists 209449. split;[vm_compute;auto 14|exact K]. } now rewrite T. }
  pose proof (tap_bit _ _ H 209438 198 116 ltac:(vm_compute;auto)) as B209438.
  assert (R209438 : F 209438 = true -> z = x).
  { intro K. unfold z. assert (T : any st (ReadTree.tests Decode15.selectors) = true).
    { apply existsb_exists. exists 209438. split;[vm_compute;auto 14|exact K]. } now rewrite T. }
  pose proof (tap_bit _ _ H 209427 198 115 ltac:(vm_compute;auto)) as B209427.
  assert (R209427 : F 209427 = true -> z = x).
  { intro K. unfold z. assert (T : any st (ReadTree.tests Decode15.selectors) = true).
    { apply existsb_exists. exists 209427. split;[vm_compute;auto 14|exact K]. } now rewrite T. }
  pose proof (tap_bit _ _ H 209426 198 114 ltac:(vm_compute;auto)) as B209426.
  assert (R209426 : F 209426 = true -> z = x).
  { intro K. unfold z. assert (T : any st (ReadTree.tests Decode15.selectors) = true).
    { apply existsb_exists. exists 209426. split;[vm_compute;auto 14|exact K]. } now rewrite T. }
  pose proof (tap_bit _ _ H 223448 94 947 ltac:(vm_compute;auto)) as B223448.
  pose proof (select_bit _ _ H 74285 365 166 223448 (node 65711) (RV.lit 1 1) _ _ true
    ltac:(vm_compute;reflexivity) B223448 (good_bit _ _ _ _ B65711) ltac:(split;[cbn;lia|reflexivity])) as B74285.
  pose proof (logic_mux 74405 378 66 209449 74285 65711 _ _ _ ltac:(vm_compute;reflexivity) B209449 B74285 B65711) as B74405.
  pose proof (mux _ _ H 74298 531 485 5 223448 (node 65724) (node 210259) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B223448 G65724 G210259) as G74298.
  pose proof (mux _ _ H 74408 534 23 5 209449 (node 74298) (node 65724) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B209449 G74298 G65724) as G74408a.
  pose proof (sfence _ _ _ _ _ _ R209449 G74408a) as G74408.
  pose proof (tap_bit _ _ H 96088 819 719 ltac:(vm_compute;auto)) as B96088.
  pose proof (tap_bit _ _ H 98697 819 718 ltac:(vm_compute;auto)) as B98697.
  pose proof (tap_bit _ _ H 90726 431 456 ltac:(vm_compute;auto)) as B90726.
  pose proof (gate_or _ _ H 91126 819 869 96088 74405 _ _ ltac:(vm_compute;reflexivity) B96088 B74405) as B91126.
  pose proof (logic_mux 91408 820 45 209438 91126 74405 _ _ _ ltac:(vm_compute;reflexivity) B209438 B91126 B74405) as B91408.
  pose proof (mux _ _ H 91131 819 870 5 96088 (node 210259) (node 74408) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B96088 G210259 G74408) as G91131.
  pose proof (mux _ _ H 91417 820 46 5 209438 (node 91131) (node 74408) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B209438 G91131 G74408) as G91417a.
  pose proof (csr _ _ _ _ _ _ R209438 G91417a) as G91417.
  pose proof (gate_or _ _ H 92258 820 196 90726 91408 _ _ ltac:(vm_compute;reflexivity) B90726 B91408) as B92258.
  pose proof (logic_mux 92654 820 349 98697 92258 91408 _ _ _ ltac:(vm_compute;reflexivity) B98697 B92258 B91408) as B92654.
  pose proof (logic_mux 92904 820 518 209427 92654 91408 _ _ _ ltac:(vm_compute;reflexivity) B209427 B92654 B91408) as B92904.
  pose proof (mux _ _ H 92268 820 197 5 90726 (node 210259) (node 91417) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B90726 G210259 G91417) as G92268.
  pose proof (mux _ _ H 92668 820 350 5 98697 (node 92268) (node 91417) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B98697 G92268 G91417) as G92668.
  pose proof (mux _ _ H 92913 820 519 5 209427 (node 92668) (node 91417) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B209427 G92668 G91417) as G92913a.
  pose proof (csr_write _ _ _ _ _ _ _ R209427 G92913a) as G92913.
  pose proof (gate_or _ _ H 94011 820 753 90726 92904 _ _ ltac:(vm_compute;reflexivity) B90726 B92904) as B94011.
  pose proof (logic_mux 94159 821 61 98697 94011 92904 _ _ _ ltac:(vm_compute;reflexivity) B98697 B94011 B92904) as B94159.
  pose proof (logic_mux 94409 821 146 209426 94159 92904 _ _ _ ltac:(vm_compute;reflexivity) B209426 B94159 B92904) as B94409.
  pose proof (mux _ _ H 94016 820 754 5 90726 (node 210259) (node 92913) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B90726 G210259 G92913) as G94016.
  pose proof (mux _ _ H 94163 821 62 5 98697 (node 94016) (node 92913) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B98697 G94016 G92913) as G94163.
  pose proof (mux _ _ H 94417 821 147 5 209426 (node 94163) (node 92913) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B209426 G94163 G92913) as G94417a.
  pose proof (csr_write _ _ _ _ _ _ _ R209426 G94417a) as G94417.
  rewrite <- (bit_value _ _ B94409) in G94417. rewrite U in G94417.
  pose proof (wrap 100686 99255 99851 94417 821 230 821 308 821 386 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    B209125 B104581 B208728 G94417) as G100686.
  exact (finish _ _ G100686).
Qed.
End Run.
End ReadRoute.
