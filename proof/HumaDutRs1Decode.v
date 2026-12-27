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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode HumaDutReadTree HumaDutReadTree15 HumaDutReadRoute.
Module Rs1Decode.
Import Bus LoadLogic LoadDecode ReadTree ReadRoute.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma if_same (b:bool) : (if b then true else true)=true. Proof. destruct b;reflexivity. Qed.
Lemma selects : PhysicalGuard.active st -> accepted st=true ->
 any st (tests Decode15.enables)=true ->
 DutTrace.signal st 100671 1 1 /\
 DutTrace.signal st 210259 5 (bitSlice (word st 209152) 15 20).
Proof.
 intros [A _] W E. unfold accepted in W.
 apply andb_true_iff in W as [I V]. apply negb_true_iff in I.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as OK.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as IRQ.
  assert (Sel : B 104581 true) by exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A).
  rewrite V in OK. rewrite I in IRQ. split.
  - pose proof (ReadTree.asserted _ _ H _ Decode15.enable_rows) as T.
    change (B 65711 (any st (tests Decode15.enables))) in T. rewrite E in T. pose proof T as B65711.
  pose proof (tap_bit _ _ H 209449 198 117 ltac:(vm_compute;auto)) as B209449.
  pose proof (tap_bit _ _ H 223448 94 947 ltac:(vm_compute;auto)) as B223448.
  pose proof (tap_bit _ _ H 209438 198 116 ltac:(vm_compute;auto)) as B209438.
  assert (B74285:B 74285 true).
  { pose proof (select_bit _ _ H 74285 365 166 223448 (node 65711) (RV.lit 1 1) _ true true
      ltac:(vm_compute;reflexivity) B223448 (good_bit _ _ _ _ T) ltac:(split;[cbn;lia|reflexivity])) as Q.
    destruct (flag st 223448); exact Q. }
  pose proof (tap_bit _ _ H 209427 198 115 ltac:(vm_compute;auto)) as B209427.
  pose proof (tap_bit _ _ H 209426 198 114 ltac:(vm_compute;auto)) as B209426.
  pose proof (logic_mux _ _ H 74405 378 66 209449 74285 65711 _ _ _ ltac:(vm_compute;reflexivity) B209449 B74285 B65711) as B74405. rewrite if_same in B74405.
  pose proof (tap_bit _ _ H 96088 819 719 ltac:(vm_compute;auto)) as B96088.
  pose proof (tap_bit _ _ H 98697 819 718 ltac:(vm_compute;auto)) as B98697.
  pose proof (tap_bit _ _ H 90726 431 456 ltac:(vm_compute;auto)) as B90726.
  pose proof (gate_or _ _ H 91126 819 869 96088 74405 _ _ ltac:(vm_compute;reflexivity) B96088 B74405) as B91126. rewrite orb_true_r in B91126.
  pose proof (logic_mux _ _ H 91408 820 45 209438 91126 74405 _ _ _ ltac:(vm_compute;reflexivity) B209438 B91126 B74405) as B91408. rewrite if_same in B91408.
  pose proof (gate_or _ _ H 92258 820 196 90726 91408 _ _ ltac:(vm_compute;reflexivity) B90726 B91408) as B92258. rewrite orb_true_r in B92258.
  pose proof (logic_mux _ _ H 92654 820 349 98697 92258 91408 _ _ _ ltac:(vm_compute;reflexivity) B98697 B92258 B91408) as B92654. rewrite if_same in B92654.
  pose proof (logic_mux _ _ H 92904 820 518 209427 92654 91408 _ _ _ ltac:(vm_compute;reflexivity) B209427 B92654 B91408) as B92904. rewrite if_same in B92904.
  pose proof (gate_or _ _ H 94011 820 753 90726 92904 _ _ ltac:(vm_compute;reflexivity) B90726 B92904) as B94011. rewrite orb_true_r in B94011.
  pose proof (logic_mux _ _ H 94159 821 61 98697 94011 92904 _ _ _ ltac:(vm_compute;reflexivity) B98697 B94011 B92904) as B94159. rewrite if_same in B94159.
  pose proof (logic_mux _ _ H 94409 821 146 209426 94159 92904 _ _ _ ltac:(vm_compute;reflexivity) B209426 B94159 B92904) as B94409. rewrite if_same in B94409.
  pose proof (gate_and _ _ H 99247 821 229 209125 94409 _ _ ltac:(vm_compute;reflexivity) OK B94409) as G.
  pose proof (gate_and _ _ H 99839 821 307 104581 99247 _ _ ltac:(vm_compute;reflexivity) Sel G) as J.
  pose proof (gate_drop _ _ H 100671 821 385 208728 99839 _ _ ltac:(vm_compute;reflexivity) IRQ J) as R.
  exact (PhysicalGuard.field _ _ _ _ R).
  - pose proof (good_tap _ _ H 5 Decode15.field ltac:(lia)
      ltac:(vm_compute;repeat constructor;discriminate)) as T.
    pose proof (ReadTree.select _ _ H _ _ _ Decode15.projection_rows T) as G.
    rewrite (Decode15.complete st E) in G.
    exact (finish _ _ _ _ (wrap _ _ H 210259 210243 210257 210236 419 82 424 7 427 708 _
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      OK Sel IRQ G)).
Qed.
End Run.
End Rs1Decode.

