From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode HumaDutReadTree HumaDutReadTree20 HumaDutReadRoute.
From Huma Require Import HumaDutReadTree15 HumaDutNoWrite HumaDutRdDecode HumaDutExAlu.
Module PipelineRegisterDecode.
Import Bus LoadLogic LoadDecode ReadTree ReadRoute.
Definition key c:=match c with
 | ExAlu.ADD=>NoWrite.Entry 209656 142 51 NoWrite.Rtype
 | ExAlu.SUB=>NoWrite.Entry 209655 141 1073741875 NoWrite.Rtype
 | ExAlu.AND=>NoWrite.Entry 209587 133 28723 NoWrite.Rtype
 | ExAlu.OR=>NoWrite.Entry 209593 134 24627 NoWrite.Rtype
 | ExAlu.XOR=>NoWrite.Entry 209617 137 16435 NoWrite.Rtype
 end.
Lemma both d st c : observed d st -> ExAlu.encoding (word st 209152) c ->
 any st (tests Decode15.enables)=true /\ any st (tests Decode20.enables)=true.
Proof.
 intros H [O [F T]].
 assert (R:bitSlice (word st 209152) 0 7 = 51).
 { rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r. exact O. }
 assert (Valid:NoWrite.valid (key c)).
 { apply (proj1 (Forall_forall _ _) NoWrite.certificate). destruct c;vm_compute;auto 64. }
 assert (Hit:flag st (NoWrite.pin (key c))=true).
 { rewrite (RdDecode.compare _ _ H _ Valid). unfold RdDecode.matches_word.
   assert (K:NoWrite.kind (key c)=NoWrite.Rtype) by (destruct c;reflexivity).
   rewrite K. cbn [RdDecode.pattern]. rewrite F,R,T. destruct c;reflexivity. }
 split;apply existsb_exists;exists (NoWrite.pin (key c));split;try exact Hit;
 destruct c;vm_compute;auto 64.
Qed.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma used : PhysicalGuard.active st -> accepted st = true -> any st (tests Decode20.enables) = true ->
  DutTrace.signal st 100689 1 1 /\
  DutTrace.signal st 214502 5 (bitSlice (word st 209152) 20 25).
Proof.
  intros [A _] W E. unfold accepted in W.
  apply andb_true_iff in W as [I V].
  apply negb_true_iff in I.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as OK.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as IRQ.
  assert (Sel : B 104581 true) by exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A).
  rewrite V in OK. rewrite I in IRQ. split.
  - pose proof (ReadTree.asserted _ _ H _ Decode20.enable_rows) as T.
    change (B 65894 (any st (tests Decode20.enables))) in T. rewrite E in T.
    pose proof (tap_bit _ _ H 209449 198 117 ltac:(vm_compute;auto)) as SF.
    pose proof (tap_bit _ _ H 223448 94 947 ltac:(vm_compute;auto)) as M.
    assert (L : B 74311 true).
    { pose proof (select_bit _ _ H 74311 325 534 223448 (node 65894) (RV.lit 1 1) _ true true
        ltac:(vm_compute;reflexivity) M (good_bit _ _ _ _ T) ltac:(split;[cbn;lia|reflexivity])) as Q.
      destruct (flag st 223448);exact Q. }
    assert (K : B 74417 true).
    { pose proof (logic_mux _ _ H 74417 330 98 209449 74311 65894 _ _ _
        ltac:(vm_compute;reflexivity) SF L T) as Q.
      destruct (flag st 209449);exact Q. }
    pose proof (gate_and _ _ H 99261 335 168 209125 74417 _ _ ltac:(vm_compute;reflexivity) OK K) as G.
    pose proof (gate_and _ _ H 99862 339 650 104581 99261 _ _ ltac:(vm_compute;reflexivity) Sel G) as J.
    pose proof (gate_drop _ _ H 100689 343 486 208728 99862 _ _ ltac:(vm_compute;reflexivity) IRQ J) as R.
    exact (PhysicalGuard.field _ _ _ _ R).
  - pose proof (good_tap _ _ H 5 Decode20.field ltac:(lia)
      ltac:(vm_compute;repeat constructor;discriminate)) as T.
    pose proof (ReadTree.select _ _ H _ _ _ Decode20.projection_rows T) as G.
    rewrite (Decode20.complete st E) in G.
    exact (finish _ _ _ _ (wrap _ _ H 214502 214479 214487 214468 335 169 339 651 343 487 _
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      OK Sel IRQ G)).
Qed.
End Run.
End PipelineRegisterDecode.
