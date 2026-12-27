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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutLoadCore HumaDutParcels.
Import Bus LoadLogic.
Module WalkPorts.
Definition passes st n := Forall (DutTrace.guarded st) (nth n checker_ports []).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Lemma port j k v : row_at outputs 0 j = Some (eqn v (node k)) ->
  rd d st k = value 1 1 -> DutTrace.signal st v 1 1.
Proof.
  intros T K. split; [cbn;lia|]. apply (NS.driver_value _ _ _ _ _ _ _ (expose _ _ H)
    T eq_refl (output_decl _ _ H _ _ _ T)). exact (resize_same d st 1 (node k) 1 ltac:(lia) ltac:(cbn;lia) K).
Qed.
Lemma require g j pk nk k pa na a pm nm m pr nr r :
  located pr nr r 1 ->
  row_at cells pm nm = Some (PhysicalGuard.gate m 104581 r) ->
  row_at cells pa na = Some (PhysicalGuard.gate a m 102855) ->
  row_at cells pk nk = Some (PhysicalGuard.mux k a) ->
  row_at outputs 0 j = Some (eqn g (node k)) ->
  DutTrace.signal st g 1 1 -> flag st r = true.
Proof.
  intros R M A K O [_ E].
  pose proof (tap_bit _ _ H _ _ _ R) as B.
  pose proof (gate_and _ _ H _ _ _ _ _ _ _ M (tap_bit _ _ H 104581 105 113 ltac:(vm_compute;auto)) B) as U.
  pose proof (gate_and _ _ H _ _ _ _ _ _ _ A U (tap_bit _ _ H 102855 50 1 ltac:(vm_compute;auto))) as V.
  destruct (flag st r); [reflexivity|]. exfalso.
  assert (X : rd d st k = value 1 0).
  { apply (compute _ _ H _ _ _ _ _ _ K).
    unfold ev,RV.resize,RV.cast,node. cbn [evalExpr].
    unfold PhysicalGuard.read in V. rewrite V. destruct (flag st 104581);reflexivity. }
  assert (Y : NS.rhs d st (eqn g (node k)) = one 0).
  { unfold NS.rhs,eqn,RV.resize,RV.cast,node. cbn [RV.rhs evalExpr].
    unfold rd in X. now rewrite X. }
  pose proof (NS.driver_value _ _ _ _ _ _ _ (expose _ _ H) O eq_refl (output_decl _ _ H _ _ _ O) Y) as Z.
  change (sfind g st = one 0) in Z. rewrite Z in E. discriminate.
Qed.
Lemma match32 p n k j v u w pu nu pw nw x :
  located pu nu u 32 -> located pw nw w 32 ->
  row_at cells p n = Some (eqn k (test (node u) (node w))) ->
  row_at outputs 0 j = Some (eqn v (node k)) ->
  DutTrace.signal st u 32 x -> x = word st w -> DutTrace.signal st v 1 1.
Proof.
  intros U W C O X ->. apply (Parcels.report _ _ _ _ _ _ _ _ H C O).
  destruct (typed _ _ H _ _ _ _ W) as [D [z [_ Z]]]. unfold word in X. rewrite Z in X.
  exists (bits 32 z),(bits 32 z). exact (conj (read_at _ _ H _ _ _ _ _ U X) (conj (eq_trans D Z) eq_refl)).
Qed.
End Run.
End WalkPorts.
