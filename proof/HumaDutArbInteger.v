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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec.
Module ArbInteger.
Import ArbExec.
Definition select st k :=
  if k =? 53436 then flag st 53202 && flag st 53424
  else if existsb (Z.eqb k) [53439;53443;53446;53450;53453] then false
  else flag st k.
Definition result st r :=
  if select st (id (sel r)) then pick st 32 (yes r) else pick st 32 (no r).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma fixed : PhysicalGuard.read d st 53227 false.
Proof.
  apply (Frame.compute _ _ H 53227 1 0 285 (VExprUniOp VUniOr (RV.lit 2 0)) _ ltac:(vm_compute;reflexivity)).
  reflexivity.
Qed.
Lemma control l e b :
  drives l 1 (la e (node 53424)) ->
  ev d st e = NativeStore.value 1 (Z.b2z b) ->
  flag st (id l) = (b && flag st 53424).
Proof.
  intros T X. apply (ReadRoute.bit_value d st).
  exact (logical d st H _ _ _ _ _ T X (tap_bit _ _ H 53424 296 937 ltac:(vm_compute;auto))).
Qed.
Lemma exact_select k : flag st k = select st k.
Proof.
  unfold select. destruct (k =? 53436) eqn:E.
  - apply Z.eqb_eq in E. subst k.
    exact (control (L 53436 355 257) (node 53202) (flag st 53202)
      ltac:(vm_compute;reflexivity) (tap_bit _ _ H 53202 352 180 ltac:(vm_compute;auto))).
  - destruct (existsb _ _) eqn:S;[|reflexivity].
    apply existsb_exists in S as [x [X Y]]. apply Z.eqb_eq in Y. subst k.
    cbn [In] in X. destruct X as [<-|[<-|[<-|[<-|[<-|[]]]]]].
    + exact (control (L 53439 301 175) (node 53227) false ltac:(vm_compute;reflexivity) fixed).
    + exact (control (L 53443 301 176) (node 53227) false ltac:(vm_compute;reflexivity) fixed).
    + exact (control (L 53446 301 177) (node 53227) false ltac:(vm_compute;reflexivity) fixed).
    + exact (control (L 53450 301 178) (RV.lit 1 0) false ltac:(vm_compute;reflexivity) eq_refl).
    + exact (control (L 53453 301 179) (RV.lit 1 0) false ltac:(vm_compute;reflexivity) eq_refl).
Qed.
Lemma selected r : ArbExec.value st r = result st r.
Proof. unfold ArbExec.value,result. now rewrite exact_select. Qed.
End Circuit.

End ArbInteger.
