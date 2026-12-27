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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRob HumaDutWbRobLine.
Module WbRobDecode.
Import WbRob WbRobLine.
Definition selected st ls n := flag st (id (pulse (line ls n))).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma compare w n l :
  drives l 1 (expr w n) -> proper 7 (slot w 101) -> 0<=n<128 ->
  PhysicalGuard.read d st (id l) (rob_idx st w =? n).
Proof.
  intros D T I. destruct (good_tap _ _ H 7 _ ltac:(lia) T) as [B E].
  apply (compute _ _ H _ _ _ _ _ _ D).
  unfold rob_idx,expr. destruct (n =? 0) eqn:N.
  - apply Z.eqb_eq in N. subst n. unfold ev,RV.resize,RV.cast.
    cbn [evalExpr sfbits]. unfold ev in E. rewrite E.
    set (q:=pick st 7 (slot w 101)).
    change (value 1 (Z.land ((Z.b2z ((q mod 2^7) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (q =? 0))).
    fold q in B. rewrite (Z.mod_small _ _ B). destruct (q =? 0);reflexivity.
  - unfold test,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in E. rewrite E.
    set (q:=pick st 7 (slot w 101)).
    change (value 1 (Z.land ((Z.b2z ((q mod 2^7) =? (n mod 2^7)) mod 2) mod 2) 1) = value 1 (Z.b2z (q =? n))).
    fold q in B. rewrite (Z.mod_small _ _ B), (Z.mod_small n (2^7) I). destruct (q =? n);reflexivity.
Qed.
Lemma decode w l r ls n :
  In (w,(l,r)) mapping -> WbRobLine.valid w ls -> 0<=n<128 ->
  selected st ls n = (enabled st w && (rob_idx st w =? n)).
Proof.
  intros M V I. destruct (entry _ _ _ V I) as [C G].
  destruct (WbRob.wiring _ _ _ M) as [T [_ [_ [_ [U _]]]]].
  pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ U)) as E.
  exact (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ G E (compare _ _ _ C T I))).
Qed.
End Circuit.
End WbRobDecode.
