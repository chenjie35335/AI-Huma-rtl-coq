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
From Huma Require Import HumaDutExLoadMaskCore HumaDutExLoadTree HumaDutExLoadSteps HumaDutExLoadOrder
  HumaDutExLoadAudit HumaDutExLoadTimeline HumaDutExLoadLatest HumaDutExLoadLast
  HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadResponse HumaDutExLoadPackets
  HumaDutExLoadFinal HumaDutExLoadQueue HumaDutExLoadObserver HumaDutExLoadWidth
  HumaDutExLoadArray HumaDutExLoadValue HumaStore.
From Huma Require Import HumaDutExLoadOrigin HumaDutExLoadFields HumaDutExLoadRetire HumaDutLoadHistory.
From Huma Require Import HumaDutMemReady HumaDutMemReadyFields HumaDutMemReadyLatest
  HumaDutMemReadyLoad HumaDutExLoadWitness HumaDutStq HumaDutContNextHistory.
From Huma Require Import HumaDutMemReadyReport HumaDutExLoadRob.
From Huma Require Import HumaDutExLoadPort HumaDutExLoadMeta HumaDutStqWrite HumaDutMemReadyIssued.
From Huma Require Import HumaDutMemReadySeen HumaDutCsrIrq.
Module MemReadySelector.
Import ExLoadTree ExLoadAudit MemReadyReport MemReadySeen.
Local Opaque bitmap at_slot.
Definition available st q := flag st (id (take (at_slot q))) || flag st (id (present (at_slot q))).
Definition slot st b := word st (id (index b)).
Section Decode.
Variables d st:State.
Hypothesis H:observed d st.
Lemma source_at q : 0<=q<64 ->
  Z.shiftr (ArbBus.val st bitmap mod 2^64) q mod 2^1 = Z.b2z (available st q).
Proof.
  intro Q. destruct (wired q Q) as [A [B [C P]]].
  pose proof (CsrIrq.lor d st H _ _ _ _ _ _ _ C (tap_bit _ _ H _ _ _ A)
    (tap_bit _ _ H _ _ _ B)) as L.
  pose proof (ExLoadMux.write d st H (ready (at_slot q)) _ _ (width_of _ _ _ C) L) as Y.
  pose proof (ArbBus.slice d st bitmap q 1 _ H correct ltac:(lia) ltac:(lia)
    ltac:(rewrite width;lia) P) as U.
  change (StqWrite.cut (ArbBus.val st bitmap) q 1 = word st (id (ready (at_slot q)))) in U.
  rewrite Y in U. rewrite <- (Z.mod_small _ _ (ltac:(pose proof (proj1 (ArbBus.evaluate _ _ _ H correct)) as X;
    rewrite width in X;exact X))) in U.
  unfold StqWrite.cut in U. rewrite bitSlice_alt in U by lia. unfold bitSlice' in U.
  replace (q+1-q) with 1 in U by lia. rewrite Z.shiftr_div_pow2 by lia. exact U.
Qed.
Lemma selected b r : paths b r ->
  0<=slot st b<64 /\ mask st r=available st (slot st b).
Proof.
  intros [_ [T [_ X]]]. destruct (PhysicalPc.get _ _ H _ _ _ _ T) as [B K].
  fold (slot st b) in B,K. split;[exact B|].
  apply (ReadRoute.bit_value d st). apply (compute _ _ H _ _ _ _ _ _ X).
  pose proof (ArbBus.evaluate _ _ _ H correct) as [D V]. rewrite width in V.
  unfold ev,RV.resize,RV.cast,shifted,op,node. cbn [evalExpr].
  unfold ev in V. unfold rd in K. fold (slot st b) in K. rewrite V,K.
  set (q:=slot st b) in *.
  change (Sret (HMapBits (szBAnd (Build_SZ (Z.shiftr (ArbBus.val st bitmap mod 2^64)
      (((q mod 2^6)*1) mod 2^32) mod 2^1) 1 false) (Build_SZ (2^1-1) 1 false))) = value 1 (Z.b2z (available st q))).
  rewrite (Z.mod_small q _ B),Z.mul_1_r,(Z.mod_small q (2^32) ltac:(lia)),(source_at q B).
  destruct (available st q);reflexivity.
Qed.
End Decode.
End MemReadySelector.
