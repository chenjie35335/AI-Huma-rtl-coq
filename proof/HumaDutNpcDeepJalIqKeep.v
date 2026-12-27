From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus Select.
From Huma Require Import HumaDutEdge HumaDutEdgeRetire.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutMatchFront HumaDutMatchDecodeBus.
Import MatchFront.

From Huma Require Import HumaDutFrontValidPins.
From Huma Require Import HumaDutLoadAddress.
Module NpcDeepJalIqKeep.

Definition lane l:=nth (Z.to_nat l) FrontValidPins.lanes 0.
Definition packet := (join 8 4 (join 4 2 (join 2 1 (node 173589) (node 173579)) (join 2 1 (node 173568) (node 173558))) (join 4 2 (join 2 1 (node 173547) (node 173537)) (join 2 1 (node 173526) (node 173516)))).
Definition payload st := (parts (parts (parts (word st 173589) (word st 173579) 1 1) (parts (word st 173568) (word st 173558) 1 1) 2 2) (parts (parts (word st 173547) (word st 173537) 1 1) (parts (word st 173526) (word st 173516) 1 1) 2 2) 4 4).

Lemma bits d st : observed d st -> good d st 8 packet (payload st).
Proof.
  intros H. 
  unfold packet,payload.
    pose proof (good_tap _ _ H 1 (Tap 173589 1 None 345 18) ltac:(lia) ltac:(vm_compute;auto)) as T0.
    pose proof (good_tap _ _ H 1 (Tap 173579 1 None 345 17) ltac:(lia) ltac:(vm_compute;auto)) as T1.
    pose proof (good_tap _ _ H 1 (Tap 173568 1 None 345 16) ltac:(lia) ltac:(vm_compute;auto)) as T2.
    pose proof (good_tap _ _ H 1 (Tap 173558 1 None 345 15) ltac:(lia) ltac:(vm_compute;auto)) as T3.
    pose proof (good_tap _ _ H 1 (Tap 173547 1 None 345 14) ltac:(lia) ltac:(vm_compute;auto)) as T4.
    pose proof (good_tap _ _ H 1 (Tap 173537 1 None 345 13) ltac:(lia) ltac:(vm_compute;auto)) as T5.
    pose proof (good_tap _ _ H 1 (Tap 173526 1 None 342 35) ltac:(lia) ltac:(vm_compute;auto)) as T6.
    pose proof (good_tap _ _ H 1 (Tap 173516 1 None 131 138) ltac:(lia) ltac:(vm_compute;auto)) as T7.
    assert (C:forall w, 0<w<2^32 -> forall a b x y,
      good d st w a x -> good d st w b y -> good d st (w+w) (join (w+w) w a b) (parts x y w w)).
    { intros. eapply LoadAddress.combine;eauto;lia. }
    exact (C 4 ltac:(lia) _ _ _ _
      (C 2 ltac:(lia) _ _ _ _ (C 1 ltac:(lia) _ _ _ _ T0 T1) (C 1 ltac:(lia) _ _ _ _ T2 T3))
      (C 2 ltac:(lia) _ _ _ _ (C 1 ltac:(lia) _ _ _ _ T4 T5) (C 1 ltac:(lia) _ _ _ _ T6 T7))).

Qed.
Lemma assembled st l : 0<=l<8 ->
  Z.testbit (payload st) l = Z.testbit (word st (lane l)) 0.
Proof.
  intro L. assert (X:l=Z.of_nat (Z.to_nat l)) by lia. rewrite X.
  remember (Z.to_nat l) as i. unfold payload,parts.
  do 8 (destruct i;[
    repeat first [ rewrite Z.lor_spec | rewrite Z.shiftl_spec_low by lia
      | rewrite Z.shiftl_spec by lia | rewrite Z.mod_pow2_bits_high by lia
      | rewrite Z.mod_pow2_bits_low by lia | rewrite orb_false_r | rewrite orb_false_l ];
    reflexivity|]);lia.
Qed.
Lemma edge init env s j :
 DutTrace.legal init env s (S j) -> flag (env j) 2=true ->
 let st:=cycle s j in let after:=cycle s (S j) in
 word after 260569=payload st.
Proof.
 intros L R st after. destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H Y]].
 unfold MatchDecodeBus.powered in Y. rewrite R in Y.
 - pose proof (EdgeRetire.capture p st after 260569 8 276434 866 6 348 21 P V
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as C.
   replace (word after 260569) with (word st 276434) by (unfold word;now rewrite C).
   exact (same d st _ _ _ (LoadLogic.mux d st H 276434 348 21 8 2 packet (RV.lit 8 0)
     true (payload st) 0 ltac:(vm_compute;reflexivity) ltac:(lia) Y
     (bits d st H) ltac:(split;[lia|reflexivity]))).
Qed.
End NpcDeepJalIqKeep.
