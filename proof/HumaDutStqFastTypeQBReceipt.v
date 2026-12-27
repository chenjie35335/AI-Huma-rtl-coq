From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutStq.
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPins HumaDutReadRoute.
From Huma Require Import HumaDutStqUpdate.
Import Stq StqWrite.
From Huma Require Import HumaDutSqNextWb.

From Huma Require Import HumaDutSqNextWbPins HumaDutReadTree.
From Huma Require Import HumaDutStqFastTypeQPendingCheck HumaDutStqFastTypeQPendingTools.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutSqNextPins HumaDutSqNextControl HumaDutStqUpdate.

From Huma Require Import HumaDutStqFastTypeQBPayloadValid.
From Huma Require Import HumaDutStqFastTypeQPendingCheck HumaDutStqFastTypeQPendingTools
 HumaDutSqNextWb HumaDutSqNextWbPins.
From Huma Require Import HumaDutStqFastTypeQBPayloadMore HumaDutReadTree.
From Huma Require Import HumaDutStqFastTypeQBPayloadFault HumaDutReadTree.
Module StqFastTypeQBReceipt.

Import StqUpdate SqNextPins StqFastTypeQPendingCheck StqFastTypeQBPayloadValid StqFastTypeQBPayloadMore
 StqFastTypeQPendingTools StqFastTypeQBPayloadFault.
Local Opaque ports all port_at route route_list line saved SqNextWbPins.route.

Definition unified q := id (side (line q)) =? id (response (port_at q)).
Lemma same q : 0<=q<64 -> id (side (line q))=id (response (port_at q)).
Proof.
 intro Q. assert (A:In (Z.to_nat q) (seq 0 64)) by (apply in_seq;lia).
 assert (G:forallb (fun n=>unified (Z.of_nat n)) (seq 0 64)=true) by (vm_compute;reflexivity).
 pose proof (proj1 (forallb_forall _ _) G _ A) as Y.
 change (unified (Z.of_nat (Z.to_nat q))=true) in Y. rewrite Z2Nat.id in Y by lia. exact (proj1 (Z.eqb_eq _ _) Y).
Qed.
Lemma empty d st q :
 observed d st -> Bus.routed d st -> 0<=q<64 -> miss st q=false -> pending st q=false ->
 physical st q=false -> reply st q=false ->
 flag st (id (SqNextWbPins.b5 (SqNextWbPins.route q)))=false.
Proof.
 intros H RT Q Miss P Empty Off.
 destruct (StqFastTypeQPendingCheck.checked _ Q) as (D0&D1&D2&D3&D4&D5&D6&D7&D8&D9&D10&D11&D12).
 destruct (StqFastTypeQPendingCheck.cert _ Q) as (A&B&C&D&F&G&J&K&M&Y).
 destruct (StqFastTypeQBPayloadMore.valid _ Q) as (_&V&_&_&_&E1&E2&E3&E4).

 destruct (StqUpdate.valid _ Q) as (_&_&_&_&R&_).

 pose proof (SqNextControl.old_bit _ _ H _ _ _ V) as Z0.
 unfold physical,available in Empty. rewrite Empty in Z0.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ E3 (flagbit _ _ H _ R) Z0) as W3.
 rewrite andb_false_r in W3.
 pose proof (SqNextControl.sample d st H SqNextWbPins.go 64 q ltac:(vm_compute;auto) Q ltac:(lia)) as S0.
 pose proof (invert d st H _ _ (SqNextWb.completed st q) D10 (proj2 S0)) as W0.
 pose proof (gate_and _ _ H _ _ _ _ _ (pending st q) _ D9 (SqNextWb.old _ _ H _ _ _ Y) W0) as U.
 rewrite P in U.
 pose proof (invert _ _ H _ _ _ E4 U) as W4.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ E2 W3 W4) as W5.
 pose proof (invert _ _ H _ _ _ D12 (notified _ _ H _ Q)) as X.

 pose proof (Stq.conjunction _ _ H _ _ _ _ _ D11 W5 X) as G3.
 pose proof (gate_or _ _ H _ _ _ _ _ _ _ D8 U G3) as Base.

 pose proof (flagbit _ _ H _ B) as Side.
 pose proof (flagbit _ _ H _ A) as Top. unfold miss in Miss. rewrite Miss in Top.
 unfold reply,flag_of in Off. unfold flag_of in Side. rewrite <- (same q Q) in Off. rewrite Off in Side.
 apply (ReadRoute.bit_value d st).
 pose proof (proj2 (LoadLogic.mux _ _ H _ _ _ 1 _ _ _ _ _ 0 D4 ltac:(lia) Side
     (full d st H _ 1 ltac:(lia) D) (ReadTree.good_bit _ _ _ false Base))) as Z1.
 exact (proj2 (LoadLogic.mux _ _ H _ _ _ 1 _ _ _ _ _ 0 D0 ltac:(lia) Top
      (full d st H _ 1 ltac:(lia) C) (ReadTree.good_bit _ _ _ false Z1))).
Qed.
End StqFastTypeQBReceipt.
