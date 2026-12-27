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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
Module SqCursor.
Definition slot st i := Lane (EdgeRetire.rob_valid st i =? 1)
  (Npc.ty st i) (pick st 5 (Npc.rob i 68)) (qid st i).
Definition earlier st i := map (slot st) (seq 0 i).
Definition count st i := Z.of_nat (List.length (filter is_store (earlier st i))).
Definition head st := word st 247224.
Definition committed st := word st 247221.
Definition start st := ptr (head st) (committed st).
Definition position st i := cursor (start st) (earlier st i).
Lemma extend st i : earlier st (S i) = earlier st i ++ [slot st i].
Proof. unfold earlier. rewrite seq_S,map_app. reflexivity. Qed.
Lemma bound st i : 0 <= count st i <= Z.of_nat i.
Proof.
  unfold count,earlier. pose proof (filter_length is_store (map (slot st) (seq 0 i))).
  rewrite length_map,length_seq in H. lia.
Qed.
Lemma rank st i : count st (S i) = count st i + Z.b2z (rob_store st i).
Proof.
  unfold count. rewrite extend,filter_app,length_app,Nat2Z.inj_add.
  cbn [filter]. change (Z.of_nat (List.length (filter is_store (earlier st i))) +
    Z.of_nat (List.length (if rob_store st i then [slot st i] else [])) = count st i + Z.b2z (rob_store st i)).
  destruct (rob_store st i);reflexivity.
Qed.
Definition zero_pin := Pin 0 0 0.
Definition counter i := nth i [zero_pin; Pin 114537 302 751; Pin 114550 306 470;
  Pin 114564 309 223; Pin 114581 316 50; Pin 114601 322 747;
  Pin 114624 325 194; Pin 114650 329 476] zero_pin.
Definition expected i := nth i [Pin 114683 57 74;Pin 114689 306 471;Pin 114696 309 224;
 Pin 114702 316 51;Pin 114708 322 748;Pin 114714 325 195;Pin 114720 329 477;
 Pin 114676 334 157] zero_pin.
Definition count_expr i := match i with O => RV.lit 7 0 | S _ => ref (counter i) end.
Definition count_low i := match i with O => RV.lit 6 0 | S _ =>
  tap_expr 6 (Tap (id (counter i)) 7 (Some 0) (pg (counter i)) (ix (counter i))) end.
Definition qualified i := drives (counter (S i)) 7
  (VExprBinOp VBinAdd (count_expr i) (join 7 1 (RV.lit 6 0) (ref (candidate (dec i))))).
Definition ptr_row i := drives (expected i) 6 (VExprBinOp VBinAdd (node 114529) (count_low i)).
Lemma qualified_all i : (i<7)%nat -> qualified i.
Proof. do 7 (destruct i; [intro;vm_compute;reflexivity|]). lia. Qed.
Lemma ptr_all i : (i<8)%nat -> ptr_row i.
Proof. do 8 (destruct i; [intro;vm_compute;reflexivity|]). lia. Qed.
Section Logic.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation E := (ev d st).
Local Notation R := (rd d st).
Lemma add6 k a b x y : drives k 6 (VExprBinOp VBinAdd a b) ->
  E a = value 6 x -> E b = value 6 y -> R (id k) = value 6 ((x+y) mod 64).
Proof.
  intros T X Y. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite X,Y.
  change (value 6 (Z.land (((x mod 64+y mod 64) mod 64) mod 64) (Z.ones 6))
          = value 6 ((x+y) mod 64)).
  rewrite Z.land_ones, !Z.mod_mod by lia. now rewrite <- Z.add_mod by lia.
Qed.
Lemma origin : R 114529 = value 6 (start st).
Proof.
  pose proof (proj2 (good_tap _ _ H 6 (Tap 247224 6 None 856 714) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate))) as A.
  pose proof (proj2 (good_tap _ _ H 6 (Tap 247221 7 (Some 0) 856 711) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate))) as B.
  pose proof (add6 (Pin 114529 13 429) _ _ _ _ ltac:(vm_compute;reflexivity) A B) as G.
  change (R 114529 = value 6 ((head st + bitSlice (committed st) 0 6) mod 64)) in G.
  rewrite bitSlice_alt in G by lia. unfold bitSlice' in G.
  rewrite Z.pow_0_r,Z.div_1_r,Z.add_mod_idemp_r in G by lia. exact G.
Qed.
Lemma count_logic i : (i<8)%nat -> E (count_expr i) = value 7 (count st i).
Proof.
  induction i as [|i IH];intro N;[reflexivity|].
  specialize (IH ltac:(lia)). pose proof (decode_rob _ _ H _ _ (checked i ltac:(lia))) as A.
  assert (B : E (join 7 1 (RV.lit 6 0) (ref (candidate (dec i)))) = value 7 (Z.b2z (rob_store st i))).
  { pose proof (join_value d st 6 1 (RV.lit 6 0) (ref (candidate (dec i))) 0 (Z.b2z (rob_store st i))
      ltac:(lia) ltac:(lia) eq_refl A) as W. destruct (rob_store st i);exact W. }
  rewrite rank. apply (compute _ _ H _ _ _ _ _ _ (qualified_all i ltac:(lia))).
  unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite IH,B.
  set (x:=count st i). set (y:=Z.b2z (rob_store st i)).
  change (value 7 (Z.land (((x mod 128+y mod 128) mod 128) mod 128) (Z.ones 7))
          = value 7 (x+y)).
  pose proof (bound st i). fold x in H0. assert (0<=y<=1) by (unfold y;destruct (rob_store st i);cbn;lia).
  rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small x 128), (Z.mod_small y 128), !Z.mod_small by lia. reflexivity.
Qed.
Lemma low_logic i : (i<8)%nat -> E (count_low i) = value 6 (count st i).
Proof.
  intro N. destruct i as [|i];[reflexivity|].
  pose proof (count_logic _ N) as C.
  change (R (id (counter (S i))) = value 7 (count st (S i))) in C.
  unfold ev,count_low,tap_expr,node. cbn [offset key evalExpr]. unfold rd in C. rewrite C.
  set (x:=count st (S i)). pose proof (bound st (S i)). fold x in H0.
  assert (D:exists n, (n<8)%nat /\ x = Z.of_nat n) by (exists (Z.to_nat x);lia).
  destruct D as [n [M ->]]. do 8 (destruct n; [reflexivity|]). lia.
Qed.
Lemma expected_logic i : (i<8)%nat -> R (id (expected i)) = value 6 (position st i).
Proof.
  intro N. unfold position,start. rewrite cursor_n_st. fold (count st i).
  unfold ptr. rewrite Z.add_assoc, <- Z.add_mod_idemp_l by lia.
  exact (add6 _ _ _ _ _ (ptr_all i N) origin (low_logic i N)).
Qed.
End Logic.
End SqCursor.
