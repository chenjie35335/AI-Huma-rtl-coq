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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutArbBus HumaDutStqWrite HumaDutWbBase.
From Huma Require HumaStoreChecker.
Module RobPacket.
Import RobWinner ArbBus.
Local Open Scope Z_scope.
Definition ff w k n := Wire w (Tap k w None 849 n).
Definition idA := Tap 236636 7 None 849 664.
Definition idB := Tap 236665 7 None 849 693.
Definition pA := Cat (Cat (Wire 32 (Tap 56546 32 None 114 768)) (Wire 7 idA))
  (Cat (Cat (ff 5 236616 644) (ff 6 236623 651)) (Cat (ff 32 236634 662) (ff 1 236624 652))).
Definition pB := Cat (Cat (Wire 32 (Tap 56570 32 None 114 770)) (Wire 7 idB))
  (Cat (Cat (ff 5 236645 673) (ff 6 236652 680)) (Cat (ff 32 236663 691) (ff 1 236653 681))).
Definition stretch k :=
 let e := node k in
 let x2 := join 2 1 e e in let x4 := join 4 2 x2 x2 in let x8 := join 8 4 x4 x4 in
 let x16 := join 16 8 x8 x8 in let x32 := join 32 16 x16 x16 in
 join 83 64 (join 19 16 (join 3 2 e x2) x16) (join 64 32 x32 x32).
Lemma validA : valid pA.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma validB : valid pB.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section Net.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation G := (good d st 83).
Lemma repeated k b : PhysicalGuard.read d st k b ->
  ev d st (stretch k) = value 83 (if b then Z.ones 83 else 0).
Proof.
  intro T. assert (A:ev d st (node k)=value 1 (Z.b2z b)) by exact T.
  pose proof (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) A A) as B.
  pose proof (join_value d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) B B) as C.
  pose proof (join_value d st 4 4 _ _ _ _ ltac:(lia) ltac:(lia) C C) as D.
  pose proof (join_value d st 8 8 _ _ _ _ ltac:(lia) ltac:(lia) D D) as E.
  pose proof (join_value d st 16 16 _ _ _ _ ltac:(lia) ltac:(lia) E E) as F.
  pose proof (join_value d st 32 32 _ _ _ _ ltac:(lia) ltac:(lia) F F) as J.
  pose proof (join_value d st 1 2 _ _ _ _ ltac:(lia) ltac:(lia) A B) as L.
  pose proof (join_value d st 3 16 _ _ _ _ ltac:(lia) ltac:(lia) L E) as M.
  pose proof (join_value d st 19 64 _ _ _ _ ltac:(lia) ltac:(lia) M J) as N.
  destruct b;exact N.
Qed.
Lemma gated k n e t x b :
  row_at cells 315 n = Some (assignment k 83 (VExprBinOp VBinBAnd e (stretch t))) ->
  G e x -> PhysicalGuard.read d st t b -> G (node k) (if b then x else 0).
Proof.
 intros R [X A] T. pose proof (repeated _ _ T) as B.
 split;[destruct b;lia|]. apply (compute _ _ H _ _ _ _ _ _ R).
 apply Pack.resize_same;[lia|destruct b;lia|].
 unfold ev in A,B |- *. cbn [evalExpr]. rewrite A,B. destruct b.
 - change (value 83 (Z.land ((x mod 2^83) mod 2^83) (Z.ones 83)) = value 83 x).
   rewrite Z.land_ones by lia. now rewrite !Zmod_mod,(Z.mod_small _ _ X).
 - change (value 83 (Z.land ((x mod 2^83) mod 2^83) 0) = value 83 0).
   now rewrite Z.land_0_r.
Qed.
Lemma merged x y :
  G (node 53549) x -> G (node 53550) y -> word st 53551 = Z.lor x y.
Proof.
 intros [X A] [Y B].
 assert (P:0<=Z.lor x y<2^83).
 { apply (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ _ Z.lor_spec eq_refl); auto;lia. }
 assert (V:rd d st 53551=value 83 (Z.lor x y)).
 { apply (compute _ _ H 53551 83 322 692 (VExprBinOp VBinBOr (node 53549) (node 53550))
     _ ltac:(vm_compute;reflexivity)). apply Pack.resize_same;[lia|exact P|].
   unfold ev in A,B |- *. cbn [evalExpr]. rewrite A,B.
   change (value 83 (Z.lor ((x mod 2^83) mod 2^83) ((y mod 2^83) mod 2^83)) =
     value 83 (Z.lor x y)).
   now rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y). }
 unfold word. rewrite (WbBase.observed_pin _ _ _ _ _ V). reflexivity.
Qed.
Definition target st := bitSlice (word st 53551) 44 51.
Lemma payload : target st = Z.lor
   (if wa st then word st 236636 else 0) (if wb st then word st 236665 else 0).
Proof.
  destruct (selectors _ _ H) as [A [B _]].
  pose proof (gated 53549 293 (expr pA) 53528 _ _ ltac:(vm_compute;reflexivity)
    (evaluate d st pA H validA) A) as U.
  pose proof (gated 53550 160 (expr pB) 53545 _ _ ltac:(vm_compute;reflexivity)
    (evaluate d st pB H validB) B) as V.
  pose proof (slice d st pA 44 7 (Some idA) H validA ltac:(lia) ltac:(lia)
    ltac:(vm_compute;discriminate) eq_refl) as C.
  pose proof (slice d st pB 44 7 (Some idB) H validB ltac:(lia) ltac:(lia)
    ltac:(vm_compute;discriminate) eq_refl) as D.
  change (bitSlice (val st pA) 44 51=word st 236636) in C.
  change (bitSlice (val st pB) 44 51=word st 236665) in D.
  unfold target. rewrite (merged _ _ U V), <- C, <- D.
  unfold bitSlice. rewrite Z.shiftr_lor,Z.land_lor_distr_l.
  destruct (wa st),(wb st);reflexivity.
Qed.
Lemma chosen : b st || a st = true ->
  (a st=true /\ target st=word st 236636) \/ (b st=true /\ target st=word st 236665).
Proof.
  intro F. destruct (arbitration _ _ H F) as [X Y]. rewrite payload.
  destruct (wa st) eqn:I,(wb st) eqn:J;[| | |discriminate].
  - left. split;[exact (proj1 (proj1 (andb_true_iff _ _) I))|].
    rewrite (Y eq_refl eq_refl),Z.lor_diag. reflexivity.
  - left. split;[exact (proj1 (proj1 (andb_true_iff _ _) I))|apply Z.lor_0_r].
  - right. split;[exact (proj1 (proj1 (andb_true_iff _ _) J))|apply Z.lor_0_l].
Qed.
End Net.
End RobPacket.
