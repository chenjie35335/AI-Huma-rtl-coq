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
Module ReadGuard.
Import PhysicalGuard.
Section Run.
Variables (d st : State).
Hypothesis H : observed d st.
Local Notation C := (drive _ _ H).
Local Notation D := (lookup _ _ H).
Local Notation high i := (read d st i true).
Lemma invert_gate k x y p n q r s t :
  row_at cells p n = Some (gate k x y) -> typed q r x -> typed s t y ->
  high k -> high x /\ high y.
Proof.
  intros R X Y K.
  destruct (at_bit _ _ D x _ _ X) as [u A], (at_bit _ _ D y _ _ Y) as [v B].
  pose proof (and_pin _ _ C D _ _ _ _ _ _ _ R A B) as Q.
  unfold read in Q,K. rewrite K in Q. destruct u,v; try discriminate; auto.
Qed.
Lemma trigger g k a p n m i j :
  row_at cells p n = Some (mux k a) ->
  row_at outputs 0 m = Some (eqn g (node k)) ->
  typed i j a -> DutTrace.signal st g 1 1 -> high a.
Proof.
  intros R Q T [_ G]. destruct (at_bit _ _ D _ _ _ T) as [x A].
  destruct x; [exact A|].
  assert (B : read d st k false).
  { apply (computed _ _ C D _ _ _ _ _ R).
    unfold NS.rhs, mux, eqn, RV.resize, RV.cast, node. cbn [RV.rhs evalExpr].
    unfold read in A. now rewrite A. }
  assert (Y : NS.rhs d st (eqn g (node k)) = one 0).
  { unfold NS.rhs, eqn, RV.resize, RV.cast, node. cbn [RV.rhs evalExpr].
    unfold read in B. now rewrite B. }
  pose proof (NS.driver_value _ _ _ _ _ _ _ (expose _ _ H) Q eq_refl (output_decl _ _ H _ _ _ Q) Y) as Z.
  change (sfind g st = one 0) in Z. rewrite Z in G. discriminate.
Qed.
Lemma not5 k a p n q r x :
  row_at cells p n = Some (eqn k (VExprUniOp VUniNot (node a))) ->
  located q r a 5 -> DutTrace.signal st a 5 x -> high k -> x=0.
Proof.
  intros R T S K. pose proof (read_at _ _ H _ _ _ _ _ T S) as A.
  assert (B : read d st k (x =? 0)).
  { apply (computed _ _ C D _ _ _ _ _ R).
    unfold NS.rhs,eqn,RV.resize,RV.cast,node. cbn [RV.rhs evalExpr sfbits].
    unfold rd in A. rewrite A.
    change (value 1 (Z.land ((Z.b2z ((x mod 2^5) =? 0) mod 2) mod 2) 1) = one (Z.b2z (x =? 0))).
    rewrite (Z.mod_small _ _ (proj1 S)). destruct (x =? 0); reflexivity. }
  unfold read in B,K. rewrite K in B. destruct (x =? 0) eqn:E; [now apply Z.eqb_eq|discriminate].
Qed.
Lemma equal5 x y :
  DutTrace.signal st 100686 5 x -> DutTrace.signal st 100701 5 y -> high 207899 -> x=y.
Proof.
  intros S T K.
  pose proof (read_at _ _ H 100686 5 821 386 _ ltac:(vm_compute;auto) S) as A.
  pose proof (read_at _ _ H 100701 5 436 936 _ ltac:(vm_compute;auto) T) as B.
  assert (Q : read d st 207899 (x =? y)).
  { apply (computed _ _ C D 821 497 207899 (test (node 100686) (node 100701)) _ ltac:(vm_compute;reflexivity)).
    unfold NS.rhs,eqn,RV.resize,RV.cast,test,node. cbn [RV.rhs evalExpr sfbits].
    unfold rd in A,B. rewrite A,B.
    change (value 1 (Z.land ((Z.b2z ((x mod 2^5) =? (y mod 2^5)) mod 2) mod 2) 1) = one (Z.b2z (x =? y))).
    rewrite (Z.mod_small _ _ (proj1 S)),(Z.mod_small _ _ (proj1 T)).
    destruct (x =? y); reflexivity. }
  unfold read in Q,K. rewrite K in Q. destruct (x =? y) eqn:E; [now apply Z.eqb_eq|discriminate].
Qed.
Lemma guard62 : DutTrace.signal st 362470 1 1 -> high 207890.
Proof.
  intro G. pose proof (trigger 362470 334314 103724 821%nat 794%nat 124 821%nat 684%nat
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G) as B103724.
  destruct (invert_gate 103724 103723 102855 821%nat 684%nat 821%nat 574%nat 50%nat 1%nat
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B103724) as [B103723 B102855].
  destruct (invert_gate 103723 103720 207890 821%nat 574%nat 821%nat 463%nat 109%nat 878%nat
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B103723) as [B103720 B207890].
  auto.
Qed.
Lemma guard63 : DutTrace.signal st 362472 1 1 -> high 100671.
Proof.
  intro G. pose proof (trigger 362472 334313 103726 821%nat 685%nat 126 821%nat 575%nat
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G) as B103726.
  destruct (invert_gate 103726 103720 102855 821%nat 575%nat 821%nat 463%nat 50%nat 1%nat
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B103726) as [B103720 B102855].
  destruct (invert_gate 103720 104581 100671 821%nat 463%nat 105%nat 113%nat 821%nat 385%nat
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B103720) as [B104581 B100671].
  auto.
Qed.
Lemma guard64 : DutTrace.signal st 362474 1 1 -> high 207893.
Proof.
  intro G. pose proof (trigger 362474 334312 103754 355%nat 546%nat 128 352%nat 406%nat
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G) as B103754.
  destruct (invert_gate 103754 103751 102855 352%nat 406%nat 348%nat 588%nat 50%nat 1%nat
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B103754) as [B103751 B102855].
  destruct (invert_gate 103751 103750 207893 348%nat 588%nat 346%nat 498%nat 109%nat 910%nat
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B103751) as [B103750 B207893].
  auto.
Qed.
Lemma guard65 : DutTrace.signal st 362476 1 1 -> high 100689.
Proof.
  intro G. pose proof (trigger 362476 334311 103776 352%nat 407%nat 130 348%nat 589%nat
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G) as B103776.
  destruct (invert_gate 103776 103750 102855 348%nat 589%nat 346%nat 498%nat 50%nat 1%nat
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B103776) as [B103750 B102855].
  destruct (invert_gate 103750 104581 100689 346%nat 498%nat 105%nat 113%nat 343%nat 486%nat
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B103750) as [B104581 B100689].
  auto.
Qed.
Lemma guard66 : DutTrace.signal st 362478 1 1 -> high 100671 /\ high 100689 /\ high 207899.
Proof.
  intro G. pose proof (trigger 362478 334310 103804 821%nat 938%nat 132 821%nat 828%nat
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G) as B103804.
  destruct (invert_gate 103804 103798 102855 821%nat 828%nat 821%nat 717%nat 50%nat 1%nat
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B103804) as [B103798 B102855].
  destruct (invert_gate 103798 104581 207916 821%nat 717%nat 105%nat 113%nat 821%nat 607%nat
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B103798) as [B104581 B207916].
  destruct (invert_gate 207916 207914 207899 821%nat 607%nat 821%nat 495%nat 821%nat 497%nat
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B207916) as [B207914 B207899].
  destruct (invert_gate 207914 100671 100689 821%nat 495%nat 821%nat 385%nat 343%nat 486%nat
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B207914) as [B100671 B100689].
  auto.
Qed.
End Run.
End ReadGuard.
