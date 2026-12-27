From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep
  HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutCsr.
Import Bank.
Module PhysicalEvent.
Definition raised (code : Z) := negb (code =? 0).
Definition sources st :=
  exists code sync,
    DutTrace.signal st 208710 4 code /\
    DutTrace.signal st 99521 1 (Z.b2z sync) /\
    DutTrace.signal st 232765 1 (Z.b2z (raised code || sync)) /\
    DutTrace.signal st 232766 1 (Z.b2z (raised code)).
Lemma source_read {d st} (F : Frame d st) p n k w x :
    typed p n k w -> DutTrace.signal st k w x ->
    wfind d [] st HMapEmpty k = word w x.
Proof.
  intros T [_ E]. destruct (defined F _ _ _ _ T) as [y [[_ Y] W]].
  rewrite E in Y. inversion Y; subst; assumption.
Qed.
Ltac small_code code B :=
  assert (Bound : (Z.to_nat code < 16)%nat) by lia;
  replace code with (Z.of_nat (Z.to_nat code)) by lia;
  revert Bound; generalize (Z.to_nat code); intros n;
  do 16 (destruct n; [intros; reflexivity|]); lia.
Definition packed := VExprBinOp VBinBOr
    (VExprBinOp VBinShl (RV.cast 32 (RV.lit 28 0)) (RV.num 4)) (node 208710).
Lemma irq {d st} (F : Frame d st) code sync :
  DutTrace.signal st 208710 4 code ->
  DutTrace.signal st 99521 1 (Z.b2z sync) ->
  PhysicalGuard.active st ->
  wfind d [] st HMapEmpty 100663 = word 1 (Z.b2z (raised code || sync)) /\
  wfind d [] st HMapEmpty 103245 = word 1 (Z.b2z (raised code)).
Proof.
  intros C S [A _]. unfold PhysicalGuard.selected in A.
  pose proof (source_read F 134%nat 46%nat 208710 4 code ltac:(vm_compute;split;reflexivity) C) as X.
  pose proof (source_read F 831%nat 429%nat 99521 1 (Z.b2z sync) ltac:(vm_compute;split;reflexivity) S) as Y.
  pose proof (source_read F 105%nat 113%nat 104581 1 1 ltac:(vm_compute;split;reflexivity) A) as En.
  pose proof (proj1 C) as B.
  assert (R : wfind d [] st HMapEmpty 208717 = word 1 (Z.b2z (raised code))).
  { apply (computed F 156%nat 943%nat _ _ (VExprUniOp VUniOr (node 208710)));
      [vm_compute; reflexivity|].
    unfold node, RV.resize, RV.cast. cbn [evalExpr sfbits]. rewrite X. small_code code B. }
  assert (T : wfind d [] st HMapEmpty 208728 = word 1 (Z.b2z (raised code))).
  { apply (computed F 160%nat 14%nat _ _ (VExprBinOp VBinBAnd (node 104581) (node 208717)));
      [vm_compute; reflexivity|].
    unfold node, RV.resize, RV.cast. cbn [evalExpr sfbits]. rewrite En,R.
    destruct (raised code); reflexivity. }
  assert (U : wfind d [] st HMapEmpty 99991 = word 1 (Z.b2z sync)).
  { apply (computed F 832%nat 208%nat _ _ (VExprBinOp VBinBAnd (node 104581) (node 99521)));
      [vm_compute; reflexivity|].
    unfold node, RV.resize, RV.cast. cbn [evalExpr sfbits]. rewrite En,Y.
    destruct sync; reflexivity. }
  assert (E : wfind d [] st HMapEmpty 100663 = word 1 (Z.b2z (raised code || sync))).
  { apply (computed F 832%nat 344%nat _ _ (VExprBinOp VBinBOr (node 208728) (node 99991)));
      [vm_compute; reflexivity|].
    unfold node, RV.resize, RV.cast. cbn [evalExpr sfbits]. rewrite T,U.
    destruct (raised code),sync; reflexivity. }
  split; [exact E|].
  assert (Q : wfind d [] st HMapEmpty 100071 = word 32 code).
  { apply (computed F 832%nat 476%nat _ _ (VExprCond (node 100663) packed zero));
      [vm_compute; reflexivity|].
    unfold packed, node, RV.resize, RV.cast. cbn [evalExpr sfbits]. rewrite E,X.
    destruct sync; small_code code B. }
  apply (computed F 833%nat 90%nat _ _ (VExprUniOp VUniOr (node 100071)));
    [vm_compute; reflexivity|].
  unfold node, RV.resize, RV.cast. cbn [evalExpr sfbits]. rewrite Q. small_code code B.
Qed.

Definition passes (st : State) (i : nat) :=
  Forall (DutTrace.guarded st) (nth i checker_ports []).
Lemma direct {d st} (F : Frame d st) i p n k g v a b w x :
  (17 <= i <= 70)%nat ->
  pin_pair i = Some (p,n,k,g,v,test (node a) (node b)) ->
  wfind d [] st HMapEmpty a = word w x ->
  wfind d [] st HMapEmpty b = word w x -> passes st i.
Proof.
  intros Range P X Y.
  pose proof (layout _ _ F _ Range) as L.
  apply (NS.observed _ _ _ (drivers _ _ F) (observer _ _ F) Range L).
  unfold NS.layout in L. unfold port_observation. rewrite P in L |- *.
  split; [apply lookup; exact (proj1 L)|].
  intros _. unfold boundary, test, same.
  exists (HMapBits (Build_SZ x w false)), (HMapBits (Build_SZ x w false)).
  split; [exact X|split; [exact Y|reflexivity]].
Qed.
Lemma when_active start env snapshots cycle i :
  DutTrace.legal start env snapshots cycle ->
  (i < 71)%nat ->
  (PhysicalGuard.active (fst (snapshots cycle)) -> passes (fst (snapshots cycle)) i) ->
  passes (fst (snapshots cycle)) i.
Proof.
  intros L R H. apply Forall_forall; intros p P A.
  assert (T : In p (List.concat checker_ports))
    by (apply in_concat; exists (nth i checker_ports []); split; [apply nth_In; exact R|exact P]).
  pose proof (proj1 (Forall_forall _ _) (PhysicalGuard.on_trace _ _ _ _ L) p T A) as Act.
  exact (proj1 (Forall_forall _ _) (H Act) p P A).
Qed.

(* The only remaining alignment is event classification before the
   reference's enable and priority logic, against the sampled DUT flops. *)
Theorem trace start env snapshots cycle :
  DutTrace.legal start env snapshots cycle ->
  (PhysicalGuard.active (fst (snapshots cycle)) -> sources (fst (snapshots cycle))) ->
  forall i, (25 <= i <= 26)%nat -> passes (fst (snapshots cycle)) i.
Proof.
  intros L H i R. apply (when_active _ _ _ _ i L ltac:(lia)). intro Act.
  destruct (H Act) as (code & sync & C & S & E & I).
  destruct (from_trace _ _ _ _ L) as [d F].
  destruct (irq F _ _ C S Act) as [X Y].
  assert (i=25%nat \/ i=26%nat) as [-> | ->] by lia.
  - refine (direct F 25%nat 832%nat 477%nat 103231 362396 362397 232765 100663
      _ _ ltac:(lia) eq_refl _ X).
    exact (source_read F 846%nat 799%nat 232765 1 _ ltac:(vm_compute;split;reflexivity) E).
  - refine (direct F 26%nat 833%nat 200%nat 103254 362398 362399 232766 103245
      _ _ ltac:(lia) eq_refl _ Y).
    exact (source_read F 846%nat 800%nat 232766 1 _ ltac:(vm_compute;split;reflexivity) I).
Qed.
End PhysicalEvent.
