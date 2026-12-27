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
From Huma Require Import HumaDutLoadDecode HumaDutLoadCore HumaDutCsr HumaDutCsrEvent
  HumaDutCsrAlias HumaDutCsrCommands HumaDutCsrPins HumaDutCsrTrace.
Import LoadLogic CsrCommands PhysicalEvent.
Module CsrExact.
(* This condition is both necessary and sufficient for all ten fields.
   It allows reads, suppressed writes and writes that leave zero. *)
Definition compatible st := forall j a, Unimplemented.address j = Some a ->
  DutTrace.signal st 216475 12 a -> effect st = 0.
Lemma broaden st : PhysicalCsr.supported st -> compatible st.
Proof.
  intros D j a A S. destruct (D _ _ A S) as [_ Z0].
  unfold effect,LoadDecode.accepted. destruct (flag st 208728); [reflexivity|].
  unfold flag,word. rewrite Z0. reflexivity.
Qed.
Lemma clear st : quiet st -> compatible st.
Proof. intros Q j a A S. exact (quiet_effect _ Q). Qed.

Lemma guards j :
  (27 <= j <= 61)%nat ->
  match pin_pair j with
  | Some (_,_,_,g,_,_) => row_at outputs 0 (2*j) = Some (eqn g (node 334309))
  | _ => False end.
Proof.
  intro R. do 27 (destruct j; [lia|]).
  do 35 (destruct j; [vm_compute;reflexivity|]). lia.
Qed.
Section Watch.
Variables d st : State.
Hypothesis H : observed d st.
Lemma report :
  PhysicalGuard.active st -> DutTrace.signal st 334309 1 1.
Proof.
  intros [A L].
  assert (X : PhysicalGuard.read d st 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A).
  assert (Y : PhysicalGuard.read d st 102855 true) by
    exact (read_at _ _ H 102855 1 50 1 1 ltac:(vm_compute;auto) L).
  pose proof (gate_and _ _ H 103830 109 843 104581 102855 _ _ ltac:(vm_compute;reflexivity) X Y) as U.
  apply (PhysicalGuard.field d st _ true).
  apply (compute _ _ H 334309 1 115 28
    (VExprCond (node 103830) (RV.lit 1 1) (RV.lit 1 0)) 1 ltac:(vm_compute;reflexivity)).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in U.
  rewrite U. reflexivity.
Qed.
Lemma check p n r k x :
  row_at cells p n = Some (eqn r (test Bank.zero (node k))) ->
  good d st 32 (node k) x ->
  sfind r st = one (Z.b2z (0 =? x)).
Proof.
  intros T [R X]. rewrite <- (read_eq _ _ _ (proj1 (lookup _ _ H _ _ _ T))).
  apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,test,Bank.zero,RV.resize,RV.cast. cbn [evalExpr sfbits].
  fold (ev d st). rewrite X.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (0 =? x mod 2^32)))) = one (Z.b2z (0 =? x))).
  rewrite (Z.mod_small _ _ R). destruct (0 =? x);reflexivity.
Qed.
Lemma on_hit j a :
  PhysicalGuard.active st -> (27 <= j <= 61)%nat ->
  Unimplemented.address j = Some a -> DutTrace.signal st 216475 12 a ->
  (passes st j <-> effect st = 0).
Proof.
  intros Act J A S.
  destruct (Unimplemented.pins _ _ A) as (off & ids & k & p & n & r & g & v & C & _ & K & P).
  pose proof (run _ _ H _ _ _ Act C S) as X. rewrite K in X.
  pose proof (guards j J) as Guard. pose proof (pairs_exact j ltac:(lia)) as Tag.
  unfold tagged in Tag. rewrite P in Guard,Tag. destruct Tag as [I [T O]].
  pose proof (CsrAlias.driven H 115%nat 28%nat 334309 _ _ ltac:(vm_compute;auto) Guard) as G.
  assert (R : located p n r 1) by (unfold located;rewrite T;split;reflexivity).
  pose proof (CsrAlias.driven H _ _ _ _ _ R O) as V.
  assert (A0 : DutTrace.signal st g 1 1).
  { destruct (report Act) as [D E]. split; [exact D|now rewrite G]. }
  unfold passes. rewrite (nth_error_nth _ _ [] I),Forall_cons_iff.
  pose proof (check _ _ _ _ _ T X) as Q.
  split.
  - intros [B _]. destruct (B A0) as [_ Y]. cbn [snd] in Y. rewrite V,Q in Y.
    destruct (Z.eqb_spec 0 (effect st)); [congruence|discriminate].
  - intros F. split; [|constructor]. intros _. split; [change (0 <= 1 < 2);lia|].
    cbn [snd]. now rewrite V,Q,F.
Qed.
End Watch.
Theorem exact_bank start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in
  PhysicalGuard.active st ->
  ((forall j a, Unimplemented.address j = Some a -> passes st j) <-> compatible st).
Proof.
  intros L st Act. destruct (at_edge _ _ _ _ L) as [d H].
  assert (R : forall j a, Unimplemented.address j = Some a -> (27 <= j <= 61)%nat).
  { intros j a A. do 27 (destruct j;[discriminate|]). do 35 (destruct j;[lia|]). discriminate. }
  split.
  - intros All j a A S. exact (proj1 (on_hit _ _ H j a Act (R _ _ A) A S) (All _ _ A)).
  - intros D j a A.
    destruct (typed _ _ H 486 294 216475 12 ltac:(vm_compute;auto)) as [_ [x X]].
    destruct (Z.eq_dec a x) as [-> | N].
    + exact (proj2 (on_hit _ _ H j _ Act (R _ _ A) A X) (D _ _ A X)).
    + apply (Unimplemented.address_miss _ _ _ _ _ _ L A).
      intros [_ U]. destruct X as [_ Y]. rewrite Y in U. inversion U;congruence.
Qed.
End CsrExact.
