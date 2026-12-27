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
From Huma Require Import HumaDutCsrAbsent.
Import Absent.
Module Unimplemented.

(* CSR address selected in the physical reference. This wire is zero on
   interrupts, bubbles and fetch faults. Only the register addressed by a
   CSR instruction can require an implementation-specific exception. *)
Definition address (i : nat) : option Z :=
  match i with
  | 36%nat => Some 0x306
  | 44%nat => Some 0x106
  | 54%nat => Some 0x3a0
  | 55%nat => Some 0x3a1
  | 56%nat => Some 0x3a2
  | 57%nat => Some 0x3a3
  | 58%nat => Some 0x3b0
  | 59%nat => Some 0x3b1
  | 60%nat => Some 0x3b2
  | 61%nat => Some 0x3b3
  | _ => None
  end.

Lemma pins i a :
  address i = Some a ->
  exists off ids k p n key g v,
    cone off a ids /\ 0 <= a < 2^12 /\ nth 31 ids 0 = k /\
    pin_pair i = Some (p,n,key,g,v,test zero (node k)).
Proof.
  repeat first [discriminate | destruct i].
  all: intro A; inversion A; subst a.
  - do 8 eexists. split; [exact cone36|]. split; [lia|]. split; reflexivity.
  - do 8 eexists. split; [exact cone44|]. split; [lia|]. split; reflexivity.
  - do 8 eexists. split; [exact cone54|]. split; [lia|]. split; reflexivity.
  - do 8 eexists. split; [exact cone55|]. split; [lia|]. split; reflexivity.
  - do 8 eexists. split; [exact cone56|]. split; [lia|]. split; reflexivity.
  - do 8 eexists. split; [exact cone57|]. split; [lia|]. split; reflexivity.
  - do 8 eexists. split; [exact cone58|]. split; [lia|]. split; reflexivity.
  - do 8 eexists. split; [exact cone59|]. split; [lia|]. split; reflexivity.
  - do 8 eexists. split; [exact cone60|]. split; [lia|]. split; reflexivity.
  - do 8 eexists. split; [exact cone61|]. split; [lia|]. split; reflexivity.
Qed.

Theorem address_miss start env snapshots cycle i a :
  DutTrace.legal start env snapshots cycle ->
  address i = Some a ->
  ~ DutTrace.signal (fst (snapshots cycle)) 216475 12 a ->
  Forall (DutTrace.guarded (fst (snapshots cycle))) (nth i checker_ports []).
Proof.
  intros Legal A H.
  assert (Range : (17 <= i <= 70)%nat).
  { do 17 (destruct i; [discriminate|]). do 45 (destruct i; [lia|]). discriminate. }
  destruct (from_trace _ _ _ _ Legal) as [d F].
  destruct (pins _ _ A) as (off & ids & k & p & n & key & g & v & C & R & K & P).
  pose proof (cone_zero F _ _ _ C R H) as Z0. rewrite K in Z0.
  pose proof (layout _ _ F i Range) as L.
  apply (NS.observed _ _ _ (drivers _ _ F) (observer _ _ F) Range L).
  unfold NS.layout in L. unfold port_observation. rewrite P in L |- *.
  split; [apply lookup; exact (proj1 L)|].
  intros _. unfold boundary, test, same.
  exists (HMapBits (Build_SZ 0 32 false)), (HMapBits (Build_SZ 0 32 false)).
  split; [reflexivity|split; [exact Z0|reflexivity]].
Qed.

(* In any given cycle one address is examined for the entire bank. This
   yields a simultaneous statement without excluding any instruction. *)
Theorem other_addresses start env snapshots cycle :
  DutTrace.legal start env snapshots cycle ->
  exists x, DutTrace.signal (fst (snapshots cycle)) 216475 12 x /\
    forall i a, address i = Some a -> a <> x ->
      Forall (DutTrace.guarded (fst (snapshots cycle))) (nth i checker_ports []).
Proof.
  intro L. destruct (from_trace _ _ _ _ L) as [d F].
  destruct (defined F 486%nat 294%nat 216475 12 ltac:(vm_compute; split; reflexivity))
    as [x [S _]].
  exists x. split; [exact S|]. intros i a A N.
  apply (address_miss _ _ _ _ _ _ L A).
  intros [_ H]. destruct S as [_ T]. rewrite T in H. inversion H. congruence.
Qed.

(* The generated takeInterrupt wire selects zero before CSR decoding. *)
Theorem interrupt start env snapshots cycle :
  DutTrace.legal start env snapshots cycle ->
  DutTrace.signal (fst (snapshots cycle)) 208728 1 1 ->
  forall i a, address i = Some a ->
    Forall (DutTrace.guarded (fst (snapshots cycle))) (nth i checker_ports []).
Proof.
  intros L [_ I] i a A.
  apply (address_miss _ _ _ _ _ _ L A).
  destruct (from_trace _ _ _ _ L) as [d F].
  destruct (defined F 160%nat 14%nat 208728 1 ltac:(vm_compute;split;reflexivity))
    as [g [[_ G] Guard]]. rewrite G in I. inversion I; subst g.
  destruct (defined F 484%nat 137%nat 216465 12 ltac:(vm_compute;split;reflexivity))
    as [v [_ V]].
  assert (E : wfind d [] (fst (snapshots cycle)) HMapEmpty 216475 = word 12 0).
  { apply (computed F 486%nat 294%nat _ _
      (VExprCond (node 208728) (RV.lit 12 0) (node 216465)) _).
    - vm_compute; reflexivity.
    - unfold RV.resize, RV.cast, node. cbn [evalExpr]. rewrite Guard,V. reflexivity. }
  intros [_ H]. destruct (defined F 486%nat 294%nat 216475 12 ltac:(vm_compute;split;reflexivity))
    as [x [[_ S] X]]. rewrite H in S. rewrite E in X. unfold word in X.
  assert (a = 0) by congruence. subst a.
  repeat first [discriminate | destruct i].
Qed.
End Unimplemented.
Print Assumptions Unimplemented.address_miss.
Print Assumptions Unimplemented.interrupt.
