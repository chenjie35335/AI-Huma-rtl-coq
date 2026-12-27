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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode HumaDutLoadAddress
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutStoreTrace.
Import LoadLogic LoadDecode LoadAddress PhysicalGuard.
Module LoadTrace.
(* The history entries are flops in the actual monitor.  No output,
   comparator or guard is included in the alignment obligation. *)
Definition history st i key := word st (key + 35 * Z.of_nat i).
Definition data_history st i :=
  history st i 232190 = address st /\ history st i 232193 = size st.
Definition contract st i :=
  history st i 232192 = Z.b2z (enabled st) /\
  (enabled st = true -> data_history st i).
Lemma columns st i : (i < 8)%nat ->
  source st i ld_en = history st i 232192 /\
  source st i ld_addr = history st i 232190 /\
  source st i ld_width = history st i 232193.
Proof.
  intro I. do 8 (destruct i; [repeat split;reflexivity|]). lia.
Qed.
Lemma small_size st : 0 <= size st < 2^6.
Proof.
  unfold size. repeat match goal with |- context [if ?x then _ else _] => destruct x end;lia.
Qed.
Section Read.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma suppressed : B 100077 false -> target d st 19 /\ target d st 20.
Proof.
  intro Off. pose proof (lookup _ _ H) as D.
  destruct (at_bit d st D 104581 105 113 ltac:(vm_compute;reflexivity)) as [x X].
  destruct (at_bit d st D 102855 50 1 ltac:(vm_compute;reflexivity)) as [y Y].
  pose proof (and_pin d st (drive _ _ H) D 103134 104581 100077 832 339
    x false ltac:(vm_compute;reflexivity) X Off) as A.
  rewrite andb_false_r in A.
  pose proof (and_pin d st (drive _ _ H) D 103140 103134 102855 832 472
    false y ltac:(vm_compute;reflexivity) A Y) as P.
  pose proof (and_pin d st (drive _ _ H) D 103155 103134 102855 832 473
    false y ltac:(vm_compute;reflexivity) A Y) as Q.
  split; intro G; exfalso.
  - exact (StoreTrace.suppressed _ _ H 362384 334321 103140 833 86 38
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) P G).
  - exact (StoreTrace.suppressed _ _ H 362386 334320 103155 833 87 40
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Q G).
Qed.
Lemma payload i : PhysicalGuard.active st -> (i < 8)%nat ->
  (forall c, certified c -> Bus.selected st i c) ->
  (enabled st = true -> data_history st i) ->
  target d st 19 /\ target d st 20.
Proof.
  intros Act I Route D.
  destruct (decode_logic _ _ H Act) as (M & W & F & E & T).
  destruct (enabled st) eqn:L; [|exact (suppressed E)].
  destruct (D eq_refl) as [A U].
  destruct (columns st i I) as [_ [X Y]].
  pose proof (Route _ ld_addr_checked) as P.
  pose proof (Route _ ld_width_checked) as Q. unfold Bus.selected in P,Q.
  rewrite X,A in P. rewrite Y,U in Q.
  pose proof (output_address _ _ H Act L M W F) as R.
  rewrite (on_size _ L) in T.
  split.
  - intros _. apply (StoreTrace.equal_nodes _ _ _ _ 32 (address st)).
    + exact (read_at _ _ H 103928 32 105 89 _ ltac:(vm_compute;auto) P).
    + exact (proj2 R).
  - intros _. exists (bits 6 (size st)), (bits 6 (size st)).
    split; [exact (read_at _ _ H 103961 6 105 90 _ ltac:(vm_compute;auto) Q)|].
    split; [|reflexivity].
    destruct T as [Range T]. unfold ev,low,node,RV.num,RV.lit in *. cbn [evalExpr] in T |- *.
    rewrite T. change (value 6 (bitSlice (size st mod 2^7) 0 6) = value 6 (size st)).
    rewrite (Z.mod_small _ _ Range),bitSlice_alt by lia. unfold bitSlice'.
    rewrite Z.sub_0_r, Z.pow_0_r, Z.div_1_r, (Z.mod_small _ _ (small_size st)). reflexivity.
Qed.
Lemma valid i : PhysicalGuard.active st -> (i < 8)%nat ->
  (forall c, certified c -> Bus.selected st i c) ->
  history st i 232192 = Z.b2z (enabled st) ->
  target d st 17.
Proof.
  intros Act I Route A.
  destruct (decode_logic _ _ H Act) as (_ & _ & _ & E & _).
  pose proof (Route _ ld_en_checked) as P. unfold Bus.selected in P.
  rewrite (proj1 (columns st i I)), A in P.
  intros _. apply (StoreTrace.equal_nodes _ _ _ _ 1 (Z.b2z (enabled st))).
  - exact (read_at _ _ H 103897 1 105 88 _ ltac:(vm_compute;auto) P).
  - exact E.
Qed.
End Read.
Definition passes st j := Forall (DutTrace.guarded st) (nth j checker_ports []).
Lemma activate start env snapshots k j :
  DutTrace.legal start env snapshots k -> (17 <= j <= 70)%nat ->
  (forall d, observed d (fst (snapshots k)) -> active (fst (snapshots k)) ->
    target d (fst (snapshots k)) j) ->
  passes (fst (snapshots k)) j.
Proof.
  intros L R H. destruct (at_edge _ _ _ _ L) as [d F].
  apply Forall_forall. intros p P A.
  assert (T : In p (List.concat checker_ports))
    by (apply in_concat; exists (nth j checker_ports []); split;
        [apply nth_In;change (j < 71)%nat;lia|exact P]).
  pose proof (proj1 (Forall_forall _ _) (PhysicalGuard.on_trace _ _ _ _ L) p T A) as Act.
  exact (proj1 (Forall_forall _ _) (pass _ _ F _ R (H d F Act)) p P A).
Qed.
Theorem trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  (active (fst (snapshots k)) -> contract (fst (snapshots k)) (Slots.slot (env k))) ->
  forall j, In j [17;19;20]%nat -> passes (fst (snapshots k)) j.
Proof.
  intros L C j J.
  destruct (Slots.on_trace _ _ _ _ L) as [I Route].
  destruct J as [<- | [<- | [<- | []]]]; (refine (activate _ _ _ _ _ L _ _); [lia|]);
    intros d H Act; destruct (C Act) as [X Y].
  - exact (valid _ _ H _ Act I Route X).
  - exact (proj1 (payload _ _ H _ Act I Route Y)).
  - exact (proj2 (payload _ _ H _ Act I Route Y)).
Qed.
Theorem no_load start env snapshots k :
  DutTrace.legal start env snapshots k -> enabled (fst (snapshots k)) = false ->
  forall j, In j [19;20]%nat -> passes (fst (snapshots k)) j.
Proof.
  intros L N j J. destruct J as [<- | [<- | []]];
    (refine (activate _ _ _ _ _ L _ _); [lia|]); intros d H Act;
    destruct (decode_logic _ _ H Act) as (_ & _ & _ & E & _); rewrite N in E.
  - exact (proj1 (suppressed _ _ H E)).
  - exact (proj2 (suppressed _ _ H E)).
Qed.
End LoadTrace.
Print Assumptions LoadTrace.trace.
