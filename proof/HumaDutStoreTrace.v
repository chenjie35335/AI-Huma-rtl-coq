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
From Huma Require Import HumaDutFrame HumaDutStore HumaStore LatestVisibleWrite.
Import Frame NativeStore.
Module StoreTrace.
Definition low_signal st k w n x :=
  exists a, DutTrace.signal st k w a /\ a mod 2^n = x.
Definition payload st pa w data ref :=
  DutTrace.signal st 103992 32 pa /\ DutTrace.signal st 100104 32 pa /\
  DutTrace.signal st 104019 6 w /\ low_signal st 100016 7 6 w /\
  DutTrace.signal st 104048 32 data /\ low_signal st 100014 64 32 ref.
Definition outputs_ok st :=
  forall i, In i [18;21;22;23]%nat -> Forall (DutTrace.guarded st) (nth i checker_ports []).
Section Run.
Variables (d st : State).
Hypothesis H : observed d st.
Local Notation R := (rd d st).
Local Notation E := (ev d st).
Lemma low_read p n k w l x :
  located p n k w -> 0 < l <= 32 -> low_signal st k w l x ->
  E (low k l) = value l x.
Proof.
  intros T L [a [S <-]].
  pose proof (read_at _ _ H _ _ _ _ _ T S) as A.
  unfold ev, low, node, RV.num, RV.lit. cbn [evalExpr]. unfold rd in A. rewrite A.
  destruct S as [B _].
  change (value ((l-1) mod 2^32 - 0 + 1) (bitSlice (a mod 2^w) 0 ((l-1) mod 2^32+1)) = value l (a mod 2^l)).
  rewrite (Z.mod_small (l-1) (2^32)) by lia.
  replace (l-1-0+1) with l by lia. replace (l-1+1) with l by lia.
  rewrite (Z.mod_small _ _ B), bitSlice_alt by lia. unfold bitSlice'.
  now rewrite Z.sub_0_r, Z.pow_0_r, Z.div_1_r.
Qed.
Lemma equal_nodes i j w x :
  R i = value w x -> R j = value w x ->
  boundary d st (test (node i) (node j)).
Proof.
  intros A B. exists (bits w x),(bits w x). exact (conj A (conj B eq_refl)).
Qed.

Lemma enabled b :
  DutTrace.signal st 103987 1 b -> DutTrace.signal st 100103 1 b ->
  target d st 18.
Proof.
  intros X Y _. apply (equal_nodes _ _ 1 b).
  - exact (read_at _ _ H 103987 1 105 92 b ltac:(vm_compute;auto) X).
  - exact (read_at _ _ H 100103 1 832 202 b ltac:(vm_compute;auto) Y).
Qed.
Lemma store_data w data ref :
  DutTrace.signal st 104048 32 data ->
  low_signal st 100014 64 32 ref ->
  E (low 100016 6) = value 6 w -> sizes w ->
  Z.land (Z.lxor data ref) (spec_mask w) = 0 ->
  target d st 23.
Proof.
  intros A B W L M _.
  pose proof (read_at _ _ H 104048 32 105 95 data ltac:(vm_compute;auto) A) as X.
  pose proof (low_read 827 186 100014 64 32 ref ltac:(vm_compute;auto) ltac:(lia) B) as Y.
  assert (Bound : 0 <= ref < 2^32).
  { destruct B as [x [_ <-]]. apply Z.mod_pos_bound. lia. }
  pose proof (diff d st H _ _ X Y (proj1 A) Bound) as XOR.
  pose proof (HumaStoreChecker.bitwise_bounded Z.lxor xorb data ref 32
    Z.lxor_spec eq_refl ltac:(lia) (proj1 A) Bound) as Range.
  exists (bits 64 0). split; [|reflexivity].
  exact (compare_mask _ _ H _ w XOR (masks _ _ H _ W L) Range M L).
Qed.
Lemma store_payload pa w data ref :
  payload st pa w data ref -> sizes w ->
  Z.land (Z.lxor data ref) (spec_mask w) = 0 ->
  target d st 21 /\ target d st 22 /\ target d st 23.
Proof.
  intros (A & B & C & D & X & Y) L M.
  pose proof (low_read 279 555 100016 7 6 w ltac:(vm_compute;auto) ltac:(lia) D) as W.
  split.
  - intros _. apply (equal_nodes _ _ 32 pa).
    + exact (read_at _ _ H 103992 32 105 93 pa ltac:(vm_compute;auto) A).
    + exact (read_at _ _ H 100104 32 832 205 pa ltac:(vm_compute;auto) B).
  - split; [|exact (store_data _ _ _ X Y W L M)].
    intros _. exists (bits 6 w),(bits 6 w).
    split; [exact (read_at _ _ H 104019 6 105 94 w ltac:(vm_compute;auto) C)|].
    exact (conj W eq_refl).
Qed.
Import PhysicalGuard.
Lemma suppressed g k a p n m :
  row_at cells p n = Some (mux k a) ->
  row_at outputs 0 m = Some (eqn g (node k)) ->
  read d st a false -> ~ DutTrace.signal st g 1 1.
Proof.
  intros U V A [_ X].
  assert (B : R k = value 1 0).
  { apply (compute _ _ H k 1 p n (VExprCond (node a) (RV.lit 1 1) (RV.lit 1 0)) 0 U).
    unfold node,RV.resize,RV.cast,ev. cbn [evalExpr]. unfold read in A. now rewrite A. }
  assert (Y : NS.rhs d st (eqn g (node k)) = one 0).
  { unfold NS.rhs, eqn, RV.resize, RV.cast, node. cbn [RV.rhs evalExpr].
    unfold rd in B. now rewrite B. }
  pose proof (NS.driver_value _ _ _ _ _ _ _ (expose _ _ H) V eq_refl
    (output_decl _ _ H _ _ _ V) Y) as Z.
  change (sfind g st = one 0) in Z. rewrite Z in X. discriminate.
Qed.
Lemma no_payload :
  DutTrace.signal st 100103 1 0 ->
  target d st 21 /\ target d st 22 /\ target d st 23.
Proof.
  intro Off.
  assert (B : read d st 100103 false) by
    exact (read_at _ _ H 100103 1 832 202 0 ltac:(vm_compute;auto) Off).
  pose proof (lookup _ _ H) as D.
  destruct (at_bit d st D 104581 105 113 ltac:(vm_compute;reflexivity)) as [x X].
  destruct (at_bit d st D 102855 50 1 ltac:(vm_compute;reflexivity)) as [y Y].
  pose proof (and_pin d st (drive _ _ H) D 103174 104581 100103 832 337
    x false ltac:(vm_compute;reflexivity) X B) as A.
  rewrite andb_false_r in A.
  pose proof (and_pin d st (drive _ _ H) D 103175 103174 102855 832 470
    false y ltac:(vm_compute;reflexivity) A Y) as P.
  pose proof (and_pin d st (drive _ _ H) D 103200 103174 102855 832 471
    false y ltac:(vm_compute;reflexivity) A Y) as Q.
  split; [|split]; intro G; exfalso.
  - exact (suppressed 362388 334319 103175 833 84 42
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) P G).
  - exact (suppressed 362390 334318 103200 833 85 44
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Q G).
  - exact (suppressed 362392 334318 103200 833 85 46
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Q G).
Qed.
End Run.
(* The trace boundary uses pre-comparison wires. For the two widened
   reference buses only the bits consumed by CheckerWithAction matter. *)
Inductive sources (st : State) : Prop :=
| Write wb p earlier q r flag newer ds older data rs2 f pa :
    prefix_ok wb p earlier = true ->
    q = cursor p earlier -> wb q = true ->
    replay 0 (data_step q r flag) (newer ++ ds :: older) data ->
    Forall (fun cycle => sd_port q r flag cycle = None) newer ->
    sd_port q r flag ds = Some rs2 ->
    aligned f (pa mod 4) ->
    DutTrace.signal st 103987 1
      (Z.b2z (store_valid wb p earlier (Lane true 6 0 q) false false false false)) ->
    DutTrace.signal st 100103 1 1 ->
    DutTrace.signal st 104019 6 (width f) ->
    low_signal st 100016 7 6 (8 * 2^f) ->
    DutTrace.signal st 103992 32 pa -> DutTrace.signal st 100104 32 pa ->
    DutTrace.signal st 104048 32 data ->
    low_signal st 100014 64 32 (Z.land rs2 (spec_mask (8 * 2^f))) ->
    sources st
| NoWrite wb p earlier l flush sup sc pass :
    (flush = true \/ is_store l = false) ->
    DutTrace.signal st 103987 1 (Z.b2z (store_valid wb p earlier l flush sup sc pass)) ->
    DutTrace.signal st 100103 1 0 ->
    sources st.

Theorem from_history d st :
  observed d st -> sources st -> outputs_ok st.
Proof.
  intros H S.
  assert (T : target d st 18 /\ target d st 21 /\ target d st 22 /\ target d st 23).
  { destruct S as [wb p earlier q r flag newer ds older data rs2 f pa
          Prefix Ptr Ready Run Quiet SD Align WE SV DW SW DA SA DD Data
       | wb p earlier l flush sup sc pass Off WE SV].
    - destruct (ordinary_store_action wb p earlier q r flag newer ds older data rs2 f
        (pa mod 4) Prefix Ptr Ready Run Quiet SD Align) as [On [Width [_ [_ [Compare _]]]]].
      rewrite On in WE. rewrite Width in DW.
      split; [exact (enabled _ _ H 1 WE SV)|].
      apply (store_payload d st H pa (8*2^f) data (Z.land rs2 (spec_mask (8*2^f)))).
      + exact (conj DA (conj SA (conj DW (conj SW (conj DD Data))))).
      + destruct Align as [[-> _]|[[-> _]|[-> _]]]; [left|right;left|right;right]; reflexivity.
      + exact Compare.
    - assert (E : store_valid wb p earlier l flush sup sc pass = false).
      { destruct Off as [->|N]; [apply store_flush|now apply no_store_action]. }
      rewrite E in WE. exact (conj (enabled _ _ H 0 WE SV) (no_payload _ _ H SV)). }
  destruct T as [A [B [C D]]]. intros i L. apply (pass _ _ H).
  all: destruct L as [<-|[<-|[<-|[<-|[]]]]]; first [assumption|lia].
Qed.
Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  (PhysicalGuard.active (fst (snapshots k)) -> sources (fst (snapshots k))) ->
  outputs_ok (fst (snapshots k)).
Proof.
  intros Legal Source i L. destruct (at_edge _ _ _ _ Legal) as [d F].
  apply Forall_forall. intros p P A.
  assert (T : In p (List.concat checker_ports)).
  { apply in_concat. exists (nth i checker_ports []). split; [|exact P].
    apply nth_In. change (i < 71)%nat. destruct L as [<-|[<-|[<-|[<-|[]]]]]; lia. }
  pose proof (proj1 (Forall_forall _ _) (PhysicalGuard.on_trace _ _ _ _ Legal) p T A) as Live.
  exact (proj1 (Forall_forall _ _) (from_history _ _ F (Source Live) i L) p P A).
Qed.
End StoreTrace.
Print Assumptions StoreTrace.on_trace.
