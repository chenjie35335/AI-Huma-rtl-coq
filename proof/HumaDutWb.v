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
From Huma Require Import HumaDutWbBase HumaDutWbSelect.
Module WB.
Import WbBase WbSelect PhysicalGuard.

(* The remaining refinement question concerns the two source events, prior
   to the observation logic. A suppressed write and a write to x0 both
   have architectural destination zero. Data are relevant only on writes.
   The packed reference result is 63 bits in the generated netlist. *)
Definition destination (wen : bool) (rd : Z) := if wen then rd else 0.
Definition sources st :=
  forall wen rd data trap addr result,
  DutTrace.signal st 104753 1 (Z.b2z wen) ->
  DutTrace.signal st 104781 5 rd ->
  DutTrace.signal st 104791 32 data ->
  DutTrace.signal st 100663 1 (Z.b2z trap) ->
  DutTrace.signal st 100712 5 addr ->
  DutTrace.signal st 99998 63 result ->
  destination wen rd = destination (negb trap) addr /\
  (destination (negb trap) addr <> 0 ->
    data = result mod 2^32 /\ DutTrace.signal st (next_id addr) 32 data).

Definition writes b r := b && negb (r =? 0).
Lemma writes_iff b r : writes b r = negb (destination b r =? 0).
Proof. destruct b; reflexivity. Qed.

Section Frame.
Variables (d st : State).
Hypotheses (C : NS.drivers d st cells) (O : NS.drivers d st outputs)
 (D : table d st)
 (P : forall p n e, row_at outputs p n = Some e -> NS.declared d (RV.lhs e)).

(* Invert the output mux, reset gate and valid/specWrite gate. *)
Lemma gate_write g k t p n m u v b :
  row_at cells p n = Some (mux k t) ->
  row_at outputs 0 m = Some (eqn g (node k)) ->
  row_at cells u v = Some (gate t 103854 running) ->
  read d st 207943 b -> DutTrace.signal st g 1 1 -> b = true.
Proof.
  intros R Q G B [_ H]. destruct b; [reflexivity|].
  destruct (at_bit d st D selected 105%nat 113%nat ltac:(vm_compute;reflexivity)) as [s S].
  destruct (at_bit d st D running 50%nat 1%nat ltac:(vm_compute;reflexivity)) as [r L].
  pose proof (and_pin d st C D 103854 selected 207943 843%nat 583%nat s false
    ltac:(vm_compute;reflexivity) S B) as A.
  pose proof (and_pin d st C D _ _ _ _ _ _ _ G A L) as T.
  rewrite andb_false_r in T. change (read d st t false) in T.
  assert (M : read d st k false).
  { apply (computed _ _ C D _ _ _ _ _ R).
    unfold NS.rhs, mux, eqn, RV.resize, RV.cast, node. cbn [RV.rhs evalExpr].
    unfold read in T. now rewrite T. }
  assert (Y : NS.rhs d st (eqn g (node k)) = one 0).
  { unfold NS.rhs, eqn, RV.resize, RV.cast, node. cbn [RV.rhs evalExpr].
    unfold read in M. now rewrite M. }
  pose proof (NS.driver_value _ _ _ _ _ _ _ O Q eq_refl (P _ _ _ Q) Y) as Z.
  change (sfind g st = one 0) in Z. rewrite Z in H. discriminate.
Qed.

Lemma enables wen rd trap addr :
  read d st 104753 wen -> pin d st 104781 5 rd -> 0 <= rd < 2^5 ->
  read d st 100663 trap -> pin d st 100712 5 addr -> 0 <= addr < 2^5 ->
  read d st 207928 (writes wen rd) /\ read d st 207943 (writes (negb trap) addr).
Proof.
  intros W R X T A Y.
  pose proof (nonzero d st C D 109%nat 911%nat 207921 104781 rd ltac:(vm_compute;reflexivity) X R) as NR.
  pose proof (nonzero d st C D 843%nat 479%nat 207940 100712 addr ltac:(vm_compute;reflexivity) Y A) as NA.
  pose proof (flip d st C D 832%nat 478%nat 207939 100663 trap ltac:(vm_compute;reflexivity) T) as OK.
  split.
  - exact (and_pin d st C D 207928 104753 207921 115%nat 31%nat _ _ ltac:(vm_compute;reflexivity) W NR).
  - exact (and_pin d st C D 207943 207939 207940 843%nat 546%nat _ _ ltac:(vm_compute;reflexivity) OK NA).
Qed.

Lemma aligned :
  sources st ->
  exists b, read d st 207943 b /\
   same d st (node 207928) (node 207943) /\
   (b = true ->
    same d st (node 104781) (node 100712) /\
    same d st (node 104791) (low 99998 32) /\
    same d st (node 104791) (node 208363)).
Proof.
  intro S.
  destruct (at_bit d st D 104753 105%nat 119%nat ltac:(vm_compute;reflexivity)) as [wen W].
  destruct (at_bit d st D 100663 832%nat 344%nat ltac:(vm_compute;reflexivity)) as [trap T].
  destruct (word d st D 105%nat 120%nat 104781 5 ltac:(vm_compute;auto)) as [rd [X R]].
  destruct (word d st D 122%nat 688%nat 104791 32 ltac:(vm_compute;auto)) as [data [Y V]].
  destruct (word d st D 843%nat 442%nat 100712 5 ltac:(vm_compute;auto)) as [addr [A U]].
  destruct (word d st D 845%nat 28%nat 99998 63 ltac:(vm_compute;auto)) as [result [L Z]].
  destruct (S wen rd data trap addr result (field _ _ _ _ W)
    (conj X (observed_pin _ _ _ _ _ R)) (conj Y (observed_pin _ _ _ _ _ V))
    (field _ _ _ _ T) (conj A (observed_pin _ _ _ _ _ U)) (conj L (observed_pin _ _ _ _ _ Z)))
    as [Dest Value].
  destruct (enables _ _ _ _ W R X T U A) as [DUT Ref].
  exists (writes (negb trap) addr). split; [exact Ref|].
  split.
  - rewrite writes_iff,Dest,<- writes_iff in DUT.
    unfold same,node. cbn [evalExpr]. unfold read in DUT,Ref. rewrite DUT,Ref.
    eexists; eexists; repeat split; reflexivity.
  - intro En. rewrite writes_iff, negb_true_iff, Z.eqb_neq in En.
    destruct (Value En) as [Data Next].
    assert (Addr : rd = addr /\ addr <> 0).
    { clear -Dest En. destruct wen,trap; cbn [destination negb] in *; intuition congruence. }
    destruct Addr as [E N]. subst rd.
    pose proof (post_value _ _ C D _ U A N _ Next) as Post.
    pose proof (low32 _ _ _ L Z) as Low. rewrite <- Data in Low.
    split; [|split]; unfold same,node; cbn [evalExpr]; unfold pin in R,U,V,Post.
    + rewrite R,U. eexists; eexists; repeat split; reflexivity.
    + rewrite V, Low.
      eexists; eexists; repeat split; reflexivity.
    + rewrite V, Post. eexists; eexists; repeat split; reflexivity.
Qed.

Lemma observation i :
  (67 <= i <= 70)%nat ->
  NS.layout d i ->
  Forall (reports st) (List.concat checker_ports) ->
  (active st -> sources st) -> port_observation d st i.
Proof.
  intros L K Live S.
  pose proof (pairs_exact i ltac:(lia)) as T.
  unfold tagged in T. unfold NS.layout in K. unfold port_observation.
  destruct (pin_pair i) as [[[[[[p n] k] g] v] e]|] eqn:E; [|contradiction].
  destruct K as [[t F] _]. split.
  { unfold wfind,declfind. cbn [hpos]. rewrite F. reflexivity. }
  intro H. assert (A : active st).
  { refine (proj1 (Forall_forall _ _) Live (g,v) _ H).
    apply in_concat. exists [(g,v)]. split; [exact (nth_error_In _ _ (proj1 T))|now left]. }
  destruct (aligned (S A)) as (b & Ref & En & Val).
  assert (i = 67%nat \/ i = 68%nat \/ i = 69%nat \/ i = 70%nat) as [-> | [-> | [-> | ->]]] by lia.
  all: cbn [pin_pair] in E; injection E as <- <- <- <- <- <-.
  - exact En.
  - exact (proj1 (Val (gate_write 362482 334308 103859 843%nat 656%nat 136%nat 843%nat 619%nat _
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Ref H))).
  - exact (proj1 (proj2 (Val (gate_write 362484 334307 103884 843%nat 657%nat 138%nat 843%nat 620%nat _
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Ref H)))).
  - exact (proj2 (proj2 (Val (gate_write 362486 334307 103884 843%nat 657%nat 140%nat 843%nat 620%nat _
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Ref H)))).
Qed.
End Frame.

Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  (active (fst (snapshots k)) -> sources (fst (snapshots k))) ->
  forall i, (67 <= i <= 70)%nat ->
    Forall (DutTrace.guarded (fst (snapshots k))) (nth i checker_ports []).
Proof.
  intros Legal Sources i L.
  pose proof (PhysicalGuard.on_trace _ _ _ _ Legal) as Live.
  destruct Legal as (m & ins & outs & rows & M & I & O & R & _ & _ & Sample).
  pose proof (Sample k (Nat.le_refl k)) as S.
  pose proof (DutTrace.step_from_lfp _ _ _ _ _ _ _ _ S) as Fix.
  pose proof (dut_unique _ _ R O) as N.
  assert (W : Forall NS.wf (rows ++ outs)).
  { apply Forall_app. exact (conj (Shape.pages_wf _ _ R) (Shape.pages_wf _ _ O)). }
  destruct (NS.settled _ _ _ _ _ M I O R W N Fix) as [C Y].
  assert (B : (17 <= i <= 70)%nat) by lia.
  pose proof (layout_priority _ _ _ _ M I O R i B) as K.
  apply (NS.observed _ _ _ C Y B K).
  unfold generated_module, packed_circuit in M. rewrite I,O in M.
  pose proof (circuit_domain _ _ _ _ _ _ M R) as Dom.
  destruct S as [_ [[_ [H _]] _]].
  refine (observation _ _ C Y _ _ i L K Live Sources).
  - intros p n e A. pose proof (NS.row_in _ _ _ _ _ R A) as T.
    split; [exact (Dom e (or_introl T))|exact (proj1 (Forall_forall _ _) H e T)].
  - intros p n e A. exact (Dom e (or_intror (NS.row_in _ _ _ _ _ O A))).
Qed.
End WB.
Print Assumptions WB.on_trace.
