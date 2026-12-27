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
From Huma Require Import HumaDutReadGuard HumaDutReadLanes HumaDutReadZero.
From Huma Require Import HumaDutRead HumaDutReadRoute HumaDutReadTrace HumaDutLoadFetch
 HumaDutLoadDecode HumaDutFetchLine HumaDutCapture HumaDutCapture0 HumaDutPriority
 HumaDutEdgeRetire HumaDutLoadCore HumaDutNoWrite.
Module GprRead.
Import Bus ReadLanes ReadGuard ReadRoute DutRead LoadLogic.
Definition first x := bitSlice x 15 20.
Definition second x := bitSlice x 20 25.
Definition needs prev st i n :=
  let x := FetchLine.instruction prev i in let y := NoWrite.insn prev i in
  LoadDecode.accepted st = true ->
  match n with
  | 63%nat => flag st 100671 = true -> first x = first y
  | 65%nat => flag st 100689 = true -> second x = second y
  | 66%nat => flag st 100671 = true -> flag st 100689 = true ->
    first x = second x -> first y = second y
  | _ => True end.
Lemma enabled st k : DutTrace.signal st k 1 1 -> flag st k = true.
Proof. intros [_ E]. unfold flag,word. rewrite E. reflexivity. Qed.
Theorem on_trace start env snapshots j n :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  (62<=n<=66)%nat ->
  (Priority.event (env j) (env (S j)) prev i -> needs prev st i n) ->
  passes st n.
Proof.
  intros L st prev i N K. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (ReadTrace.active_dec _ _ H) as [A|Q].
  2: { apply Forall_forall. intros p Y. apply (proj1 (Forall_forall _ _) (PhysicalGuard.disabled _ _ _ _ L Q)).
       apply in_concat. exists (nth n checker_ports []). split;[|exact Y]. apply nth_In.
       change (n<71)%nat. lia. }
  specialize (K (proj1 (EdgeRetire.active_iff _ _ _ _ L) A)).
  pose proof (LoadFetch.fetch _ _ _ _ L A) as F. fold st i in F.
  pose proof (FetchLine.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))) as U.
  fold prev st in U. rewrite U in F.
  destruct (read_pair _ _ _ _ L) as (B & C & X & Y). fold st i in B,C,X,Y.
  pose proof (Capture.previous _ _ _ _ _ _ i L instruction_ff) as J.
  change (source st i instruction = NoWrite.insn prev i) in J.
  rewrite J in B,C,X,Y.
  destruct (DutRead.x0 _ _ _ _ L) as [D Z0].
  assert (n=62%nat \/ n=63%nat \/ n=64%nat \/ n=65%nat \/ n=66%nat)
    as [-> | [-> | [-> | [-> | ->]]]] by lia;[exact D| |exact Z0| |].
  - apply (pass _ _ H 63 ltac:(lia)). intro G.
    pose proof (PhysicalGuard.field _ _ _ _ (guard63 _ _ H G)) as T.
    destruct (route15 _ _ H T) as [E [_ V]]. fold st in E,V. rewrite E in F. rewrite F in V.
    specialize (K E (enabled _ _ T)). unfold first in K. rewrite K in V.
    do 2 eexists. exact (conj (read_at _ _ H 104672 5 105 117 _ ltac:(vm_compute;auto) B)
      (conj (read_at _ _ H 100686 5 821 386 _ ltac:(vm_compute;auto) V) eq_refl)).
  - apply (pass _ _ H 65 ltac:(lia)). intro G.
    pose proof (PhysicalGuard.field _ _ _ _ (guard65 _ _ H G)) as T.
    destruct (route20 _ _ H T) as [E [_ V]]. fold st in E,V. rewrite E in F. rewrite F in V.
    specialize (K E (enabled _ _ T)). unfold second in K. rewrite K in V.
    do 2 eexists. exact (conj (read_at _ _ H 104682 5 105 118 _ ltac:(vm_compute;auto) C)
      (conj (read_at _ _ H 100701 5 436 936 _ ltac:(vm_compute;auto) V) eq_refl)).
  - apply (pass _ _ H 66 ltac:(lia)). intro G.
    destruct (guard66 _ _ H G) as [R [S M]].
    pose proof (PhysicalGuard.field _ _ _ _ R) as R1.
    pose proof (PhysicalGuard.field _ _ _ _ S) as R2.
    destruct (route15 _ _ H R1) as [E [_ V]]. destruct (route20 _ _ H R2) as [_ [_ W]].
    fold st in E,V,W. rewrite E in F. rewrite F in V,W.
    specialize (K E (enabled _ _ R1) (enabled _ _ R2) (equal5 _ _ H _ _ V W M)).
    unfold first,second in K. rewrite K in X.
    do 2 eexists. exact (conj (read_at _ _ H 104712 32 168 74 _ ltac:(vm_compute;auto) X)
      (conj (read_at _ _ H 104732 32 168 75 _ ltac:(vm_compute;auto) Y) eq_refl)).
Qed.
End GprRead.
