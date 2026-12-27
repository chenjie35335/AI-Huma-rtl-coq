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
From Huma Require Import HumaDutReadRoute HumaDutRead HumaDutLoadCore HumaDutLoadDecode HumaDutLoadFetch.
Module ReadTrace.
Import Bus LoadFetch LoadDecode ReadRoute DutRead.
Definition matching st i := PhysicalGuard.active st -> accepted st = true ->
  source st i instruction = raw st i.
Lemma decode start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in let i := Slots.slot (env k) in
  matching st i -> PhysicalGuard.active st -> decoded st (source st i instruction).
Proof.
  intros L st i M A. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (fetch _ _ _ _ L A) as Fetch. fold st i in Fetch.
  split; intro R.
  - destruct (route15 _ _ H R) as [T [_ V]].
    fold st in T,V. rewrite T in Fetch. rewrite (M A T),<- Fetch. exact V.
  - destruct (route20 _ _ H R) as [T [_ V]].
    fold st in T,V. rewrite T in Fetch. rewrite (M A T),<- Fetch. exact V.
Qed.
Lemma active_dec d st : observed d st -> PhysicalGuard.active st \/ ~PhysicalGuard.active st.
Proof.
  intro H.
  pose proof (LoadLogic.tap_bit _ _ H 104581 105 113 ltac:(vm_compute;auto)) as A.
  pose proof (LoadLogic.tap_bit _ _ H 102855 50 1 ltac:(vm_compute;auto)) as B.
  pose proof (PhysicalGuard.field _ _ _ _ A) as X.
  pose proof (PhysicalGuard.field _ _ _ _ B) as Y.
  destruct (LoadLogic.flag st 104581),(LoadLogic.flag st 102855);
    [left; exact (conj X Y)|right;intros [_ Q]|right;intros [Q _]|right;intros [Q _]].
  - discriminate (Retire.unique _ _ _ _ _ Y Q).
  - discriminate (Retire.unique _ _ _ _ _ X Q).
  - discriminate (Retire.unique _ _ _ _ _ X Q).
Qed.
Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in let i := Slots.slot (env k) in
  matching st i -> forall j, (62 <= j <= 66)%nat -> passes st j.
Proof.
  intros L st i M j Range. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (active_dec _ _ H) as [A|N].
  - destruct (address_and_data _ _ _ _ L (decode _ _ _ _ L M A)) as (P & Q & R).
    destruct (x0 _ _ _ _ L) as [X Y].
    assert (j=62%nat \/ j=63%nat \/ j=64%nat \/ j=65%nat \/ j=66%nat)
      as [-> | [-> | [-> | [-> | ->]]]] by lia;assumption.
  - apply Forall_forall. intros p P.
    apply (proj1 (Forall_forall _ _) (PhysicalGuard.disabled _ _ _ _ L N) p).
    apply in_concat. exists (nth j checker_ports []). split; [apply nth_In|exact P].
    cbn [checker_ports List.length]. lia.
Qed.
End ReadTrace.
Print Assumptions ReadTrace.on_trace.
