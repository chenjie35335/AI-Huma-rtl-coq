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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutPrfPort HumaDutStateNext HumaDutStateNextTable HumaDutStateNextPlan HumaDutStateNextHistory
  HumaDutStateNextReplay0 HumaDutStateNextReplay1 HumaDutStateNextReplay2 HumaDutStateNextReplay3 HumaDutStateNextReplay4 HumaDutStateNextReplay5 HumaDutStateNextReplay6 HumaDutStateNextReplay7
  HumaDutStateNextArch0 HumaDutStateNextArch1 HumaDutStateNextArch2 HumaDutStateNextArch3
.
Module StateNextRefine.
Import StateNextPlan StateNextTable StateNextHistory.
Definition plans := (StateNextReplay0.plans ++
  StateNextReplay1.plans ++
  StateNextReplay2.plans ++
  StateNextReplay3.plans ++
  StateNextReplay4.plans ++
  StateNextReplay5.plans ++
  StateNextReplay6.plans ++
  StateNextReplay7.plans)%list.
Lemma plans_ok : Forall StateNextPlan.valid plans.
Proof. unfold plans. rewrite !Forall_app. repeat split;
  [exact StateNextReplay0.checked|
   exact StateNextReplay1.checked|
   exact StateNextReplay2.checked|
   exact StateNextReplay3.checked|
   exact StateNextReplay4.checked|
   exact StateNextReplay5.checked|
   exact StateNextReplay6.checked|
   exact StateNextReplay7.checked]. Qed.
Definition ports := (StateNextArch0.ports ++
  StateNextArch1.ports ++
  StateNextArch2.ports ++
  StateNextArch3.ports)%list.
Lemma ports_ok : Forall (fun p => atwidth (PrfPort.tag p) 7 /\ PrfPort.wired p) ports.
Proof. unfold ports. rewrite !Forall_app. repeat split;
  [exact StateNextArch0.checked|
   exact StateNextArch1.checked|
   exact StateNextArch2.checked|
   exact StateNextArch3.checked]. Qed.

Definition paths := combine plans ports.
Lemma projects : map fst paths = plans /\ map snd paths = ports.
Proof. split;reflexivity. Qed.
Definition ends (x : plan * PrfPort.port) := (id (after (fst x)),id (current (fst x))).
Definition nodes r := (replay r,arch r).
Lemma aligned : map ends paths = map nodes leaves.
Proof. reflexivity. Qed.
Lemma paired : Forall (fun x => id (current (fst x)) = id (PrfPort.data (snd x)) /\
                                0 < regno (fst x) < 32) paths.
Proof.
  assert (F : forallb (fun x => (id (current (fst x)) =? id (PrfPort.data (snd x))) &&
       ((0 <? regno (fst x)) && (regno (fst x) <? 32))) paths = true) by reflexivity.
  rewrite Forall_forall. rewrite forallb_forall in F. intros x X.
  specialize (F x X). rewrite !andb_true_iff,Z.eqb_eq,!Z.ltb_lt in F. exact F.
Qed.

Definition disagreement prev st := exists y, In y paths /\ mismatch prev st (snd y) (regno (fst y)).
Lemma position y : In y paths ->
  StateNextPlan.valid (fst y) /\ atwidth (PrfPort.tag (snd y)) 7 /\ PrfPort.wired (snd y).
Proof.
  intro I. split.
  - apply (proj1 (Forall_forall _ _) plans_ok). rewrite <- (proj1 projects). now apply in_map.
  - apply (proj1 (Forall_forall _ _) ports_ok). rewrite <- (proj2 projects). now apply in_map.
Qed.

Lemma mismatch_iff start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  (discrepancy st <-> (DutTrace.signal (env j) reset_n_id 1 1 /\ disagreement prev st)).
Proof.
  intros L prev st.
  split.
  - intros [r [I D]]. pose proof (in_map nodes _ _ I) as E.
    rewrite <- aligned in E. apply in_map_iff in E as [y [Eq Y]].
    unfold ends,nodes in Eq. injection Eq as A B. rewrite <- A, <- B in D.
    destruct (position _ Y) as [P [W T]].
    destruct (proj1 (Forall_forall _ _) paired _ Y) as [K R].
    destruct (proj1 (equiv _ _ _ _ _ _ L P R K W T) D) as [Run X].
    split;[exact Run|exists y;exact (conj Y X)].
  - intros [Run [y [Y X]]]. pose proof (in_map ends _ _ Y) as E.
    rewrite aligned in E. apply in_map_iff in E as [r [Eq I]].
    exists r. split;[exact I|]. unfold ends,nodes in Eq. injection Eq as A B. rewrite A,B.
    destruct (position _ Y) as [P [W T]].
    destruct (proj1 (Forall_forall _ _) paired _ Y) as [K R].
    exact (proj2 (equiv _ _ _ _ _ _ L P R K W T) (conj Run X)).
Qed.

Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  DutTrace.guarded (fst (snapshots j)) (nth 112 assert_ports (0,0)) <->
  (DutTrace.signal (env j) reset_n_id 1 1 ->
    forall t, S t = j -> DutTrace.signal (env t) reset_n_id 1 1 ->
      ~ disagreement (fst (snapshots t)) (fst (snapshots j))).
Proof.
  intro L. rewrite (StateNext.on_trace _ _ _ _ L).
  destruct j as [|j].
  - split;[intros _ _ t E;discriminate|intros _ U].
    destruct L as (m & ins & outs & rows & M & Inp & O & Rows & _ & Reset & _).
    discriminate (Retire.unique _ _ _ _ _ U Reset).
  - rewrite (mismatch_iff _ _ _ _ L). split.
    + intros H Run t E R D. injection E as E. subst t. exact (H Run (conj R D)).
    + intros H Run [R D]. exact (H Run j eq_refl R D).
Qed.
End StateNextRefine.
