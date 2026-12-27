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
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
Module StateNextTimeline.
Import StateNextPlan StateNextStep StateNextCondition StateNextHistory StateNextRefine StateNextRat StateNextBundlePins.
Local Opaque PrfUpdate.rows ArbResults.results Arb.write grouped.
Lemma reset_bus d st :
  observed d st -> rd d st 2 = value 1 0 -> word st 281032 = reset_map.
Proof.
  intros H R.
  destruct (StateNextBundle.grouped_tree _ _ H 5 0 ltac:(cbn;lia)) as [_ [_ [v [E _]]]].
  change (ev d st (tree 5 0) = value 224 v) in E.
  pose proof (proj2 (PhysicalPc.get d st H _ _ _ _ (positions 32 ltac:(lia)))) as F.
  pose proof (join_value d st 7 224 (op (tag_pin 32)) _ _ _ ltac:(lia) ltac:(lia) F E) as J.
  change (ev d st grouped = value 231 (parts (word st (id (tag_pin 32))) v 7 224)) in J.
  assert (T : rd d st 281032 = value 231 reset_map).
  { apply (compute _ _ H _ _ _ _ _ _ circuit).
    apply resize_same;[lia|unfold reset_map;lia|].
    unfold ev,node. cbn [evalExpr]. unfold ev in J. unfold rd in R. rewrite J,R. reflexivity. }
  unfold word. now rewrite (WbBase.observed_pin _ _ _ _ _ T).
Qed.
Lemma initial_tag y : In y paths ->
  let r := regno (fst y) in bitSlice reset_map (7*r) (7*r+7) = r.
Proof.
  assert (F : forallb (fun y => let r := regno (fst y) in bitSlice reset_map (7*r) (7*r+7) =? r)
           paths = true) by (vm_compute;reflexivity).
  intro I. apply Z.eqb_eq. exact (proj1 (forallb_forall _ _) F y I).
Qed.

Definition rename_event (env:nat->State) (snapshots:nat->IFF) r k :=
  if word (env k) reset_n_id =? 1
  then option_map (Prf.preg (fst (snapshots k))) (winner (fst (snapshots k)) r)
  else Some r.
Definition last_tag env snapshots r k :=
  latest (rename_event env snapshots r) (fun z => z) r (newest (S k)).
Lemma tag start env snapshots k y :
  DutTrace.legal start env snapshots (S k) -> In y paths ->
  physical (fst (snapshots (S k))) (snd y) = last_tag env snapshots (regno (fst y)) k.
Proof.
  intros L I. induction k as [|k IH].
  - rewrite (physical_next _ _ _ _ _ L I).
    pose proof (DutEdge.previous _ _ _ _ L) as P.
    destruct (DutInput.at_edge _ _ _ _ P) as [d [H [A _]]].
    destruct P as (m & ins & outs & rows & M & D & O1 & R & S0 & [_ T] & _).
    pose proof (reset_bus _ _ H (eq_trans (A _ _ _ Retire.reset_row) T)) as G.
    unfold last_tag. cbn [newest latest]. unfold rename_event,rename,pick,bundle.
    cbn [key offset]. rewrite G. unfold word. rewrite T. exact (initial_tag _ I).
  - rewrite (physical_next _ _ _ _ _ L I).
    pose proof (DutEdge.previous _ _ _ _ L) as P. specialize (IH P).
    destruct (DutInput.at_edge _ _ _ _ P) as [d [H [A B]]].
    destruct (B _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
    assert (R : DutTrace.signal (env (S k)) reset_n_id 1 (Z.b2z b)) by exact (conj Z V).
    change (sfind reset_n_id (env (S k)) = value 1 (Z.b2z b)) in V.
    unfold last_tag in *. cbn [newest latest]. unfold rename_event at 1. unfold word at 1. rewrite V.
    destruct b.
    + rewrite (StateNextOverwrite.rat _ _ _ _ _ P R I),IH.
      destruct (winner _ _);reflexivity.
    + pose proof (reset_bus _ _ H (eq_trans (A _ _ _ Retire.reset_row) V)) as G.
      unfold rename,pick,bundle. cbn [key offset]. rewrite G. exact (initial_tag _ I).
Qed.

Lemma contents start env snapshots k a :
  DutTrace.legal start env snapshots (S k) -> 0<=a<128 -> a<>0 ->
  PrfBank.architectural (fst (snapshots (S k))) a = ArbReplay.replay snapshots a k.
Proof.
  intros L B A.
  assert (N : (Z.to_nat a < List.length PrfUpdate.rows)%nat).
  { change (Z.to_nat a < 128)%nat. lia. }
  apply nth_error_Some in N.
  destruct (nth_error PrfUpdate.rows (Z.to_nat a)) as [r|] eqn:E;[|contradiction].
  pose proof (proj1 (Forall_forall _ _) PrfUpdate.checked _ (nth_error_In _ _ E)) as C.
  unfold PrfBank.architectural,PrfBank.read.
  rewrite (proj2 (Z.eqb_neq _ _) A),PrfUpdate.layout,
    (nth_error_nth _ _ 0 (map_nth_error (PrfEdge.old _) _ _ E)),
    (PrfHistory.latest_value _ _ _ _ _ L C).
  symmetry. pose proof (DutEdge.previous _ _ _ _ L) as P.
  apply (proj1 (ArbReplay.latest _ _ _ _ _ _ P)).
  apply (proj2 (ArbHistory.trace _ _ _ _ _ _ P A)).
  exact (ArbWriter.transfer _ _ _ _ (ArbWriter.trace _ _ _ _ _ _ L B E)
     (PrfWriter.witness _ _ _ _ _ L C)).
Qed.

Lemma all_registers r : 0<r<32 <-> exists y, In y paths /\ regno (fst y) = r.
Proof.
  split.
  - intro R.
    assert (E : map (fun y => regno (fst y)) paths = map Z.of_nat (seq 1 31)) by reflexivity.
    assert (T : In r (map (fun y => regno (fst y)) paths)).
    { rewrite E. apply in_map_iff. exists (Z.to_nat r). split;[lia|apply in_seq;lia]. }
    apply in_map_iff in T as [y [F I]]. exists y. auto.
  - intros [y [I <-]]. exact (proj2 (proj1 (Forall_forall _ _) paired _ I)).
Qed.

(* No RAT or PRF storage nodes occur in this remaining condition.
   The old location is the latest mapping in retirement history. Its old
   value is the latest visible write at that location, including resets. *)
Definition stale env (snapshots:nat->IFF) k :=
  exists r, 0<r<32 /\ winner (fst (snapshots (S k))) r = None /\
    let a := last_tag env snapshots r k in
    let xs := ArbResults.results (fst (snapshots k)) a in
    a<>0 /\ xs<>[] /\ ArbReplay.replay snapshots a k <> fold_right Z.lor 0 xs.
Lemma stale_iff start env snapshots k :
  DutTrace.legal start env snapshots (S k) ->
  (StateNextCollision.collision (fst (snapshots k)) (fst (snapshots (S k))) <->
   stale env snapshots k).
Proof.
  intro L.
  assert (Value : forall y, In y paths ->
      let a := physical (fst (snapshots (S k))) (snd y) in
      a<>0 -> lookup (fst (snapshots (S k))) (snd y) = ArbReplay.replay snapshots a k).
  { intros y I a N. refine (contents _ _ _ _ _ L _ N).
    destruct (Frame.at_edge _ _ _ _ L) as [d H].
    destruct (position _ I) as [_ [T _]].
    destruct (typed _ _ H _ _ _ _ T) as [_ [v [B E]]].
    unfold a,physical,word. rewrite E. exact B. }
  split.
  - intros [y [I [W [A [B D]]]]]. exists (regno (fst y)).
    split;[exact (proj2 (proj1 (Forall_forall _ _) paired _ I))|]. split;[exact W|].
    cbv zeta. rewrite <- (tag _ _ _ _ _ L I), <- (Value _ I A). auto.
  - intros [r [Range [W D]]]. apply all_registers in Range as [y [I <-]].
    exists y. split;[exact I|]. split;[exact W|].
    cbv zeta in D |- *. rewrite <- (tag _ _ _ _ _ L I) in D.
    destruct D as [A [B D]]. rewrite (Value _ I A). auto.
Qed.

Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  DutTrace.guarded (fst (snapshots j)) (nth 112 assert_ports (0,0)) <->
  (DutTrace.signal (env j) reset_n_id 1 1 ->
    forall k, S (S k) = j -> DutTrace.signal (env (S k)) reset_n_id 1 1 ->
      ~ stale env snapshots k).
Proof.
  intro L. rewrite (StateNextCollision.on_trace _ _ _ _ L).
  split;intros F Run k E R D;subst j;apply (F Run k eq_refl R).
  - exact (proj2 (stale_iff _ _ _ _ (DutEdge.previous _ _ _ _ L)) D).
  - exact (proj1 (stale_iff _ _ _ _ (DutEdge.previous _ _ _ _ L)) D).
Qed.
End StateNextTimeline.
