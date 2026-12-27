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
From Huma Require Import HumaDutStateNextTag HumaDutStateNextMap HumaDutStateNextRefine
  HumaDutStateNextBundle HumaDutStateNextBundlePins HumaDutStateNextMerge
  HumaDutStateNextMap0 HumaDutStateNextMap1 HumaDutStateNextMap2 HumaDutStateNextMap3
  HumaDutStateNextMap4 HumaDutStateNextMap5 HumaDutStateNextMap6 HumaDutStateNextMap7.
Module StateNextOverwrite.
Import StateNextPlan StateNextMap StateNextCondition StateNextHistory StateNextRefine StateNextRat StateNextBundlePins.
Definition maps := (StateNextMap0.maps ++ StateNextMap1.maps ++ StateNextMap2.maps ++
  StateNextMap3.maps ++ StateNextMap4.maps ++ StateNextMap5.maps ++ StateNextMap6.maps ++ StateNextMap7.maps)%list.
Lemma sound xs : StateNextMap.checked xs -> Forall verified xs.
Proof. induction xs;[constructor|intros [A B];constructor;[exact A|exact (IHxs B)]]. Qed.
Lemma certified : Forall verified maps.
Proof.
  unfold maps. rewrite !Forall_app. repeat split;apply sound;
  [exact StateNextMap0.wired|exact StateNextMap1.wired|exact StateNextMap2.wired|exact StateNextMap3.wired|
   exact StateNextMap4.wired|exact StateNextMap5.wired|exact StateNextMap6.wired|exact StateNextMap7.wired].
Qed.
Definition linked (y:plan*PrfPort.port) :=
  (regno (fst y), id (PrfPort.tag (snd y)),nth_error (blocks 5 0) (Z.to_nat (31-regno (fst y)))).
Definition pins x := (arch x,oldtag x,Some (id (result x))).
Lemma aligned : map linked paths = map pins maps.
Proof. reflexivity. Qed.
Lemma rat start env snapshots j y :
  DutTrace.legal start env snapshots j ->
  DutTrace.signal (env j) reset_n_id 1 1 -> In y paths ->
  let st := fst (snapshots j) in
  rename st (regno (fst y)) =
    match winner st (regno (fst y)) with
    | Some i => Prf.preg st i
    | None => physical st (snd y)
    end.
Proof.
  intros L [_ R] I st.
  pose proof (in_map linked _ _ I) as M. rewrite aligned in M.
  apply in_map_iff in M as [x [A J]]. unfold pins,linked in A. injection A as F G K.
  pose proof (proj1 (Forall_forall _ _) certified _ J) as V.
  destruct (DutInput.at_edge _ _ _ _ L) as [d [H [W _]]].
  assert (Run : rd d st 2 = value 1 1) by exact (eq_trans (W _ _ _ Retire.reset_row) R).
  rewrite (StateNextBundle.extract d st H _ _ Run
      (proj2 (proj1 (Forall_forall _ _) paired _ I)) (eq_sym K)).
  destruct (position _ I) as [_ [T _]]. unfold atwidth in T. rewrite <- G in T.
  rewrite (StateNextMerge.next_tag d st H x V _ _ T), F,G. reflexivity.
Qed.

(* The only residual failure is a physical write changing a still-visible
   register whose architectural destination is absent from this retire group. *)
Definition overwrite st := exists y, In y paths /\
   winner st (regno (fst y)) = None /\
   touched st (physical st (snd y)) /\
   lookup st (snd y) <> PrfUpdate.read st (physical st (snd y)).

Lemma agreement start env snapshots j :
  DutTrace.legal start env snapshots j -> DutTrace.signal (env j) reset_n_id 1 1 ->
  (conflict (fst (snapshots j)) <-> overwrite (fst (snapshots j))).
Proof.
  intros L Run. split.
  - intros [y [I C]]. exists y. split;[exact I|].
    unfold missed in C. rewrite (rat _ _ _ _ _ L Run I) in C.
    destruct (winner _ _) as [i|].
    + destruct C as [N _]. contradiction.
    + destruct C as [[N|T] D];[contradiction|exact (conj eq_refl (conj T D))].
  - intros [y [I [W [T D]]]]. exists y. split;[exact I|].
    unfold missed. rewrite (rat _ _ _ _ _ L Run I),W. exact (conj (or_intror T) D).
Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  DutTrace.guarded (fst (snapshots j)) (nth 112 assert_ports (0,0)) <->
  (DutTrace.signal (env j) reset_n_id 1 1 ->
    forall t, S t = j -> DutTrace.signal (env t) reset_n_id 1 1 ->
      ~ overwrite (fst (snapshots t))).
Proof.
  intro L. rewrite (StateNextCondition.on_trace _ _ _ _ L).
  split;intros H U t E R D;subst j;apply (H U t eq_refl R).
  - exact (proj2 (agreement _ _ _ _ (DutEdge.previous _ _ _ _ L) R) D).
  - exact (proj1 (agreement _ _ _ _ (DutEdge.previous _ _ _ _ L) R) D).
Qed.
End StateNextOverwrite.
