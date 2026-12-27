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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataPrf HumaDutStqDataSelect HumaDutReadZero
  HumaDutArb HumaDutArbGate HumaDutArbMerge HumaDutArbMarks HumaDutArbEnable.
Import ReadZero Arb StqDataSelect.
From Huma Require Import HumaDutStqDataPath HumaDutReadRoute.
Import StqDataPath ArbMarks.
From Huma Require Import HumaDutStqDataStage HumaDutStqDataSource HumaDutStqDataForward HumaDutStqDataMerge HumaDutStqDataIssue
 HumaDutStqDataLive HumaDutStqDataProducer HumaDutStqDataResolve HumaDutArbReplay.
Import StqDataMerge StqDataForward.
Module StqDataWitness.
(* Only payload lanes in use need agree. In particular these lemmas do not
   require one-hot forwarding, or any statement about unmatched ports. *)
Lemma low_or x y w : 0 <= w ->
  Z.lor x y mod 2^w = Z.lor (x mod 2^w) (y mod 2^w).
Proof.
  intro W. now rewrite <- !Z.land_ones,Z.land_lor_distr_l by lia.
Qed.
Definition matches st a w ref c :=
  hit st a c = true -> read st 32 (x c) mod 2^w = ref mod 2^w.
Lemma all_hits st a w ref cs :
  0 <= w -> Forall (matches st a w ref) cs ->
  merged st a cs mod 2^w = if existsb (hit st a) cs then ref mod 2^w else 0.
Proof.
  intros W F. unfold merged. induction F as [|c cs M H IH].
  - cbn [map fold_right existsb]. now rewrite Zmod_0_l by (apply Z.pow_nonzero;lia).
  - cbn [map fold_right existsb]. rewrite low_or,IH by lia. unfold term at 1.
    destruct (hit st a c) eqn:E.
    + rewrite (M E). destruct (existsb (hit st a) cs);
        [now rewrite Z.lor_diag|now rewrite Z.lor_0_r].
    + rewrite Zmod_0_l by (apply Z.pow_nonzero;lia). now rewrite Z.lor_0_l.
Qed.
Definition local_sources (snapshots:nat->IFF) k a w ref :=
  let st:=fst (snapshots k) in
  ((fast st a = false \/ late st a = true) ->
    ArbReplay.replay snapshots a k mod 2^w = ref mod 2^w) /\
  Forall (matches st a w ref) live_producers.
Local Opaque live_producers.
Lemma combine snapshots k a w ref :
  0 <= w -> local_sources snapshots k a w ref ->
  StqDataProducer.from_sources (fst (snapshots k)) a (ArbReplay.replay snapshots a k)
    mod 2^w = ref mod 2^w.
Proof.
  intros W [P H]. unfold StqDataProducer.from_sources.
  set (st:=fst (snapshots k)) in *. destruct (fast st a) eqn:F;[|apply P;auto].
  pose proof (all_hits _ _ _ _ _ W H) as V. fold (fast st a) in V.
  rewrite low_or,V,F by lia. destruct (late st a).
  - rewrite (P (or_intror eq_refl)). apply Z.lor_diag.
  - rewrite Zmod_0_l by (apply Z.pow_nonzero;lia). apply Z.lor_0_l.
Qed.
Lemma issue env (snapshots:nat -> IFF) k s w ref :
  0 <= w -> LoadLogic.flag (env k) 2 = true ->
  flag_of (fst (snapshots k)) (StqDataStage.advance (lane s)) = true ->
  (if omit (fst (snapshots k)) s then 0 = ref mod 2^w
   else local_sources snapshots k (StqDataPrf.tagno (fst (snapshots k)) (rf s)) w ref) ->
  StqDataResolve.reads env snapshots (S k) s w ref.
Proof.
  intros W R A D. cbn [StqDataResolve.reads]. rewrite R,A.
  unfold StqDataProducer.result. destruct (omit (fst (snapshots k)) s).
  - rewrite Zmod_0_l by (apply Z.pow_nonzero;lia). exact D.
  - exact (combine _ _ _ _ _ W D).
Qed.
Lemma held env (snapshots:nat -> IFF) k s w ref :
  LoadLogic.flag (env k) 2 = true ->
  flag_of (fst (snapshots k)) (StqDataStage.advance (lane s)) = false ->
  StqDataResolve.reads env snapshots k s w ref ->
  StqDataResolve.reads env snapshots (S k) s w ref.
Proof. intros E Q X. cbn [StqDataResolve.reads]. now rewrite E,Q. Qed.
Lemma accepted env (snapshots:nat -> IFF) k s q w ref :
  flag_of (fst (snapshots k)) (alloc (port_at q)) = false ->
  StqDataIssue.selected_port (fst (snapshots k)) q = Some s ->
  flag_of (fst (snapshots k)) (StqDataSource.rmw (StqDataStage.tag (lane s))) = false ->
  StqDataResolve.reads env snapshots k s w ref ->
  StqDataResolve.agrees env snapshots (S k) q w ref.
Proof.
  intros A E M X. cbn [StqDataResolve.agrees]. rewrite A,E.
  unfold StqDataResolve.sample. now rewrite M.
Qed.
Lemma untouched env (snapshots:nat -> IFF) k q w ref :
  flag_of (fst (snapshots k)) (alloc (port_at q)) = false ->
  StqDataIssue.selected_port (fst (snapshots k)) q = None ->
  StqDataResolve.agrees env snapshots k q w ref ->
  StqDataResolve.agrees env snapshots (S k) q w ref.
Proof. intros A E X. cbn [StqDataResolve.agrees]. now rewrite A,E. Qed.
End StqDataWitness.
