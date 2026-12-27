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
From Huma Require Import HumaDutArbHistory HumaDutPrf HumaDutPrfBank HumaDutStqDataWitness.
Module StqDataTag.
(* k and t are respectively the issue edge and the producer's retirement
   edge. Either ordering is possible. Zero never needs a live allocation. *)
Definition stable (snapshots:nat -> IFF) a k t :=
  forall n, (Nat.min k t < n <= Nat.max k t)%nat ->
    ArbHistory.event snapshots a n = None.
Lemma prefix start env snapshots j k :
  DutTrace.legal start env snapshots j -> (k<=j)%nat ->
  DutTrace.legal start env snapshots k.
Proof.
  intros (m & ins & outs & rows & M & I & O & R & A & B & L) K.
  exists m,ins,outs,rows. refine (conj M (conj I (conj O (conj R (conj A (conj B _)))))).
  intros n N. apply L. lia.
Qed.
Lemma extend snapshots a k t y :
  (k<=t)%nat -> stable snapshots a k t ->
  ArbHistory.last snapshots a k y -> ArbHistory.last snapshots a t y.
Proof.
  intros K E (n & N & W & Q). exists n. split;[lia|]. split;[assumption|].
  intros j J. destruct (le_dec j k); [apply Q|apply E]; lia.
Qed.
Lemma same start env snapshots a k t :
  DutTrace.legal start env snapshots k -> DutTrace.legal start env snapshots t ->
  stable snapshots a k t ->
  ArbReplay.replay snapshots a k = ArbReplay.replay snapshots a t.
Proof.
  intros L T V. destruct (le_dec k t) as [K|K].
  - symmetry. apply (proj1 (ArbReplay.latest _ _ _ _ _ _ T)).
    apply (extend _ _ _ _ _ K V). now apply (proj2 (ArbReplay.latest _ _ _ _ _ _ L)).
  - apply (proj1 (ArbReplay.latest _ _ _ _ _ _ L)).
    apply (extend _ _ t k);[lia|unfold stable;rewrite Nat.min_comm,Nat.max_comm;exact V|].
    now apply (proj2 (ArbReplay.latest _ _ _ _ _ _ T)).
Qed.
Definition allocation (snapshots:nat -> IFF) k s t h :=
  let st:=fst (snapshots k) in let a:=StqDataPrf.tagno st (rf s) in
  a = Prf.preg (fst (snapshots t)) h /\
  (a <> 0 -> omit st s = false /\ stable snapshots a k t).
Lemma commit start env snapshots t h :
  DutTrace.legal start env snapshots (S t) -> DutTrace.signal (env t) reset_n_id 1 1 ->
  (h<8)%nat ->
  Bus.source (fst (snapshots (S t))) h rd_data = ArbReplay.read snapshots t h.
Proof.
  intros L R I. rewrite (Prf.on_trace _ _ _ _ _ L R I).
  unfold Prf.result,PrfBank.architectural,ArbReplay.read.
  set (a:=Prf.preg _ _). destruct (a =? 0) eqn:A;[reflexivity|].
  apply Z.eqb_neq in A. apply (StqDataProducer.history _ _ _ _ _ L).
  assert (0 <= a < 128).
  { unfold a,Prf.preg. rewrite bitSlice_alt by lia. unfold bitSlice'. apply Z.mod_pos_bound;lia. }
  lia.
Qed.
Lemma same_read start env snapshots k s t h :
  DutTrace.legal start env snapshots k -> DutTrace.legal start env snapshots (S t) ->
  DutTrace.signal (env t) reset_n_id 1 1 -> (h<8)%nat ->
  allocation snapshots k s t h ->
  let st := fst (snapshots k) in let a := StqDataPrf.tagno st (rf s) in
  (if omit st s then 0 else ArbReplay.replay snapshots a k) =
  Bus.source (fst (snapshots (S t))) h rd_data.
Proof.
  intros L T R I [E C] st a. rewrite (commit _ _ _ _ _ T R I).
  unfold ArbReplay.read. cbv zeta. transitivity ((fun z => if z =? 0 then 0 else ArbReplay.replay snapshots z t) a);[|exact (f_equal (fun z => if z =? 0 then 0 else ArbReplay.replay snapshots z t) E)]. cbv beta.
  destruct (a =? 0) eqn:A.
  - unfold omit. fold a. now rewrite A,orb_true_r.
  - apply Z.eqb_neq in A. destruct (C A) as [U V]. fold st in U. rewrite U.
    exact (same _ _ _ _ _ _ L (DutEdge.previous _ _ _ _ T) V).
Qed.
Theorem unforwarded start env snapshots k s t h :
  DutTrace.legal start env snapshots k -> DutTrace.legal start env snapshots (S t) ->
  DutTrace.signal (env t) reset_n_id 1 1 -> (h<8)%nat ->
  allocation snapshots k s t h ->
  let st := fst (snapshots k) in
  (omit st s = false -> fast st (StqDataPrf.tagno st (rf s)) = false) ->
  StqDataProducer.result snapshots k s = Bus.source (fst (snapshots (S t))) h rd_data.
Proof.
  intros L T R I A st F. rewrite <- (same_read _ _ _ _ _ _ _ L T R I A).
  unfold StqDataProducer.result,StqDataProducer.from_sources. fold st.
  destruct (omit st s) eqn:O; [reflexivity|]. now rewrite (F eq_refl).
Qed.
End StqDataTag.
