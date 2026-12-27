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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutReadRoute HumaDutReadTree HumaDutArbBus.
Import LoadLogic.
From Huma Require Import HumaDutWalkNextBare HumaDutWalkNextBareIdle HumaDutWalkNext
  HumaDutWalkNextPa HumaDutWalkNextMode HumaDutWalkNextGate HumaDutCapture0 HumaDutSlotsBank0
  HumaDutWalkPorts HumaDutRetirement.
Module WalkOrigin.
(* These are the two frontend alignment assertions in huma_fetch.svh.
   Both refer to pre-edge DUT nodes, with no checker input. *)
Definition aligned old i :=
  WalkPa.va old i = prior old i pc pc_in /\
  WalkPa.va old i / 64 = WalkPa.base old i / 64.
(* Projection of the instruction FIFO -> F2B -> FTQ transfer. *)
Definition carry src old i :=
  WalkPa.base old i = word src 160128 /\
  bitSlice (WalkNext.fetch old i) 395 415 = word src 177165 /\
  FetchValid.fault old i = flag src 159122.
Definition history (snapshots : nat -> State * State) (j i:nat) :=
  exists t, (t<=j)%nat /\
    let src := fst (snapshots t) in
    WalkIdle.hit src /\ WalkBare.bypass src /\ carry src (fst (snapshots j)) i.
Lemma merge base va : 0<=va<2^32 -> va/64 = base/64 ->
  parts (bitSlice base 12 32) va 20 12 = va.
Proof.
  intros V A. unfold parts. rewrite bitSlice_alt by lia. unfold bitSlice'.
  assert (Q:base/2^12=va/2^12).
  { change (base/(64*64)=va/(64*64)). rewrite <- !Z.div_div,A by lia. reflexivity. }
  change (Z.lor (Z.shiftl (((base/2^12) mod 2^20) mod 2^20) 12)
    (va mod 2^12) = va).
  rewrite Q,Z.mod_mod by lia.
  assert (R : 0 <= va / 2^12 < 2^20) by
    (split; [apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  rewrite (Z.mod_small _ _ R), <- Z.shiftr_div_pow2, <- Z.ldiff_ones_r, <- Z.land_ones by lia.
  apply Z.lor_ldiff_and.
Qed.
Lemma prefix start env snapshots j t :
  DutTrace.legal start env snapshots j -> (t<=j)%nat -> DutTrace.legal start env snapshots t.
Proof.
  intros L N. induction N;[exact L|]. apply IHN. exact (DutEdge.previous _ _ _ _ L).
Qed.
Section Run.
Variables (start : State) (env : nat -> State) (snapshots : nat -> State * State) (j : nat).
Hypothesis L : DutTrace.legal start env snapshots (S j).
Let st := fst (snapshots (S j)).
Let old := fst (snapshots j).
Let i := Slots.slot (env (S j)).
Lemma captured_mode : WalkGate.mode st = (pick old 1 WalkBare.satp =? 1).
Proof.
  destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  pose proof (EdgeRetire.capture d old st 232800 32 235481 846 834 848 840
    H U ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as A.
  change ((bitSlice (word st 232800) 31 32 =? 1) = (bitSlice (word old 235481) 31 32 =? 1)).
  unfold word. rewrite A. reflexivity.
Qed.
Lemma bare : aligned old i -> history snapshots j i -> WalkMode.bare old st i.
Proof.
  intros [PC G] (t & N & I & M & V & P & F).
  fold old in P,V,F.
  destruct (Frame.at_edge _ _ _ t (prefix _ _ _ _ t L ltac:(lia))) as [d H].
  destruct (WalkIdle.fill _ _ H I M) as [X Y].
  pose proof (proj2 (Priority.capture _ _ _ _ L pc pc_in pc_checked pc_ff)) as [R K].
  change (0<=prior old i pc pc_in<2^32) in R.
  change (sfind 104617 st = Sret (HMapBits (Build_SZ (prior old i pc pc_in) 32 false))) in K.
  split; [exact (eq_trans F Y)|]. unfold WalkPa.physical.
  assert (Y0 : bitSlice (WalkNext.fetch old i) 395 415 = bitSlice (WalkPa.base old i) 12 32).
  { rewrite V. exact (eq_trans P X). }
  rewrite Y0, merge by (try exact G;rewrite PC;exact R).
  rewrite PC. unfold word. rewrite K. reflexivity.
Qed.
Lemma records : (pick old 1 WalkBare.satp =? 1) = false ->
  aligned old i -> history snapshots j i -> WalkMode.records old st i.
Proof.
  intros M A S. apply WalkMode.bare_records; [rewrite captured_mode;exact M|exact (bare A S)].
Qed.
Theorem on_event :
  Priority.event (env j) (env (S j)) old i -> CsrIrq.arbitration old st ->
  (pick old 1 WalkBare.satp =? 1) = false ->
  (CsrIrq.taken old = false -> aligned old i /\ history snapshots j i) ->
  forall n, (2<=n<=11)%nat -> WalkPorts.passes st n.
Proof.
  intros E C M O. apply (WalkMode.on_event _ _ _ _ L E C).
  intro T. exact (records M (proj1 (O T)) (proj2 (O T))).
Qed.
End Run.
End WalkOrigin.
