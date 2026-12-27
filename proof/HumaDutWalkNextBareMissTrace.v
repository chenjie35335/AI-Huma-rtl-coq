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
  HumaDutWalkPorts HumaDutRetirement HumaDutWalkNextBareTrace HumaDutPrfEdge HumaDutWalkNextBareMissStep.
Module WalkMiss.
Import WalkMissStep WalkOrigin.
Section Run.
Variables (env:nat -> State) (snapshots:nat -> State*State).
Let at_t t := fst (snapshots t).
(* No PA or fault property is assumed across a miss. An occupied
   request slot survives each live cycle without kill or invalidate. *)
Definition live t := DutTrace.signal (env t) reset_n_id 1 1 /\ steady (at_t t).
Inductive held : nat -> Prop :=
| record t : live t -> flag (at_t t) 158920=true -> flag (at_t t) 160114=true ->
    WalkBare.bypass (at_t t) -> held (S t)
| preserve t : held t -> live t -> flag (at_t t) 158920=false -> held (S t).
Definition reply t := flag (at_t t) 159120=true /\
  if flag (at_t t) 158920 then WalkBare.bypass (at_t t) else held t.
Definition packet j i :=
  exists t, (t<=j)%nat /\ reply t /\ carry (at_t t) (at_t j) i.
Variable start:State.
Lemma stored t : held t -> DutTrace.legal start env snapshots t ->
  word (at_t t) 261664 = bitSlice (word (at_t t) 261671) 12 32.
Proof.
  intro E. induction E as [t [Z0 Q] A T M|t E IH [Z0 Q] A]; intro L;
    destruct (clock _ _ (PrfEdge.running _ _ _ _ L Z0) Q) as [X Y];
    refine (eq_trans Y (eq_trans _ (f_equal (fun p => bitSlice p 12 32) (eq_sym X)))); fold (at_t t).
  - destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
    exact (latched _ _ H (proj2 (proj2 Q)) A T M).
  - change (reload (at_t t) = bitSlice (word (at_t t) 261671) 12 32). unfold reload. rewrite A. exact (IH (DutEdge.previous _ _ _ _ L)).
Qed.
Lemma filled t : DutTrace.legal start env snapshots t -> reply t ->
  word (at_t t) 177165 = bitSlice (word (at_t t) 160128) 12 32 /\ flag (at_t t) 159122=false.
Proof.
  intros L [V M]. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold (at_t t) in H.
  destruct (flag (at_t t) 158920) eqn:I.
  - exact (WalkIdle.fill _ _ H (conj V I) M).
  - destruct (swap d (at_t t) H V I) as (X & Y & F). rewrite X,Y. exact (conj (stored t M L) F).
Qed.
Variable j:nat.
Hypothesis L:DutTrace.legal start env snapshots (S j).
Let st := at_t (S j).
Let old := at_t j.
Let i := Slots.slot (env (S j)).
Lemma bare : aligned old i -> packet j i -> WalkMode.bare old st i.
Proof.
  intros [PC G] (t & N & I & V & P & F). fold old in P,V,F.
  destruct (filled t (prefix _ _ _ _ t L ltac:(lia)) I) as [X Y].
  pose proof (proj2 (Priority.capture _ _ _ _ L pc pc_in pc_checked pc_ff)) as [R K].
  change (0<=prior old i pc pc_in<2^32) in R.
  change (sfind 104617 st = Sret (HMapBits (Build_SZ (prior old i pc pc_in) 32 false))) in K.
  split; [exact (eq_trans F Y)|]. unfold WalkPa.physical.
  assert (Y0 : bitSlice (WalkNext.fetch old i) 395 415 = bitSlice (WalkPa.base old i) 12 32).
  { rewrite V. exact (eq_trans P X). }
  rewrite Y0,merge by (try exact G;rewrite PC;exact R).
  rewrite PC. unfold word. rewrite K. reflexivity.
Qed.
Lemma records : (pick old 1 WalkBare.satp =? 1) = false ->
  aligned old i -> packet j i -> WalkMode.records old st i.
Proof.
  intros M A S. apply WalkMode.bare_records; [exact (eq_trans (captured_mode _ _ _ _ L) M)|exact (bare A S)].
Qed.
Theorem on_event :
  Priority.event (env j) (env (S j)) old i -> CsrIrq.arbitration old st ->
  (pick old 1 WalkBare.satp =? 1) = false ->
  (CsrIrq.taken old = false -> aligned old i /\ packet j i) ->
  forall n, (2<=n<=11)%nat -> WalkPorts.passes st n.
Proof.
  intros E C M O. apply (WalkMode.on_event _ _ _ _ L E C).
  intro T. exact (records M (proj1 (O T)) (proj2 (O T))).
Qed.
End Run.
End WalkMiss.
