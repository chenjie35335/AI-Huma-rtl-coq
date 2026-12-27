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
From Huma Require Import HumaDutWalkNextBare HumaDutWalkNextBareIdle HumaDutStqWrite
  HumaDutPrfEdge HumaDutWalkNextBareMissMux HumaDutWalkNextBareMissStep HumaDutWalkNextBareMissTrace.
Import ArbBus StqWrite WalkMissMux.
From Huma Require Import HumaDutWalkNextBarePhase HumaDutWalkNextBareStop HumaDutWalkNextBareActive.
Import WalkPhase.
Module WalkLive.
Lemma load st next d a rst :
  observed d st -> rd d st 2 = value 1 (Z.b2z rst) ->
  observed a st -> DutEdge.updates a st next ->
  phase next = (if rst then ctrl st else 0) /\
  word next 261672 = (if rst then cut (word st 159068) 104 1 else 0).
Proof.
  intros H Z0 J D.
  pose proof (ArbBus.driven d st (ArbBus.Wire 105 (Tap 159068 105 None 543 771))
    330606 564 682 rst H Z0 ltac:(certify_ff) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity)) as A.
  change (word st 330606 = if rst then word st 159068 else 0) in A.
  pose proof (Capture.capture _ _ _ J D 3 (Tap 261673 3 None 866 1110)
    (Tap 330606 105 (Some 68) 564 682) ltac:(certify_ff)) as P.
  pose proof (Capture.capture _ _ _ J D 1 (Tap 261672 1 None 866 1109)
    (Tap 330606 105 (Some 104) 564 682) ltac:(certify_ff)) as Q.
  change (phase next = cut (word st 330606) 68 3) in P.
  change (word next 261672 = cut (word st 330606) 104 1) in Q.
  rewrite P,Q,A. destruct rst;split;reflexivity.
Qed.
Lemma valid st next : PrfEdge.timing st next -> active (ctrl st) ->
  flag st 261672=true -> flag st 158921=false -> flag next 261672=true.
Proof.
  intros (d & a & H & U & Z0 & J & D) S R W.
  destruct (WalkStop.clear _ _ H S) as [I K].
  pose proof (proj2 (load st next d a true H Z0 J D)) as Q.
  change (word next 261672 = cut (word st 159068) 104 1) in Q.
  unfold flag. rewrite Q,(req d st H K I). exact (WalkActive.keep _ _ H U R W).
Qed.
Section Trace.
Variables (start:State) (env:nat->State) (snaps:nat->State*State).
Let at_t t := fst (snaps t).
Lemma active_step t :
  DutTrace.legal start env snaps (Datatypes.S t) -> active (phase (at_t (Datatypes.S t))) ->
  (0<t)%nat /\ DutTrace.signal (env t) reset_n_id 1 1 /\ active (ctrl (at_t t)).
Proof.
  intros L A.
  destruct (DutEdge.at_edge _ _ _ _ L) as [a [J D]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [K Q]]].
  destruct (Q _ _ _ Retire.reset_row) as [v [W V]].
  change (0 <= v < 2) in W. change (sfind 2 (env t) = value 1 v) in V.
  assert (Z0 : rd d (at_t t) 2 = value 1 v) by exact (eq_trans (K _ _ _ Retire.reset_row) V).
  assert (v=0 \/ v=1) as [-> | ->] by lia.
  - exfalso. apply (proj1 A). exact (proj1 (load _ _ d a false H Z0 J D)).
  - rewrite (proj1 (load (at_t t) (at_t (Datatypes.S t)) d a true H Z0 J D)) in A.
    refine (conj _ (conj (conj W V) A)).
    destruct t;[|lia]. destruct L as (m & ins & outs & rows & M & I & O & R & Init & [_ X] & _).
    change (sfind 2 (env 0%nat) = value 1 0) in X. rewrite X in V. discriminate.
Qed.
(* The last idle lookup owns the translation. Privilege changes in
   subsequent wait cycles need no restriction. *)
Definition last_bypass t :=
  forall u, (u<=t)%nat -> flag (at_t u) 158920=true ->
  (forall k, (u<k<=t)%nat -> flag (at_t k) 158920=false) -> WalkBare.bypass (at_t u).
Theorem occupied t :
  DutTrace.legal start env snaps t -> (0<t)%nat -> active (phase (at_t t)) ->
  flag (at_t t) 261672=true /\ (last_bypass t -> WalkMiss.held env snaps t).
Proof.
  induction t as [|t IH];[lia|]. intros L N A.
  destruct (active_step t L A) as [P [Z0 S]].
  pose proof (PrfEdge.running _ _ _ _ L Z0) as T.
  pose proof (DutEdge.previous _ _ _ _ L) as L0.
  destruct (Frame.at_edge _ _ _ _ L0) as [d H].
  destruct (WalkStop.clear _ _ H S) as [I K].
  destruct (flag (at_t t) 158920) eqn:Y.
  - destruct (WalkActive.launch _ _ H S Y) as (R & M & W).
    split;[exact (valid _ _ T S R W)|].
    intro B. apply (WalkMiss.record env snaps t (conj Z0 (conj K (conj I R))) Y M).
    apply (B t ltac:(lia) Y). intros k E. assert (k = Datatypes.S t) by lia. subst k.
    destruct (Frame.at_edge _ _ _ _ L) as [d' G].
    rewrite (WalkStop.idle d' (at_t (Datatypes.S t)) G). apply Z.eqb_neq. exact (proj1 A).
  - destruct (WalkStop.wait _ _ H S Y) as [E W].
    destruct (IH L0 P E) as [R F].
    split;[exact (valid _ _ T S R W)|].
    intro B. refine (WalkMiss.preserve env snaps t _ (conj Z0 (conj K (conj I R))) Y).
    apply F. intros u U J D. apply (B u ltac:(lia) J).
    intros k Q. destruct (Nat.eq_dec k (Datatypes.S t)) as [-> | X];[|apply D;lia].
    destruct (Frame.at_edge _ _ _ _ L) as [d' G].
    rewrite (WalkStop.idle d' (at_t (Datatypes.S t)) G). apply Z.eqb_neq. exact (proj1 A).
Qed.
Lemma reply t :
  DutTrace.legal start env snaps t -> (0<t)%nat -> flag (at_t t) 159120=true ->
  last_bypass t -> WalkMiss.reply env snaps t.
Proof.
  intros L N V B. split;[exact V|].
  change (if flag (at_t t) 158920 then WalkBare.bypass (at_t t) else WalkMiss.held env snaps t).
  destruct (flag (at_t t) 158920) eqn:I.
  - apply (B t ltac:(lia) I). intros;lia.
  - destruct (Frame.at_edge _ _ _ _ L) as [d H].
    exact (proj2 (occupied t L N (WalkActive.reply _ _ H V I)) B).
Qed.
End Trace.
End WalkLive.
