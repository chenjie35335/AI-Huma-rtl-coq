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
From Huma Require Import HumaDutWalkNextBareLive HumaDutWalkNextBareReply HumaDutWalkNextBareGroup
  HumaDutWalkNextBareTrace HumaDutWalkNextMode HumaDutWalkNextPa HumaDutWalkNext
  HumaDutWalkPorts HumaDutRetirement HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutMatchDiag HumaDutMatchDiagField HumaDutMatchDiagVa
  HumaDutMatchDiagLive HumaDutMatchDiagTrace HumaDutMatchDiagJoint HumaDutMatchFtqOrigin
  HumaDutMatchFtqRead HumaDutMatchFtqLogic.
Import MatchDiagField MatchDiagTrace MatchDiagJoint MatchFtqRead.
Module WalkFtq.
Definition guards st i :=
  forall n, (n<3)%nat -> DutTrace.guarded st (MatchDiag.report i n).
Lemma taps st i : (i<8)%nat ->
  WalkPa.base st i = pick st 32 (MatchDiag.field i 415) /\
  bitSlice (WalkNext.fetch st i) 395 415 = pick st 20 (MatchDiag.field i 395) /\
  FetchValid.fault st i = (pick st 1 (MatchDiag.field i 394) =? 1) /\
  MatchDiagVa.expected st i = prior st i pc pc_in.
Proof. do 8 (destruct i;[intro;repeat split;reflexivity|]);lia. Qed.
Lemma high x : 0<=x<2^32 -> MatchDiagVa.high x = x/64.
Proof.
  intro X. unfold MatchDiagVa.high. rewrite bitSlice_alt by lia. unfold bitSlice'.
  change (x/64 mod 2^26=x/64). apply Z.mod_small.
  split; [apply Z.div_pos|apply Z.div_lt_upper_bound];lia.
Qed.
Section Run.
Variables (start:State) (env:nat->State) (snapshots:nat->State*State) (j:nat).
Let at_t t := fst (snapshots t).
Let old := at_t j.
Let st := at_t (S j).
Let i := Slots.slot (env (S j)).
(* FTQ writes and retention are checked by replay. Only the front
   FIFOs between I-cache response and FTQ allocation remain here. *)
Definition transfer :=
  exists t h, (0<t<=h)%nat /\ MatchFtqOrigin.last_write snapshots j (ftq old i) h /\
    WalkLive.last_bypass snapshots t /\
    forall f, view (MatchFtqBus.payload (at_t h)) f = view (WalkGroup.source (at_t t)) f.
Hypothesis L:DutTrace.legal start env snapshots (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis D:guards old i.
Lemma valid : (i<8)%nat.
Proof. exact (proj1 (Slots.on_trace _ _ _ _ L)). Qed.
Lemma check n : (n<3)%nat -> checks (selected snapshots j i) old i n.
Proof.
  intro N. exact (proj1 (reduction _ _ _ _ i n (DutEdge.previous _ _ _ _ L) valid ltac:(lia))
    (D n N) (proj2 E)).
Qed.
Lemma history f : pick old (bits f) (MatchDiag.field i (pos f)) = view (selected snapshots j i) f.
Proof. exact (select _ _ _ _ i f (DutEdge.previous _ _ _ _ L) valid). Qed.
Lemma aligned : WalkOrigin.aligned old i.
Proof.
  destruct (taps old i valid) as (A & B & F & P).
  assert (V:WalkPa.base old i=view (selected snapshots j i) Va) by exact (eq_trans A (history Va)).
  assert (X: WalkPa.va old i = pc_for (selected snapshots j i) (lane old i)).
  { unfold WalkPa.va,pc_for. rewrite V. reflexivity. }
  split; [exact (eq_trans X (eq_trans (check 1%nat ltac:(lia)) P))|].
  assert (Q:MatchDiagVa.high (WalkPa.va old i) = MatchDiagVa.high (WalkPa.base old i)).
  { rewrite X,V. exact (check 2%nat ltac:(lia)). }
  rewrite !high in Q;[exact Q| |].
  - unfold WalkPa.base. rewrite bitSlice_alt by lia. unfold bitSlice'. apply Z.mod_pos_bound;lia.
  - unfold WalkPa.va. apply Z.mod_pos_bound;lia.
Qed.
Lemma packet : transfer -> WalkReply.packet snapshots j i.
Proof.
  intros (t & h & [P T] & W & M & X).
  assert (N:(t<=j)%nat) by (destruct W;lia).
  assert (Y:forall f, view (selected snapshots j i) f = view (WalkGroup.source (at_t t)) f).
  { intro f. unfold selected. change (view (MatchDiagTrace.history snapshots j (ftq old i)) f = view (WalkGroup.source (at_t t)) f).
    rewrite (latest _ _ _ _ W). exact (X f). }
  destruct (Frame.at_edge _ _ _ _ (WalkOrigin.prefix _ _ _ _ t L ltac:(lia))) as [d H].
  destruct (WalkGroup.fields d (at_t t) H) as (VA & PPN & FT & R).
  destruct (taps old i valid) as (A & B & F & _).
  exists t. split;[lia|]. split.
  - apply (WalkGroup.valid_lane d (at_t t) H (lane old i)).
    + destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d' H'].
      exact (proj1 (good_tap d' old H' 3 (FetchLine.off i) ltac:(lia)
        (proj2 (proj1 (proj1 (proj2 (proj1 (proj2 (WalkPa.table i valid))))))))).
    + change (MatchDiagLive.lane_bit (view (WalkGroup.source (at_t t)) Valid) (lane old i)=1).
      rewrite <- Y. exact (check 0%nat ltac:(lia)).
  - split;[exact M|]. unfold WalkOrigin.carry. fold old.
    split; [exact (eq_trans A (eq_trans (history Va) (eq_trans (Y Va) VA)))|].
    split; [exact (eq_trans B (eq_trans (history Ppn) (eq_trans (Y Ppn) PPN)))|].
    refine (eq_trans F _). exact (f_equal (fun v => v =? 1) (eq_trans (history Fault) (eq_trans (Y Fault) FT))).
Qed.
Lemma records : (pick old 1 WalkBare.satp =? 1) = false ->
  transfer -> WalkMode.records old st i.
Proof.
  intros M T. exact (WalkReply.records _ _ _ _ L M aligned (packet T)).
Qed.
Theorem on_event : CsrIrq.arbitration old st ->
  (pick old 1 WalkBare.satp =? 1) = false ->
  (CsrIrq.taken old = false -> transfer) ->
  forall n, (2<=n<=11)%nat -> WalkPorts.passes st n.
Proof.
  intros C M O. apply (WalkMode.on_event _ _ _ _ L E C).
  intro T. exact (records M (O T)).
Qed.
End Run.
End WalkFtq.
