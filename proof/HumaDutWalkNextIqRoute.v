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
From Huma Require Import HumaDutWalkNextIqStep HumaDutWalkNextIqArray HumaDutWalkNextIqRead
  HumaDutWalkNextBareFtq HumaDutMatchFront HumaDutStq.
From Huma Require Import HumaDutWalkNextIqOrigin HumaDutWalkNextIqLine HumaDutMatchDiagAll.
Import WalkIqOrigin.
Module WalkIqRoute.
Definition route env snapshots j i t :=
  exists h k,
    MatchFtqOrigin.last_write snapshots j (ftq (cycle snapshots j) i) h /\
    MatchFront.source env snapshots h=Some k /\ WalkIqOrigin.source snapshots k=Some t.
Lemma fields start env snapshots j i t :
  DutTrace.legal start env snapshots j -> route env snapshots j i t ->
  (t<j)%nat /\ forall f, view (selected snapshots j i) f = view (WalkGroup.source (cycle snapshots t)) f.
Proof.
  intros L (h & k & F & X & Y).
  destruct (MatchFront.selected _ _ _ _ _ _ _ L F X) as [[K J] E].
  destruct (decode _ _ _ k t (WalkOrigin.prefix _ _ _ _ k L ltac:(lia)) Y) as [T A].
  split;[lia|]. intro f. exact (eq_trans (f_equal (fun x => view x f) E) (A f)).
Qed.
(* A valid fetch lane cannot enter the following line. This also
   covers uncached packets, where only the first word is live. *)
Theorem same_line start env snapshots j i t :
  DutTrace.legal start env snapshots j -> (i<8)%nat -> route env snapshots j i t ->
  let old := cycle snapshots j in
  DutTrace.guarded old (MatchDiag.report i 0) -> DutTrace.guarded old (MatchDiag.report i 2).
Proof.
  intros L I R old G.
  apply (proj2 (reduction _ _ _ _ i 2 L I ltac:(lia))). intro A.
  pose proof (proj1 (reduction _ _ _ _ i 0 L I ltac:(lia)) G A) as V.
  destruct (fields _ _ _ _ _ _ L R) as [T F].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (Frame.at_edge _ _ _ _ (WalkOrigin.prefix _ _ _ _ t L ltac:(lia))) as [d' H'].
  assert (B:0<=lane old i<8).
  { exact (proj1 (good_tap d old H 3 (FetchLine.off i) ltac:(lia)
        (proj2 (proj1 (proj1 (proj2 (proj1 (proj2 (WalkPa.table i I))))))))). }
  change (MatchDiagLive.lane_bit (view (selected snapshots j i) Valid) (lane old i)=1) in V.
  rewrite F in V.
  change (MatchDiagVa.high (pc_for (selected snapshots j i) (lane old i)) =
    MatchDiagVa.high (view (selected snapshots j i) Va)).
  unfold pc_for. rewrite F.
  refine (proj2 (MatchDiagAll.no_cross _ _ _ B) _).
  - unfold view. rewrite bitSlice_alt by (cbn [pos bits];lia).
    unfold bitSlice'. apply Z.mod_pos_bound;cbn [pos bits];lia.
  - exact (WalkLine.response _ _ H' _ B V).
Qed.
Section Run.
Variables (start:State) (env:nat->State) (snapshots:nat->IFF) (j:nat).
Let old := cycle snapshots j.
Let st := cycle snapshots (S j).
Let i := Slots.slot (env (S j)).
Definition source_ok t :=
  let g:=WalkGroup.source (cycle snapshots t) in
  MatchDiagLive.lane_bit (view g Valid) (lane old i)=1 /\
  pc_for g (lane old i)=prior old i pc pc_in.
Definition history :=
  exists t, route env snapshots j i t /\ (0<t)%nat /\ WalkLive.last_bypass snapshots t /\ source_ok t.
Hypothesis L:DutTrace.legal start env snapshots (S j).
Lemma guards t : route env snapshots j i t -> source_ok t -> WalkFtq.guards old i.
Proof.
  intros R [V P]. pose proof (DutEdge.previous _ _ _ _ L) as D.
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
  destruct (fields _ _ _ _ _ _ D R) as [T F].
  assert (G:DutTrace.guarded old (MatchDiag.report i 0)).
  { apply (proj2 (reduction _ _ _ _ i 0 D I ltac:(lia))). intro A.
    change (MatchDiagLive.lane_bit (view (selected snapshots j i) Valid) (lane old i)=1).
    rewrite F. exact V. }
  intros n N. destruct n as [|[|[|n]]];[exact G| |exact (same_line _ _ _ _ _ _ D I R G)|lia].
  apply (proj2 (reduction _ _ _ _ i 1 D I ltac:(lia))). intro A.
  change (pc_for (selected snapshots j i) (lane old i) = MatchDiagVa.expected old i).
  unfold pc_for. rewrite F,(proj2 (proj2 (proj2 (WalkFtq.taps old i I)))). exact P.
Qed.
Theorem records :
  Priority.event (env j) (env (S j)) old i ->
  (pick old 1 WalkBare.satp =? 1)=false -> history -> WalkMode.records old st i.
Proof.
  intros E M (t & R & N & B & V).
  apply (WalkIqOrigin.records _ _ _ _ L E (guards t R V) M).
  destruct R as (h & k & W & X & Y). exists h,k,t. exact (conj W (conj X (conj Y (conj N B)))).
Qed.
Theorem on_event :
  Priority.event (env j) (env (S j)) old i -> CsrIrq.arbitration old st ->
  (pick old 1 WalkBare.satp =? 1)=false ->
  (CsrIrq.taken old=false -> history) ->
  forall n, (2<=n<=11)%nat -> WalkPorts.passes st n.
Proof.
  intros E C M O. apply (WalkMode.on_event _ _ _ _ L E C).
  intro T. exact (records E M (O T)).
Qed.
End Run.
End WalkIqRoute.
