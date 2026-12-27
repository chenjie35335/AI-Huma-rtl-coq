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
Module WalkIqOrigin.
Definition cycle (snapshots:nat->IFF) t := fst (snapshots t).
(* Track the last physical write, including writes on a clear.
   A cell never written since initialization has no producer. *)
Fixpoint producer snapshots k q :=
  match k with
  | O => None
  | S n => if WalkIqStep.writes (cycle snapshots n) q then Some n else producer snapshots n q
  end.
Definition source snapshots k := producer snapshots k (WalkIqRead.head (cycle snapshots k)).
Lemma field start env snapshots k q t :
  DutTrace.legal start env snapshots k -> 0<=q<16 -> producer snapshots k q=Some t ->
  (t<k)%nat /\ forall f, view (WalkIq.item (cycle snapshots k) q) f =
       view (WalkGroup.source (cycle snapshots t)) f.
Proof.
  induction k as [|k IH];intros L Q P; [discriminate|].
  cbn [producer] in P.
  assert (E:forall f, view (WalkIq.item (cycle snapshots (S k)) q) f =
       view (WalkIqStep.group (cycle snapshots k) q) f).
  { intro f. exact (WalkIqStep.step _ _ _ _ q f L Q). }
  unfold WalkIqStep.group in E. destruct (WalkIqStep.writes (cycle snapshots k) q).
  - injection P as <-. split;[lia|exact E].
  - destruct (IH (DutEdge.previous _ _ _ _ L) Q P) as [K R].
    split;[lia|]. intro f. exact (eq_trans (E f) (R f)).
Qed.
Theorem decode start env snapshots k t :
  DutTrace.legal start env snapshots k -> source snapshots k=Some t ->
  (t<k)%nat /\ forall f, view (word (cycle snapshots k) 177195) f =
       view (WalkGroup.source (cycle snapshots t)) f.
Proof.
  intros L T. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  destruct (WalkIqRead.read d (cycle snapshots k) H U) as [Q R].
  change (word (cycle snapshots k) 177195 = WalkIq.item (cycle snapshots k) (WalkIqRead.head (cycle snapshots k))) in R.
  rewrite R. exact (field _ _ _ _ _ _ L Q T).
Qed.
Section Run.
Variables (start:State) (env:nat->State) (snapshots:nat->IFF) (j:nat).
Let old := cycle snapshots j.
Let st := cycle snapshots (S j).
Let i := Slots.slot (env (S j)).
(* The only pipeline precondition is that the selected slot originates
   in a post-reset IQ write. The origin follows FTQ, hold, F2B and IQ
   controls. No equality between packet values is required. *)
Definition origin :=
  exists h k t,
    MatchFtqOrigin.last_write snapshots j (ftq old i) h /\
    MatchFront.source env snapshots h=Some k /\
    source snapshots k=Some t /\ (0<t)%nat /\ WalkLive.last_bypass snapshots t.
Hypothesis L : DutTrace.legal start env snapshots (S j).
Lemma transfer : origin -> WalkFtq.transfer env snapshots j.
Proof.
  intros (h & k & t & W & F & Q & N & M).
  pose proof (proj1 W) as J.
  destruct (MatchFront.origin _ _ _ h k (WalkOrigin.prefix _ _ _ _ h L ltac:(lia)) F) as [K X].
  destruct (decode _ _ _ k t (WalkOrigin.prefix _ _ _ _ k L ltac:(lia)) Q) as [T A].
  exists t,h. split;[lia|]. split;[exact W|]. split;[exact M|].
  intro f. exact (eq_trans (f_equal (fun x => view x f) X) (A f)).
Qed.
Theorem records :
  Priority.event (env j) (env (S j)) old i -> WalkFtq.guards old i ->
  (pick old 1 WalkBare.satp =? 1)=false -> origin -> WalkMode.records old st i.
Proof.
  intros E G M O. exact (WalkFtq.records _ _ _ _ L E G M (transfer O)).
Qed.
Theorem on_event :
  Priority.event (env j) (env (S j)) old i -> WalkFtq.guards old i ->
  CsrIrq.arbitration old st -> (pick old 1 WalkBare.satp =? 1)=false ->
  (CsrIrq.taken old = false -> origin) ->
  forall n, (2<=n<=11)%nat -> WalkPorts.passes st n.
Proof.
  intros E G C M O. exact (WalkFtq.on_event _ _ _ _ L E G C M (fun T => transfer (O T))).
Qed.
End Run.
End WalkIqOrigin.
