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
From Huma Require Import HumaDutReadZero HumaDutFtqPcIndex HumaDutMatchFtqEdge.
From Huma Require Import HumaDutWalkNextIqOrigin HumaDutWalkNextIqPathStep HumaDutWalkNextIqPath
  HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqPorts HumaDutMatchPort HumaDutStqPack.
Import WalkIqPath WalkIqPathStep WalkIqOrigin MatchFtqPorts.
Module WalkIqPte.
Local Opaque MatchFtq.array WalkIq.array.
Lemma port start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let st := cycle snapshots j in
  0<=ftq st i<64 /\ WalkNext.fetch st i=MatchFtq.item st (ftq st i).
Proof.
  intros L I st. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  destruct (MatchFtqPorts.cert _ I) as [T [J W]].
  pose proof (MatchPort.address d _ H _ 6 (or_intror eq_refl) T) as Q.
  change (0<=ftq st i<64) in Q. split;[exact Q|].
  assert (B:0<=MatchFtq.item st (ftq st i)<2^447) by (apply Z.mod_pos_bound;lia).
  pose proof (MatchPort.access d st H i 6 447 (StqPack.expr MatchFtq.array) (at_slot i) (MatchFtq.item st (ftq st i))
    (or_intror eq_refl) ltac:(lia) T W U B
    (fun A => MatchFtqView.array_shift d st H _ _ Q A)) as E.
  assert (R:WalkNext.fetch st i=word st (ReadZero.id (FtqPcIndex.result (at_slot i)))).
  { do 8 (destruct i;[reflexivity|]);lia. }
  rewrite R. exact (MatchFtqBus.same _ _ _ _ _ E).
Qed.
Lemma ftq_replay start env snapshots j q f :
  DutTrace.legal start env snapshots j -> 0<=q<64 ->
  view (MatchFtq.item (cycle snapshots j) q) f = view (MatchDiagTrace.history snapshots j q) f.
Proof.
  intros L Q. induction j as [|j IH];[reflexivity|].
  refine (eq_trans (step _ _ _ _ false q f L Q) _).
  change (view (MatchDiagTrace.group (fst (snapshots j)) q) f = view (MatchDiagTrace.history snapshots (S j) q) f).
  unfold MatchDiagTrace.group. cbn [MatchDiagTrace.history].
  destruct (MatchFtqEdge.writes _ _);[reflexivity|exact (IH (DutEdge.previous _ _ _ _ L))].
Qed.
Lemma iq_replay start env snapshots k q t f :
  DutTrace.legal start env snapshots k -> 0<=q<16 -> producer snapshots k q=Some t ->
  view (WalkIq.item (cycle snapshots k) q) f = view (WalkGroup.source (cycle snapshots t)) f.
Proof.
  induction k as [|k IH];intros L Q P; [discriminate|].
  cbn [producer] in P.
  refine (eq_trans (step _ _ _ _ true q f L Q) _).
  change (view (WalkIqStep.group (cycle snapshots k) q) f = view (WalkGroup.source (cycle snapshots t)) f).
  unfold WalkIqStep.group. destruct (WalkIqStep.writes (cycle snapshots k) q).
  - injection P as <-. reflexivity.
  - exact (IH (DutEdge.previous _ _ _ _ L) Q P).
Qed.
Theorem delivered start env snapshots j i h k t :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  MatchFtqOrigin.last_write snapshots j (ftq (fst (snapshots j)) i) h ->
  MatchFront.source env snapshots h=Some k -> WalkIqOrigin.source snapshots k=Some t ->
  StqWrite.cut (WalkNext.fetch (fst (snapshots j)) i) 0 130 = word (fst (snapshots t)) 177166.
Proof.
  intros L I F R Q. destruct (port _ _ _ _ _ L I) as [B X].
  destruct (MatchFront.selected _ _ _ _ _ _ _ L F R) as [[K N] Y].
  pose proof (WalkOrigin.prefix _ _ _ _ k L ltac:(lia)) as Lk.
  destruct (Stq.on_trace _ _ _ _ Lk) as [d [H U]].
  destruct (WalkIqRead.read d (cycle snapshots k) H U) as [A V].
  destruct (WalkIqOrigin.decode _ _ _ _ _ Lk Q) as [M _].
  destruct (Frame.at_edge _ _ _ _ (WalkOrigin.prefix _ _ _ _ t L ltac:(lia))) as [d' H'].
  refine (eq_trans _ (proj2 (proj2 (proj2 (WalkGroup.fields d' _ H'))))).
  apply join_all. intro f.
  refine (eq_trans (f_equal (fun x => view x f) X) _).
  refine (eq_trans (ftq_replay _ _ _ _ _ f L B) _).
  refine (eq_trans (f_equal (fun x => view x f) Y) _).
  refine (eq_trans (f_equal (fun x => view x f) V) _).
  exact (iq_replay _ _ _ _ _ _ f Lk A Q).
Qed.
End WalkIqPte.
