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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank0
  HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutEdgeRetire HumaDutCapture HumaDutCapture0 HumaDutCapture1 HumaDutCapture2
  HumaDutCapture3 HumaDutWb HumaDutWbSelect HumaDutStoreTrace HumaDutPc
  HumaDutCsrTrace HumaDutCsrEvent HumaStore LatestVisibleWrite.
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutPriority HumaDutDest HumaDutDestTrace
  HumaDutLoadTrace HumaDutLoadFetch HumaDutLoadHistory HumaDutLoadAddress.
Import Bus Capture.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutCommit HumaDutChecker HumaDutPrf HumaDutFetchLine
  HumaDutResultPath HumaDutResultRd HumaDutRefBank HumaDutLoadDecode.
Module WritePath.
Definition field prev i := bitSlice (prior prev i instruction instruction_in) 7 12.
Definition target prev st i :=
  if ResultRd.supplied st then
    match ResultPath.chosen st with Some _ => field prev i | None => 0 end
  else 0.
Definition destination prev st i := WB.destination (negb (ResultRd.trapped st)) (target prev st i).
Definition actual prev i := WB.destination (Dest.write prev i) (Dest.dest prev i mod 32).
Definition writeback prev st i :=
  actual prev i = destination prev st i /\
  (actual prev i <> 0 -> Prf.result prev st i = ResultPath.result_value st (ResultPath.chosen st)).
Lemma decode start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> PhysicalChecker.matching prev st i ->
  ResultPath.destination st (ResultPath.chosen st) = target prev st i /\
  DutTrace.signal st 100663 1 (Z.b2z (ResultRd.trapped st)).
Proof.
  intros L st prev i A M.
  destruct (ResultRd.decode _ _ _ _ L A) as [R B]. split; [|exact B].
  fold st in R. unfold ResultPath.destination,target.
  destruct (ResultRd.supplied st) eqn:S.
  - unfold ResultRd.supplied in S. apply andb_true_iff in S as [E _].
    pose proof (LoadFetch.fetch _ _ _ _ L A) as Y. fold st i in Y. rewrite E in Y.
    pose proof (FetchLine.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))) as X.
    fold st prev in X. rewrite Y,X,<- (M (or_intror E)) in R.
    destruct (ResultPath.chosen st);[exact R|reflexivity].
  - destruct (ResultPath.chosen st);[exact R|reflexivity].
Qed.
Theorem reduce start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i ->
  PhysicalChecker.matching prev st i -> writeback prev st i -> Commit.writes prev st i.
Proof.
  intros L st prev i E M [D V].
  destruct (decode _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) M) as [X T].
  destruct (ResultPath.on_trace _ _ _ _ L) as [U [z [Y Z]]].
  fold st prev i in X,T. fold st in U,Y,Z. rewrite X in U,Z.
  intros trap a y Tr Addr Data.
  assert (trap = ResultRd.trapped st) as ->.
  { pose proof (Retire.unique _ _ _ _ _ Tr T) as B.
    destruct trap,(ResultRd.trapped st);try reflexivity;discriminate B. }
  rewrite (Retire.unique _ _ _ _ _ Addr U). split;[exact D|].
  intro N. change (destination prev st i <> 0) in N.
  assert (Q : target prev st i <> 0).
  { unfold destination, WB.destination in N. destruct (negb (ResultRd.trapped st));congruence. }
  assert (B : source st i rd_data = y mod 2^32).
  { rewrite (Retire.unique _ _ _ _ _ Data Y), (Z Q).
    unfold st. rewrite (Prf.on_trace _ _ _ _ i L (proj1 (proj2 E)) (proj1 (Slots.on_trace _ _ _ _ L))).
    exact (V (fun F => N (eq_trans (eq_sym D) F))). }
  split;[exact B|]. rewrite B. exact (RefBank.on_trace _ _ _ _ _ _ L U Data Q).
Qed.
End WritePath.
