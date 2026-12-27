From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained HumaDutWbRobAlloc
 HumaDutMatchTree HumaDutMatchDispatch HumaDutMatchMux HumaDutMatchRoutes HumaDutMatchLatch
 HumaDutMatchPath HumaDutStqWrite HumaDutCapture.
From Huma Require Import HumaDutGprOriginCert HumaDutGprOriginEdge HumaDutWbRobOrigin.
From Huma Require Import HumaDutGprCommit HumaDutWb HumaDutRobMask HumaDutRobFlags
 HumaDutCsrIrq HumaDutRobDoneIndex HumaDutRobDoneBase HumaDutRobDoneCursor HumaDutRobDonePort
 HumaDutRobDonePhysical HumaDutSqNextFields HumaDutSqNextEntries HumaDutGprOriginDispatch
 HumaDutWbRobCapture HumaDutMatchHistory HumaDutMatchReplay HumaDutMatchWrite.
From Huma Require Import HumaDutGprOrigin HumaDutMatchRead HumaDutMatchMux HumaDutMatchPort
  HumaDutFetchLine HumaDutCapture0 HumaDutPriority HumaDutChecker HumaDutLoadDecode.
From Huma Require Import HumaDutGprOriginMatch HumaDutGprOriginId HumaDutGprOriginLink
 HumaDutRobDoneHistory HumaDutResultRd HumaDutWbRobCommit HumaDutGprAddr HumaDutUValue HumaDutExLoadReplay.
Module GprOriginCommit.
Import GprOrigin GprOriginMatch.
Lemma occupied start env snapshots k n :
  DutTrace.legal start env snapshots k -> (n<128)%nat ->
  RobHistory.sourced env snapshots k n ->
  GprOriginId.stored (fst (snapshots k)) n = Z.of_nat n.
Proof.
  intros L N [a [[A [C U]] [Alloc _]]].
  induction k as [|k IH];[lia|].
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  rewrite (GprOriginId.capture _ _ _ _ _ L N),
    (WbRobCommit.running _ _ _ _ P (proj1 (C k ltac:(lia)))).
  destruct (Nat.eq_dec a k) as [->|D].
  - rewrite Alloc. destruct (Frame.at_edge _ _ _ _ P) as [d H].
    exact (GprOriginLink.fresh_id d _ _ H N Alloc).
  - rewrite (U k ltac:(lia)). apply IH;[exact P|lia| |].
    + intros m M. apply C;lia.
    + intros m M. apply U;lia.
Qed.
Definition consistent env snapshots j i :=
  source snapshots j i <> 0 \/
  ~ RobHistory.expanded env snapshots j (RobPhysical.index (fst (snapshots j)) i).
Theorem dispatched start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  Priority.event (env j) (env (S j)) (fst (snapshots j)) i ->
  consistent env snapshots j i ->
  MatchReplay.dispatched snapshots j i = insn (source snapshots j i).
Proof.
  intros L I E X. pose proof (DutEdge.previous _ _ _ _ L) as P.
  destruct j as [|j].
  { destruct E as [_ [R _]]. destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & F & _).
    discriminate (Retire.unique _ _ _ _ _ R F). }
  destruct X as [X|X];[exact (GprOriginLink.same_packet _ _ _ _ _ P I X)|].
  destruct (RobHistory.event _ _ _ _ _ L E i (Nat.le_refl _)) as [S0|B];[|contradiction].
  apply (GprOriginMatch.dispatched _ _ _ _ _ P I).
  rewrite (GprOriginLink.row_id _ _ _ _ _ P I),
    (occupied _ _ _ _ (RobPhysical.index (fst (snapshots (S j))) i) P (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ P) I)) S0).
  exact (Nat2Z.id _).
Qed.
Theorem matching start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let prev:=fst (snapshots j) in let st:=fst (snapshots (S j)) in
  let i:=Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i ->
  consistent env snapshots j i ->
  (PhysicalChecker.matching prev st i <->
   ((flag st 206619=true \/ LoadDecode.accepted st=true) ->
    insn (source snapshots j i) = FetchLine.instruction prev i)).
Proof.
  intros L prev st i E C. unfold prev,st,i. rewrite (MatchReplay.reduction _ _ _ _ L E).
  unfold MatchReplay.instruction_path.
  rewrite (dispatched _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L)) E C). reflexivity.
Qed.
(* Decode the same upstream word that supplied the write permission and
   architectural register. The retired instruction is needed only when
   the checker accepts it. *)
Definition contract (snapshots:nat->IFF) j i :=
  let prev:=fst (snapshots j) in let st:=fst (snapshots (S j)) in
  let z:=source snapshots j i in let x:=insn z in let r:=GprAddr.rd st x in
  destination z (RobFlags.exceptions prev i) (CsrIrq.taken prev) = r /\
  (r <> 0 -> UValue.write st x (Capture.prior prev i pc pc_in) =
              Some (ExLoadReplay.read snapshots j i)).
Theorem equivalent start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let prev:=fst (snapshots j) in let st:=fst (snapshots (S j)) in
  let i:=Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i ->
  consistent env snapshots j i ->
  PhysicalChecker.matching prev st i ->
  (GprCommit.contract snapshots j i <-> contract snapshots j i).
Proof.
  intros L prev st i E C M.
  pose proof (proj1 (matching _ _ _ _ L E C) M) as X.
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  destruct j as [|j].
  { destruct E as [_ [R _]]. destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & F & _).
    discriminate (Retire.unique _ _ _ _ _ R F). }
  unfold GprCommit.contract,contract,i. cbv zeta.
  rewrite (GprOrigin.exact_destination _ _ _ _ _ P I).
  destruct (LoadDecode.accepted (fst (snapshots (S (S j))))) eqn:A.
  - rewrite (X (or_intror eq_refl)). reflexivity.
  - unfold GprAddr.rd. rewrite A.
    destruct (ResultRd.trapped (fst (snapshots (S (S j)))));intuition.
Qed.
End GprOriginCommit.
