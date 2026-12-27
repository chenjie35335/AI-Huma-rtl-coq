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
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutMemStep HumaDutStqDataHistory HumaDutStqDataBridge.
From Huma Require Import HumaDutStqDataMem HumaDutSqNextPermit.
From Huma Require Import HumaDutSqNextMem HumaDutStqDataIssue HumaDutStqDataExecute.
From Huma Require Import HumaDutStqDataFinal HumaDutExLoadFields.
From Huma Require Import HumaDutStqDataResolve HumaDutStqDataResolved.
From Huma Require Import HumaDutSqNextReplay HumaDutPriority HumaDutMatchReplay.
From Huma Require Import HumaDutSqNormal HumaDutSqNextGeneration HumaDutReadTrace HumaDutStoreTrace HumaDutCsrEvent HumaDutStqStaResult HumaDutStqStaHistory.
Module StoreSingle.
Definition field (env:nat->State) (snapshots:nat->IFF) j i n :=
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let q := qid old i in let w := bits (raw_key st i) in
  if Nat.eqb n 18 then (committing old i && permitted old i) = fires st i
  else fires st i = true ->
    if Nat.eqb n 21 then StqStaResult.pa env snapshots j q = LoadAddress.address st
    else if Nat.eqb n 22 then HumaStore.width (StqStaHistory.func env snapshots j q) = w
    else replayed snapshots j q 2 32 data_in mod 2^w = StoreDecodeData.rs2 st mod 2^w.
Theorem on_trace start env snapshots j n :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  In n [18;21;22;23]%nat ->
  (Priority.event (env j) (env (S j)) prev i -> field env snapshots j i n) ->
  PhysicalEvent.passes st n.
Proof.
  intros L st prev i N K. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  assert (R : (17<=n<=70)%nat) by (cbn in N;lia).
  destruct (ReadTrace.active_dec _ _ H) as [A|Q].
  2: { apply Forall_forall. intros p Y. apply (proj1 (Forall_forall _ _) (PhysicalGuard.disabled _ _ _ _ L Q)).
       apply in_concat. exists (nth n checker_ports []). split;[|exact Y]. apply nth_In.
       change (n<71)%nat. lia. }
  specialize (K (proj1 (EdgeRetire.active_iff _ _ _ _ L) A)).
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  destruct (StqTrace.on_trace _ _ _ _ i P I) as (B & En & Wid & Addr & Val).
  destruct (StqHistory.on_trace _ _ _ _ _ P B) as (D & U & W).
  destruct (StqStaHistory.history _ _ _ _ _ P B) as (Pa & Sz & _).
  rewrite (StqStaResult.exact_pa _ _ _ _ _ P) in Pa.
  destruct (StoreDecode.trace _ _ _ _ L A) as [Y Z].
  destruct (StqProtocol.fetch _ _ _ _ L A) as [F T].
  unfold field in K. cbv zeta in K. fold st prev i in K,Y,Z,F,T,En,Wid,Addr,Val,D,U,W,Pa,Sz.
  apply (Frame.pass d st H n R).
  destruct N as [<-|N].
  { pose proof (proj2 (Priority.capture _ _ _ _ L _ _ st_en_checked st_en_ff)) as X.
    change (DutTrace.signal st 103987 1 (prior prev i st_en st_en_in)) in X.
    change (committing prev i && permitted prev i = fires st i) in K.
    assert (B0 : active prev i = (committing prev i && permitted prev i)) by exact (StqProtocol.decoded _ _ _ _ _ P I).
    rewrite En,B0,K,<- F in X.
    exact (StoreTrace.enabled _ _ H _ X Y). }
  destruct (StoreDecode.enabled st) eqn:E.
  2: { destruct (StoreTrace.no_payload _ _ H Y) as [X [J M]].
       destruct N as [<-|[<-|[<-|[]]]];assumption. }
  destruct (Z eq_refl) as [PA Size].
  pose proof (eq_sym F) as On.
  assert (Lw:StoreTrace.low_signal st 100016 7 6 (StoreDecode.size st)).
  { exists (StoreDecode.size st). split;[exact Size|exact (Z.mod_small _ _ (StoreDecode.width_range st))]. }
  pose proof (StoreTrace.low_read _ _ H 279 555 100016 7 6 _ ltac:(vm_compute;auto) ltac:(lia) Lw) as Low.
  destruct N as [<-|[<-|[<-|[]]]].
  - pose proof (proj2 (Priority.capture _ _ _ _ L _ _ st_addr_checked st_addr_ff)) as X.
    change (DutTrace.signal st 103992 32 (prior prev i st_addr st_addr_in)) in X.
    change (fires st i = true -> StqStaResult.pa env snapshots j (qid prev i) = LoadAddress.address st) in K.
    rewrite Addr,U,Pa,(K On) in X.
    intro. apply (StoreTrace.equal_nodes _ _ _ _ 32 (LoadAddress.address st)).
    + exact (read_at _ _ H 103992 32 105 93 _ ltac:(vm_compute;auto) X).
    + exact (read_at _ _ H 100104 32 832 205 _ ltac:(vm_compute;auto) PA).
  - pose proof (proj2 (Priority.capture _ _ _ _ L _ _ st_width_checked st_width_ff)) as X.
    change (DutTrace.signal st 104019 6 (prior prev i st_width st_width_in)) in X.
    change (fires st i = true -> HumaStore.width (StqStaHistory.func env snapshots j (qid prev i)) =
      bits (raw_key st i)) in K.
    rewrite Wid,W,Sz,(K On),<- (T On) in X.
    intro. exists (Frame.bits 6 (StoreDecode.size st)),(Frame.bits 6 (StoreDecode.size st)).
    exact (conj (read_at _ _ H 104019 6 105 94 _ ltac:(vm_compute;auto) X) (conj Low eq_refl)).
  - pose proof (proj2 (Priority.capture _ _ _ _ L _ _ st_data_checked st_data_ff)) as X.
    change (DutTrace.signal st 104048 32 (prior prev i st_data st_data_in)) in X.
    rewrite Val,D in X.
    refine (StoreTrace.store_data _ _ H _ _ _ X (StoreDecodeData.trace _ _ _ _ L A E)
      Low (StoreBus.size_ok st) (StoreBus.masked st _ _)).
    rewrite (T On). exact (K On).
Qed.
Theorem disabled start env snapshots j n :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let i := Slots.slot (env (S j)) in
  (21<=n<=23)%nat ->
  (LoadDecode.accepted st = false \/ stores (raw_key st i) = false \/ LoadDecode.fault st = true) ->
  PhysicalEvent.passes st n.
Proof.
  intros L st i N D. assert (B : fires st i = false).
  { unfold fires. destruct D as [->|[->| ->]];[reflexivity|rewrite andb_false_r|rewrite andb_false_r];reflexivity. }
  refine (on_trace _ _ _ _ n L ltac:(cbn;lia) _).
  intro E. unfold field. rewrite (proj2 (Nat.eqb_neq n 18) ltac:(lia)).
  intro U. change (fires st i = true) in U. congruence.
Qed.
(* No assumption about load addresses, write width or payload is needed here. *)
Definition control (snapshots:nat->IFF) j i :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  SqNormal.decode_ok prev st i /\
  (Npc.ty prev i = 6 ->
    (i=0%nat -> SqNextGeneration.protected snapshots j i) /\
     SqNextPermit.contract snapshots j i).
Theorem enable start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  (Priority.event (env j) (env (S j)) prev i ->
    CsrIrq.arbitration prev st /\ (LdEnable.trap prev = false -> control snapshots j i)) ->
  PhysicalEvent.passes st 18.
Proof.
  intros L prev st i R. refine (on_trace _ _ _ _ 18%nat L (or_introl eq_refl) _).
  intro E. destruct (R E) as [C K]. pose proof (DutEdge.previous _ _ _ _ L) as P.
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
  change (committing prev i && permitted prev i = fires st i).
  destruct (LdEnable.trap prev) eqn:T.
  { exact (eq_trans (eq_sym (StqProtocol.decoded _ _ _ _ _ P I))
      (eq_trans (proj1 (Upstream.trap_store _ _ _ _ L A C T)) (proj1 (StqProtocol.fetch _ _ _ _ L A)))). }
  destruct (K eq_refl) as [D W].
  pose proof (SqNormal.decoded prev st i (proj2 (proj2 E)) D) as V.
  pose proof (Upstream.store_fire _ _ _ _ L A C) as F.
  change (fires st i = stores (raw_key st i) && negb (LdEnable.trap prev)) in F.
  rewrite F,T,andb_true_r. unfold committing. rewrite V.
  destruct (stores (raw_key st i)) eqn:X;[|reflexivity].
  assert (Y : Npc.ty prev i = 6) by (apply Z.eqb_eq;exact (eq_trans (proj1 D) X)).
  destruct (W Y) as [G U]. destruct (proj1 (SqNextPermit.on_trace _ _ _ _ _ P I) U) as (B & J & M).
  destruct (Frame.at_edge _ _ _ _ P) as [d H].
  rewrite (SqFlush.no_flush d prev H i I (proj2 (proj2 E)) T Y
    (fun a => proj2 (SqNextGeneration.event _ _ _ _ _ L E) (G a))).
  change (permitted prev i = true). change (SqGates.before prev (S i) = true) in B.
  rewrite SqPrefix.group,V in B. cbn [negb orb] in B. apply andb_true_iff in B as [O Z].
  fold prev i in J,M. unfold permitted. rewrite (SqPrefix.ready_eq d prev H i I),J.
  rewrite (andb_comm (SqGates.aligned prev i)),Z,O.
  destruct M as [-> | ->];[reflexivity|now rewrite orb_true_r].
Qed.
End StoreSingle.
