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
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert HumaDutSqNextAlloc.
Import SqNextCert SqNextAlloc.
From Huma Require Import HumaDutSqNextValid HumaDutSqNextFields HumaDutRetire.
Import SqNextValid.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutMemStep HumaDutStqDataHistory HumaDutStqDataBridge.
From Huma Require Import HumaDutStqDataMem HumaDutSqNextPermit.
From Huma Require Import HumaDutSqNextMem HumaDutStqDataIssue HumaDutStqDataExecute.
From Huma Require Import HumaDutStqDataFinal.
From Huma Require Import HumaDutSqNextUpdate HumaDutSqNextDispatch HumaDutPriority HumaDutRobDonePhysical.
Import SqNextUpdate SqNextDispatch.
Module SqNextReplay.
Definition imported (snapshots:nat -> IFF) j b :=
 match j with
 | O => packet_kind (fst (snapshots O)) b
 | S n => early_kind (fst (snapshots n)) (fst (snapshots (S n))) b
 end.
(* Type is held through WB. On allocation the dispatch packet carries the
   type and clears flush. Without allocation, the event bus carries flush. *)
Fixpoint replay (snapshots:nat -> IFF) j b l : Z * Z :=
 let t := route b l in let u := start b l in
 match j with
 | O => let st := fst (snapshots O) in (word st (u+15), word st (u+7))
 | S n => let st := fst (snapshots n) in
   if running st then
    if fire st t then (imported snapshots n b,0)
    else (fst (replay snapshots n b l) mod 32, cut (word st (id (ev6 t))) 0 1)
   else (0,0)
 end.
Lemma history start0 env snapshots j b l :
 DutTrace.legal start0 env snapshots j -> (b<8)%nat -> (l<16)%nat ->
 let st := fst (snapshots j) in let u := start b l in
 replay snapshots j b l = (word st (u+15), word st (u+7)).
Proof.
 induction j as [|j IH];intros L B I st u;[reflexivity|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 cbn [replay]. set (prev := fst (snapshots j)). set (t := route b l).
 destruct (running prev) eqn:R.
 - destruct (fire prev t) eqn:F.
   + destruct (allocated _ _ _ _ b l L B I R F) as [X Y]. fold st prev u in X,Y.
     rewrite X,Y. destruct j;[reflexivity|]. exact (f_equal (fun k => (k,0)) (eq_sym (earlier _ _ _ _ _ P B))).
   + destruct (SqNextUpdate.on_trace _ _ _ _ _ _ L B I) as [X [Y _]].
     unfold next in X,Y. fold prev t st u in X,Y. rewrite R,F in X,Y.
     rewrite X,Y,(IH P B I). reflexivity.
 - destruct (SqNextUpdate.on_trace _ _ _ _ _ _ L B I) as [X [Y _]].
   unfold next in X,Y. fold prev t st u in X,Y. rewrite R in X,Y. now rewrite X,Y.
Qed.
Definition selected snapshots j i :=
 let a := RobPhysical.index (fst (snapshots j)) i in
 replay snapshots j (a mod 8) (a/8).
Theorem event start0 env snapshots j i :
 DutTrace.legal start0 env snapshots (S j) ->
 let st := fst (snapshots j) in Priority.event (env j) (env (S j)) st i ->
 let v := selected snapshots j i in
 Npc.ty st i = fst v /\ LdEnable.kind st i = fst v /\
 RobFlags.on st i 5 = (snd v =? 1).
Proof.
 intros L st E v. destruct (RobPhysical.event _ _ _ _ _ L E) as [_ [_ [_ P]]].
 destruct (P i ltac:(lia)) as [A [R _]]. fold st in A,R.
 set (a := RobPhysical.index st i) in *.
 assert (B:(a mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (I:(a/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 pose proof (DutEdge.previous _ _ _ _ L) as K. destruct (Frame.at_edge _ _ _ _ K) as [d H].
 destruct (SqNextFields.fields d st H i _ _ B I R) as [X [Y _]].
 change v with (replay snapshots j (a mod 8) (a/8)). rewrite (history _ _ _ _ _ _ K B I).
 exact (conj X (conj X Y)).
Qed.
Definition contract env snapshots j i :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let x := NoWrite.insn prev i in let op := LoadHistory.key x in
  let q := qid prev i in
  let v := selected snapshots j i in
  (((fst v =? 5) = LoadHistory.loads op) /\
   (fst v = 5 ->
    bitSlice (LdTrace.report prev i) 38 70 = LoadAddress.address st /\
    bitSlice (LdTrace.report prev i) 0 6 = LoadHistory.bits op)) /\
  (((fst v =? 6) = stores op /\
   (fst v = 18 -> pick prev 5 (Npc.rob i 68) = 2)) /\
  (fst v = 6 ->
    (i = 0%nat -> (snd v =? 1) = false) /\
    SqNextPermit.contract snapshots j i /\
    replayed snapshots j q 12 32 pa_in = LoadAddress.address st /\
    HumaStore.width (replayed snapshots j q 6 2 func_in) = bits op /\
    StqDataIssue.agrees env snapshots j q (bits op) (MemStep.operand st i x))).
Theorem equivalent start0 env snapshots j i :
 DutTrace.legal start0 env snapshots (S j) ->
 Priority.event (env j) (env (S j)) (fst (snapshots j)) i ->
 (contract env snapshots j i <-> StqDataFinal.contract env snapshots j i).
Proof.
 intros L E. destruct (event _ _ _ _ _ L E) as [X [Y Z]].
 unfold contract. cbv zeta. rewrite <- X, <- Z. reflexivity.
Qed.
End SqNextReplay.
