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
From Huma Require Import HumaDutSqNextReplay HumaDutSqNextWaveCert HumaDutSqNextWaves
 HumaDutSqNextMonitors HumaDutSqNextSignals HumaDutSqNextCollision.
Module SqNextGeneration.
Import SqNextSignals.
Definition keep (snapshots:nat -> IFF) b l k :=
 let st := fst (snapshots k) in running st && negb (fire st (route b l)).
Definition retained snapshots b l k j :=
 forall t, (k <= t < j)%nat -> keep snapshots b l t = true.
(* Only the writebacks strictly after allocation or reset can set a flush
   in the current generation. The next allocation takes priority over WB. *)
Definition clean snapshots b l j :=
 forall k, (k<j)%nat -> retained snapshots b l k j ->
 forall r, In r SqNextSensors.ports -> violator (fst (snapshots k)) r = true ->
 rob_tag (fst (snapshots k)) r <> Z.of_nat (8*l+b).
Lemma miss st n :
 collision st n = false <->
 forall r, In r SqNextSensors.ports -> violator st r = true ->
 rob_tag st r <> Z.of_nat n.
Proof.
 unfold collision. rewrite <- not_true_iff_false,existsb_exists.
 split.
 - intros X r I V E. apply X. exists r. split;[assumption|].
   unfold matches_tag. now rewrite V,E,Z.eqb_refl.
 - intros X [r [I V]]. unfold matches_tag in V.
   apply andb_true_iff in V as [T A]. exact (X r I T (proj1 (Z.eqb_eq _ _) A)).
Qed.
Lemma boundary snapshots b l j : keep snapshots b l j = false -> clean snapshots b l (S j).
Proof.
 intros A k K T. specialize (T j ltac:(lia)). congruence.
Qed.
Lemma extend snapshots b l j : keep snapshots b l j = true ->
 (clean snapshots b l (S j) <->
 collision (fst (snapshots j)) (8*l+b) = false /\ clean snapshots b l j).
Proof.
 intro K. rewrite miss. split.
 - intro E. split.
   + apply E;[lia|]. intros t T. now replace t with j by lia.
   + intros k U T. apply E;[lia|]. intros t V.
     destruct (Nat.eq_dec t j);[now subst|apply T;lia].
 - intros [M N] k U T. destruct (Nat.eq_dec k j) as [->|D];[exact M|].
   apply (N k);[lia|]. intros t V. apply T;lia.
Qed.
Lemma reset0 start0 env snapshots :
 DutTrace.legal start0 env snapshots O -> running (fst (snapshots O)) = false.
Proof.
 intro L. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A _]]].
 destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & [_ X] & _).
 pose proof (Retire.reset_path _ _ false H (eq_trans (A _ _ _ Retire.reset_row) X)) as P.
 unfold running,flag,word. rewrite (proj2 P). reflexivity.
Qed.
Lemma readback start0 env snapshots j b l :
 DutTrace.legal start0 env snapshots j -> (b<8)%nat -> (l<16)%nat -> (0<j)%nat ->
 ((snd (SqNextReplay.replay snapshots j b l) =? 1) = false <-> clean snapshots b l j).
Proof.
 induction j as [|j IH];intros L B I J;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (keep snapshots b l j) eqn:F.
 - assert (N:(0<j)%nat).
   { destruct j;[|lia]. unfold keep in F. now rewrite (reset0 _ _ _ P) in F. }
   rewrite (extend _ _ _ _ F). unfold keep in F.
   apply andb_true_iff in F as [R W]. apply negb_true_iff in W.
   cbn [SqNextReplay.replay]. rewrite R,W. cbn [snd].
   destruct (Frame.at_edge _ _ _ _ P) as [d H].
   rewrite (SqNextCollision.replayed d _ b l H B I).
   rewrite <- (IH P B I N), (SqNextReplay.history _ _ _ _ _ _ P B I).
   cbn [snd]. unfold flag. destruct (collision _ _), (word _ _ =? 1);cbn;intuition discriminate.
 - pose proof (boundary _ _ _ _ F) as A. split;[auto|].
   unfold keep in F. cbn [SqNextReplay.replay].
   destruct (running _), (fire _ _);try discriminate;reflexivity.
Qed.
Definition protected snapshots j i :=
 let a := RobPhysical.index (fst (snapshots j)) i in
 clean snapshots (a mod 8) (a/8) j.
Theorem event start0 env snapshots j i :
 DutTrace.legal start0 env snapshots (S j) ->
 let st := fst (snapshots j) in Priority.event (env j) (env (S j)) st i ->
 (RobFlags.on st i 5 = false <-> protected snapshots j i).
Proof.
 intros L st E. destruct (SqNextReplay.event _ _ _ _ _ L E) as [_ [_ F]].
 unfold st;rewrite F. destruct (RobPhysical.event _ _ _ _ _ L E) as [_ [_ [_ P]]].
 pose proof (proj1 (P i ltac:(lia))) as A.
 assert (J:(0<j)%nat).
 { destruct j;[|lia]. destruct E as [_ [R _]].
   destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
   discriminate (Retire.unique _ _ _ _ _ R Z). }
 unfold protected,SqNextReplay.selected. apply (readback _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L)).
 - apply Nat.mod_upper_bound;lia.
 - apply Nat.div_lt_upper_bound;[lia|exact A].
 - exact J.
Qed.
Definition contract env snapshots j i :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let x := NoWrite.insn prev i in let op := LoadHistory.key x in
  let q := qid prev i in
  let v := SqNextReplay.selected snapshots j i in
  (((fst v =? 5) = LoadHistory.loads op) /\
   (fst v = 5 ->
    bitSlice (LdTrace.report prev i) 38 70 = LoadAddress.address st /\
    bitSlice (LdTrace.report prev i) 0 6 = LoadHistory.bits op)) /\
  (((fst v =? 6) = stores op /\
   (fst v = 18 -> pick prev 5 (Npc.rob i 68) = 2)) /\
  (fst v = 6 ->
    (i = 0%nat -> protected snapshots j i) /\
    SqNextPermit.contract snapshots j i /\
    replayed snapshots j q 12 32 pa_in = LoadAddress.address st /\
    HumaStore.width (replayed snapshots j q 6 2 func_in) = bits op /\
    StqDataIssue.agrees env snapshots j q (bits op) (MemStep.operand st i x))).
Theorem equivalent start0 env snapshots j i :
 DutTrace.legal start0 env snapshots (S j) ->
 Priority.event (env j) (env (S j)) (fst (snapshots j)) i ->
 (contract env snapshots j i <-> StqDataFinal.contract env snapshots j i).
Proof.
 intros L E. destruct (SqNextReplay.event _ _ _ _ _ L E) as [X [Y Z]].
 unfold contract. cbv zeta. rewrite <- X.
 setoid_rewrite <- (event _ _ _ _ _ L E). reflexivity.
Qed.
End SqNextGeneration.
