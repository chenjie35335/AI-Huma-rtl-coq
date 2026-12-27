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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutNpcNextMux HumaDutIrqPolicy HumaDutIrqExact
 HumaDutCsrIrq HumaDutLdStep HumaDutRdStep HumaDutRedirect HumaDutDirectTrap
 HumaDutRedirectStep.
From Huma Require Import HumaDutNpcNextImm HumaDutNpcNextField HumaDutNpcNextStep.
From Huma Require Import HumaDutNpcNextControl HumaDutNpcNextBru HumaDutNpcNextCond HumaDutStq.
From Huma Require Import HumaDutNpcNextHistory HumaDutNpcNextRead HumaDutNpcNextTable
  HumaDutNpcNextPacket HumaDutNpcNextPort HumaDutNpcNextStage HumaDutNpcNextCapture
  HumaDutPrfEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcNextReplay HumaDutReadZero HumaDutWbRobRest HumaDutWbRobEdge
 HumaDutWbRobRetained HumaDutWbRobCapture HumaDutWbRobHistory HumaDutRobDoneProgress
 HumaDutSqNextReplay HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutRetire HumaDutInput.
From Huma Require Import HumaDutNpcNextExpect HumaDutWbRobMask HumaDutWbRobKeep
 HumaDutWbRobStep HumaDutWbRobPending HumaDutRobDoneIndex.
From Huma Require Import HumaDutNpcNextOrigin HumaDutNpcNextCarry HumaDutNpcNextLife
 HumaDutNpcNextLowTable HumaDutNpcNextOther HumaDutNpcNextPorts HumaDutWbRobLine.
From Huma Require Import HumaDutNpcNextGates HumaDutNpcNextDispatch HumaDutSqNextEntries
 HumaDutSqNextFields HumaDutSqNextGeneration HumaDutSqNextUpdate HumaDutSqNextReplay HumaDutStqWrite.
From Huma Require Import HumaDutNpcNextPending HumaDutWbRobRetained.
Module NpcDeepProtect.
Import NpcNextPort NpcNextExpect NpcNextDispatch NpcNextOrigin NpcNextCarry NpcNextGates NpcNextPending.
Definition store_silent st n :=
  match nth_error NpcNextLowTable.table n with
  | Some p => silent st (memories p)
  | None => False
  end.
(* No BRU data yet: only the three store-address selectors can also clear G1.
   Once a BRU has supplied the value, all writes must preserve that value. *)
Definition protected snapshots j n :=
  forall m, (m<j)%nat -> WbRobRetained.unallocated snapshots m j n ->
  (forall p, (m<=p<j)%nat -> misses (fst (snapshots p)) n) ->
  match origin snapshots m n with
  | Some _ => lower (fst (snapshots m)) n = false
  | None => store_silent (fst (snapshots m)) n
  end.
Lemma quiet d st n :
  observed d st -> (n<128)%nat ->
  NpcNextPort.hit st false (Z.of_nat n) = false ->
  NpcNextPort.hit st true (Z.of_nat n) = false ->
  store_silent st n ->
  silent st (of_row (WbRobEdge.entry n)).
Proof.
  intros H N F T X.
  destruct (NpcNextLowTable.lookup _ N) as [p [D _]]. unfold store_silent in X. rewrite D in X.
  destruct (NpcNextTable.lookup _ N) as [r [Y V]].
  assert (W:nth_error WbRobEdge.tails n = Some (WbRobEdge.entry n)).
  { exact (nth_error_nth' WbRobEdge.tails WbRobEdge.dummy N). }
  pose proof (entry _ _ _ _ _ _ _ _ _ _ (proj1 tables) W D) as A.
  pose proof (entry _ _ _ _ _ _ _ _ _ _ (proj2 tables) W Y) as B.
  rewrite <- (firstn_skipn 3 (of_row (WbRobEdge.entry n))).
  fold (early (WbRobEdge.entry n)) (late (WbRobEdge.entry n)).
  rewrite A,B. apply Forall_app. exact (conj X (bru _ _ _ _ H N V F T)).
Qed.
Lemma pending start env snapshots j n :
  DutTrace.legal start env snapshots j -> (n<128)%nat -> (0<j)%nat ->
  control (ty (fst (snapshots j)) n) = true ->
  origin snapshots j n = None -> protected snapshots j n ->
  waiting (fst (snapshots j)) n = true.
Proof.
  induction j as [|j IH];intros L N J C O A;[lia|].
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
  assert (I:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
  set (st:=fst (snapshots j)) in *.
  destruct (WbRobEdge.replaced st n) eqn:R;[exact (allocate _ _ _ _ _ L N R C)|].
  pose proof (proj1 (SqNextUpdate.on_trace _ _ _ _ _ _ L B I)) as Y.
  change (ty (fst (snapshots (S j))) n =
     SqNextUpdate.next st (SqNextAlloc.route (n mod 8) (n/8)) 0 5 (ty st n mod 32)) in Y.
  rewrite Y in C. unfold SqNextUpdate.next in C. rewrite (NpcNextLife.fire _ _ N),R in C.
  destruct (SqNextUpdate.running st) eqn:Z;[|discriminate].
  assert (D:(0<j)%nat).
  { destruct j;[|lia]. unfold st in Z. rewrite (SqNextGeneration.reset0 _ _ _ P) in Z. discriminate. }
  destruct (Frame.at_edge _ _ _ _ P) as [d H].
  rewrite (Z.mod_small _ _ (range d st n H N)) in C.
  cbn [origin] in O. change (fst (snapshots j)) with st in O. rewrite R in O.
  destruct (hit st true (Z.of_nat n)) eqn:T;[discriminate|].
  destruct (hit st false (Z.of_nat n)) eqn:F;[discriminate|].
  assert (O0:origin snapshots j n=None /\ store_silent st n).
  { pose proof (A j ltac:(lia)
      ltac:(intros m M;replace m with j by lia;exact R)
      ltac:(intros m M;replace m with j by lia;exact (conj T F))) as Q.
    change (fst (snapshots j)) with st in Q.
    destruct (origin snapshots j n) eqn:Old;[rewrite Q in O;discriminate|auto]. }
  destruct O0 as [Old S0].
  assert (A':protected snapshots j n).
  { intros m M U Y0. apply A;[lia| |].
    - intros p Q. destruct (Nat.eq_dec p j) as [->|Q'];[exact R|apply U;lia].
    - intros p Q. destruct (Nat.eq_dec p j) as [->|Q'];[exact (conj T F)|apply Y0;lia]. }
  pose proof (IH P N D C Old A') as G.
  pose proof (quiet d st n H N F T S0) as Silent.
  pose proof (WbRobCapture.outcome _ _ _ _ _ _ L (WbRobEdge.physical _ N)) as V.
  unfold waiting. rewrite V. change (fst (snapshots j)) with st. fold (SqNextUpdate.running st).
  fold (WbRobEdge.replaced st n). rewrite Z,R.
  exact (NpcNextCarry.carry _ _ H _ N G Silent).
Qed.
Theorem present start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let n := RobPhysical.index old i in
  Priority.event (env j) (env (S j)) old i ->
  CsrIrq.taken old = false -> Npc.ctl old i = true ->
  protected snapshots j n -> exists k l, origin snapshots j n = Some (k,l).
Proof.
  intros L old n E I C A.
  destruct (origin snapshots j n) as [[k l]|] eqn:O;[eauto|].
  destruct (RobProgress.event _ _ _ _ _ L E) as [[[_ [_ [_ V]]] _] _].
  destruct (V i ltac:(lia)) as [N [_ D]]. fold old n in D,N.
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  assert (J:(0<j)%nat).
  { destruct j;[|lia]. destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & R & _).
    discriminate (Retire.unique _ _ _ _ _ (proj1 (proj2 E)) R). }
  pose proof (proj1 (SqNextReplay.event _ _ _ _ _ L E)) as K.
  change (Npc.ty old i = fst (SqNextReplay.replay snapshots j (n mod 8) (n/8))) in K.
  rewrite (SqNextReplay.history _ _ _ _ (n mod 8) (n/8) P
    ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.div_lt_upper_bound;[lia|exact N])) in K.
  change (Npc.ty old i = ty old n) in K.
  change (control (Npc.ty old i) = true) in C. rewrite K in C.
  pose proof (pending _ _ _ _ _ P N J C O A) as W. change (waiting old n = true) in W.
  unfold waiting in W. pose proof (D I) as D0. change (RobIndex.phy_pending old n = 0) in D0. rewrite D0 in W. discriminate.
Qed.
End NpcDeepProtect.
