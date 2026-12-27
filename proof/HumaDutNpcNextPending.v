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
Module NpcNextPending.
Import NpcNextPort NpcNextExpect NpcNextDispatch NpcNextOrigin.
Lemma range d st n : observed d st -> (n<128)%nat -> 0<=ty st n<32.
Proof.
  intros H N.
  assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
  assert (I:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
  pose proof (SqNextFields.read _ _ H _ _ 0 (SqNextEntries.start (n mod 8) (n/8)+15) 5 B I eq_refl) as A.
  unfold ty. rewrite <- A. exact (bitSlice_bounds 0 5 (SqNextEntries.entry st (n mod 8) (n/8))).
Qed.
(* When the current ROB generation has no BRU origin, a control-flow
   instruction must still be waiting on G1, unless a lower port wrote
   its diagnostic word. That exception is checked only after allocation. *)
Definition misses st n :=
  hit st true (Z.of_nat n) = false /\ hit st false (Z.of_nat n) = false.
Definition isolated snapshots j n :=
  forall m, (m<j)%nat -> WbRobRetained.unallocated snapshots m j n ->
  (forall p, (m<=p<j)%nat -> misses (fst (snapshots p)) n) ->
  lower (fst (snapshots m)) n = false.
Lemma pending start env snapshots j n :
  DutTrace.legal start env snapshots j -> (n<128)%nat -> (0<j)%nat ->
  control (ty (fst (snapshots j)) n) = true ->
  origin snapshots j n = None -> isolated snapshots j n ->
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
  assert (Low:lower st n=false).
  { apply (A j ltac:(lia)).
    - intros m M. replace m with j by lia. exact R.
    - intros m M. replace m with j by lia. exact (conj T F). }
  rewrite Low in O.
  assert (A':isolated snapshots j n).
  { intros m M U Y0. apply A;[lia| |].
    - intros p Q. destruct (Nat.eq_dec p j) as [->|Q'];[exact R|apply U;lia].
    - intros p Q. destruct (Nat.eq_dec p j) as [->|Q'];[exact (conj T F)|apply Y0;lia]. }
  pose proof (IH P N D C O A') as G.
  pose proof (NpcNextGates.quiet d st n H N F T Low) as S0.
  pose proof (WbRobCapture.outcome _ _ _ _ _ _ L (WbRobEdge.physical _ N)) as V.
  unfold waiting. rewrite V. change (fst (snapshots j)) with st. fold (SqNextUpdate.running st).
  fold (WbRobEdge.replaced st n). rewrite Z,R.
  exact (NpcNextCarry.carry _ _ H _ N G S0).
Qed.
Theorem present start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let n := RobPhysical.index old i in
  Priority.event (env j) (env (S j)) old i ->
  CsrIrq.taken old = false -> Npc.ctl old i = true ->
  isolated snapshots j n -> exists k l, origin snapshots j n = Some (k,l).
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
End NpcNextPending.
