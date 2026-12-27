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
From Huma Require Import HumaDutWbRob HumaDutWbRobEdge HumaDutRobDoneIndex
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutRobDoneCursor HumaDutRobDoneBase HumaDutPriority
 HumaDutSqNextFields HumaDutSqNextEntries.
From Huma Require Import HumaDutWbRobRetained HumaDutWbRobTagTrace.
From Huma Require Import HumaDutWbRobHistory HumaDutArbWriter HumaDutArbHistory.
From Huma Require Import HumaDutWbRobCommit HumaDutWbRobValue.
From Huma Require Import HumaDutWbRobReply.
From Huma Require Import HumaDutWbRobExclusive.
From Huma Require Import HumaDutWbRobOrigin HumaDutWbRobPacket HumaDutWbRobAlloc
 HumaDutMatchDispatch HumaDutMatchMux HumaDutMatchPath HumaDutMatchRoutes.
From Huma Require Import HumaDutWbRobOwner.
From Huma Require Import HumaDutWbRobLatest HumaDutWbRobSource HumaDutWbRobIngress HumaDutRobDoneBank
 HumaDutRobDoneEnqueue HumaDutRobDoneAllocation HumaDutRobDoneDispatch HumaDutRobDoneRetention.
From Huma Require Import HumaDutWbRobEnqueue HumaDutRobDoneProgress HumaDutRobDoneCapacity
 HumaDutRobDoneOccupancy.
From Huma Require Import HumaDutWbRobResident.
From Huma Require Import HumaDutWbRobOwned HumaDutRobDoneHistory HumaDutRobDoneRecovery.
From Huma Require Import HumaDutWbRobGeneration.
From Huma Require Import HumaDutWbRobFinal.
From Huma Require Import HumaDutWbRobNonzero HumaDutWbRobExpected HumaDutWbRobCapture
 HumaDutWbRobTransition HumaDutRobDoneIndex HumaDutCsrIrq.
From Huma Require Import HumaDutWbRobExecution HumaDutWbRobFall HumaDutWbRobLoadFire.
Module WbRobExplain.
Import WbRob WbRobEdge WbRobRetained WbRobOrigin WbRobPacket WbRobExclusive WbRobOwner WbRobLatest WbRobEnqueue WbRobOwned WbRobNonzero WbRobTransition WbRobExecution.
(* Restrict obligations to the cycle which actually removed G0. A simultaneous
   load is harmless when an integer port also claims this entry. *)
Definition route (snapshots:nat->IFF) t k m n y :=
  forall j, (S (S t)<=j<k)%nat -> clears snapshots j n ->
  let st := fst (snapshots j) in
  (WbRobLoadFire.claims st n -> WbRobFall.int_hit st n) /\
  forall w l r, In (w,(l,r)) mapping -> enabled st w = true -> rob_idx st w = Z.of_nat n ->
  allowed st w = true /\ writes st w = true /\ regtag st w = rename snapshots t m /\
  exclusive snapshots j k (regtag st w) r /\ ArbInteger.result st r = y.
Theorem completed start env snapshots k i t m y :
  DutTrace.legal start env snapshots (S k) ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  let retire := fst (snapshots k) in let n := RobPhysical.index retire i in
  CsrIrq.taken retire = false -> Prf.preg retire i <> 0 ->
  allocated_lane snapshots k n t m -> expects snapshots t m -> route snapshots t k m n y ->
  WbRobFinal.completed snapshots t k m n y.
Proof.
  intros L E retire n IRQ NZ A Exp P.
  destruct (WbRobExecution.once _ _ _ _ _ _ _ L E IRQ NZ A Exp) as (j & J & C & H & _).
  destruct (P j J C) as [Load V].
  assert (X:WbRobFall.int_hit (fst (snapshots j)) n) by (destruct H;auto).
  destruct X as (w & l & r & M & B & D).
  destruct (V _ _ _ M B D) as (R & W & T & U & Q).
  destruct (WbRobNonzero.allocated_tag _ _ _ _ _ L E NZ) as (u & a & _ & Unique & Tag & _).
  destruct (Unique _ _ A) as [-> ->].
  exists j,w,l,r. split;[exact J|]. split;[exact M|]. split.
  - unfold sent. now rewrite R,W,B.
  - split;[rewrite D,Nat2Z.id;reflexivity|]. split;[exact T|].
    split;[rewrite T, <- Tag;exact NZ|exact (conj U Q)].
Qed.
Definition contract (snapshots:nat->IFF) k i y :=
  let retire:=fst (snapshots k) in let n:=RobPhysical.index retire i in
  if Prf.preg retire i =? 0 then 0=y
  else CsrIrq.taken retire=false /\ forall t m, allocated_lane snapshots k n t m ->
    expects snapshots t m /\ route snapshots t k m n y.
Theorem value start env snapshots k i y :
  DutTrace.legal start env snapshots (S k) ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  contract snapshots k i y -> Bus.source (fst (snapshots (S k))) i rd_data = y.
Proof.
  intros L E P. apply (WbRobNonzero.value _ _ _ _ _ _ L E).
  unfold result,contract in *. cbv zeta in P |- *.
  destruct (Prf.preg _ _ =? 0) eqn:N;[exact P|].
  intros t m A. destruct P as [IRQ P]. destruct (P _ _ A) as [Exp R].
  exact (completed _ _ _ _ _ _ _ _ L E IRQ (proj1 (Z.eqb_neq _ _) N) A Exp R).
Qed.
End WbRobExplain.
