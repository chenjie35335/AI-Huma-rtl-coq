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
From Huma Require Import HumaDutWbRobOrdinary.
From Huma Require Import HumaDutWbRobFlow.
Module WbRobConcurrent.
Import WbRob WbRobEdge WbRobRetained WbRobOrigin WbRobPacket WbRobExclusive WbRobOwner WbRobLatest WbRobEnqueue WbRobOwned WbRobNonzero WbRobTransition WbRobExecution WbRobFlow.
Definition route (snapshots:nat->IFF) t k m n y :=
  forall j, (S (S t)<=j<k)%nat -> clears snapshots j n ->
  let st := fst (snapshots j) in
  (WbRobLoadFire.claims st n -> WbRobFall.int_hit st n) /\
  (forall p, (j<=p<k)%nat -> ownership (fst (snapshots p)) n (rename snapshots t m)) /\
  forall w l r, In (w,(l,r)) mapping -> enabled st w = true -> rob_idx st w = Z.of_nat n ->
  allowed st w=true /\ writes st w=true /\ regtag st w=rename snapshots t m /\
  ArbInteger.result st r=y.
Theorem commit start env snapshots k i t m y :
  DutTrace.legal start env snapshots (S k) ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  let retire := fst (snapshots k) in let n := RobPhysical.index retire i in
  CsrIrq.taken retire = false -> Prf.preg retire i <> 0 ->
  allocated_lane snapshots k n t m -> expects snapshots t m -> route snapshots t k m n y ->
  Bus.source (fst (snapshots (S k))) i rd_data = y.
Proof.
  intros L E retire n IRQ NZ A Exp P.
  destruct (WbRobExecution.once _ _ _ _ _ _ _ L E IRQ NZ A Exp) as (j & J & C & H & _).
  destruct (P j J C) as [Load [Bound V]].
  assert (X:WbRobFall.int_hit (fst (snapshots j)) n) by (destruct H;auto).
  destruct X as (w & l & r & M & B & D).
  destruct (V _ _ _ M B D) as (R & W & T & Q).
  destruct (WbRobNonzero.allocated_tag _ _ _ _ _ L E NZ) as (u & a & _ & Unique & Tag & Keep).
  destruct (Unique _ _ A) as [-> ->]. fold retire n in Keep,Tag.
  set (z:=rename snapshots t m) in *.
  assert (ANZ:z<>0) by (rewrite <- Tag;exact NZ).
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  pose proof (prefix _ _ _ _ (S j) K (proj2 J)) as L0.
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L0)) as [d G].
  assert (Hit:Arb.hit (fst (snapshots (S j))) z (fst l)=true).
  { rewrite (WbRobReply.registered _ _ _ _ _ _ _ _ L0 M),(WbRobPacket.route d _ _ _ _ _ G M).
    unfold sent. rewrite R,B,W,T,Z.eqb_refl. reflexivity. }
  destruct (proj1 A) as [Time [_ U]].
  assert (Work:unallocated snapshots j k n) by (intros p Z;apply U;lia).
  assert (N:(n<128)%nat).
  { destruct (RobPhysical.event _ _ _ _ _ L E) as (I & Cur & _).
    exact (proj1 (RobPort.coordinates _ _ Cur I)). }
  assert (Run:forall p, (j<=p<=k)%nat -> flag (fst (snapshots p)) PhysicalGuard.running=true).
  { intros p Bp. destruct (Nat.eq_dec p k) as [->|Not];[exact (WbRobCommit.running _ _ _ _ K (proj1 (proj2 E)))|].
    apply (proj2 (WbRobHistory.tags _ _ _ j k n K ltac:(lia) N Work ltac:(rewrite (Keep k ltac:(lia));exact ANZ)));lia. }
  assert (All:forall p, (j<=p<k)%nat -> Arb.write (fst (snapshots (S p))) z=None \/
    Arb.write (fst (snapshots (S p))) z=Some y).
  { intros p Bp. apply (WbRobReply.returns _ _ _ _ _ _ (prefix _ _ _ _ (S p) K ltac:(lia)) ANZ (Run (S p) ltac:(lia))).
    destruct (Nat.eq_dec p j) as [->|Diff].
    - apply (results _ _ _ _ _ G (Bound j ltac:(lia))).
      intros w' l' r' M' F' D'. exact (proj2 (proj2 (proj2 (V _ _ _ M' F' D')))).
    - rewrite (later _ _ _ _ _ _ _ K N Work C Bound p ltac:(lia)). contradiction. }
  assert (Dest:n=Z.to_nat (rob_idx (fst (snapshots j)) w)) by now rewrite D,Nat2Z.id.
  assert (Match: regtag (fst (snapshots j)) w = recorded_tag (fst (snapshots j)) n) by (rewrite T,Keep;[reflexivity|lia]).
  rewrite Dest in Work,Match.
  rewrite <- Q.
  refine (proj2 (proj2 (WbRobValue.on_trace _ _ _ _ _ _ _ _ _ _ L (proj2 J) E M Hit Work Dest Match NZ _ _))).
  - rewrite Q. apply WbRobReply.compatible_write;[apply Run;lia|].
    destruct (All j ltac:(lia)) as [Z|Z];[|exact Z].
    assert (Sele:existsb (Arb.hit (fst (snapshots (S j))) z) ports=true).
    { apply existsb_exists. exists (fst l). exact (conj (WbRobCommit.included _ _ _ M) Hit). }
    unfold Arb.write in Z. rewrite (Run (S j) ltac:(lia)),Sele in Z. discriminate.
  - rewrite Q. intros [|p] H';[lia|apply All;lia].
Qed.
End WbRobConcurrent.
