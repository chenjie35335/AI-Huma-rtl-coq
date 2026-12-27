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
Module WbRobExclusive.
Import WbRob WbRobEdge WbRobRetained WbRobCommit WbRobReply.
Definition routes := List.combine ArbIssue.lanes ArbExec.routes.
Definition exclusive (snapshots:nat->IFF) j k a r :=
  forall p l' r', (j <= p < k)%nat -> In (l',r') routes ->
    ArbResults.hit (fst (snapshots p)) a l' r' = true -> p=j /\ r'=r.
Lemma from_lane st a ls rs x :
  In x (ArbResults.outputs_of st a ls rs) ->
  exists l r, In (l,r) (List.combine ls rs) /\ ArbResults.hit st a l r = true /\ x=ArbInteger.result st r.
Proof.
  revert rs. induction ls as [|l ls IH];intros [|r rs];try contradiction.
  cbn [ArbResults.outputs_of List.combine].
  destruct (ArbResults.hit st a l r) eqn:H; intro J.
  - destruct J as [E|J];[exists l,r;split;[now left|auto]|].
    destruct (IH rs J) as (l' & r' & I & A). exists l',r'. split;[now right|exact A].
  - destruct (IH rs J) as (l' & r' & I & A). exists l',r'. split;[now right|exact A].
Qed.
Theorem on_trace start env snapshots j k i w l r a :
  DutTrace.legal start env snapshots (S k) -> (j<k)%nat ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  In (w,(l,r)) mapping ->
  let st := fst (snapshots j) in let n := Z.to_nat (rob_idx st w) in let retire := fst (snapshots k) in
  ArbResults.hit st a l r = true -> unallocated snapshots j k n -> RobPhysical.index retire i = n ->
  regtag st w = recorded_tag st n -> Prf.preg retire i <> 0 -> exclusive snapshots j k a r ->
  Prf.preg retire i = a /\ Z.testbit (Done.pending retire i) 0 = false /\
  source (fst (snapshots (S k))) i rd_data = ArbInteger.result st r.
Proof.
  intros L J E M st n retire Hit U D Match NZ Unique.
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  pose proof (prefix _ _ _ _ (S j) K J) as L0.
  rewrite <- (registered _ _ _ _ _ _ _ _ L0 M) in Hit.
  destruct (WbRobRetained.on_trace _ _ _ _ _ _ _ _ _ _ L J E M Hit U D)
    as (T & V & A & B & Tag).
  fold st n retire in T,V,A,B,Tag. rewrite Tag in NZ.
  pose proof (proj1 (RobPhysical.event _ _ _ _ _ L E)) as I.
  assert (N:(n<128)%nat).
  { rewrite <- D. exact (proj1 (RobPort.coordinates _ _ (proj1 (proj2 (RobPhysical.event _ _ _ _ _ L E))) I)). }
  destruct (WbRobHistory.tags _ _ _ j k n K ltac:(lia) N U NZ) as [Tags Active].
  assert (ANZ:a<>0).
  { rewrite <-T,Match. unfold retire in NZ. rewrite <- (Tags j ltac:(lia)) in NZ. exact NZ. }
  assert (R : forall p, (j<=p<=k)%nat -> flag (fst (snapshots p)) PhysicalGuard.running = true).
  { intros p H. destruct (Nat.eq_dec p k) as [->|Dk];[exact (running _ _ _ _ K (proj1 (proj2 E)))|apply Active;lia]. }
  assert (W:forall p, (j<=p<k)%nat -> Arb.write (fst (snapshots (S p))) a = None \/
     Arb.write (fst (snapshots (S p))) a = Some (ArbInteger.result st r)).
  { intros p Bp. apply (returns _ _ _ _ _ _ (prefix _ _ _ _ (S p) K ltac:(lia)) ANZ (R (S p) ltac:(lia))).
    intros x X. destruct (from_lane _ _ _ _ _ X) as (l' & r' & InR & H & ->).
    destruct (Unique p l' r' Bp InR H) as [-> ->]. reflexivity. }
  refine (WbRobValue.on_trace _ _ _ _ _ _ _ _ _ _ L J E M Hit U D Match _ _ _).
  - fold retire. now rewrite Tag.
  - apply compatible_write;[apply R;lia|].
    destruct (W j ltac:(lia)) as [NoneW|Y];[|exact Y].
    assert (Sel:existsb (Arb.hit (fst (snapshots (S j))) a) ports=true).
    { apply existsb_exists. exists (fst l). exact (conj (included _ _ _ M) Hit). }
    unfold Arb.write in NoneW. rewrite (R (S j) ltac:(lia)),Sel in NoneW. discriminate.
  - intros [|p] H;[lia|apply W;lia].
Qed.
End WbRobExclusive.
