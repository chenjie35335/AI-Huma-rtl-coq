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
Module WbRobOwner.
Import WbRob WbRobEdge WbRobRetained WbRobOrigin WbRobPacket WbRobExclusive.
Definition allocated (snapshots:nat->IFF) t n :=
  replaced (fst (snapshots (S t))) n = true.
Theorem at_alloc start env snapshots t n :
  DutTrace.legal start env snapshots (S (S t)) -> (n<128)%nat ->
  allocated snapshots t n ->
  let st := fst (snapshots (S t)) in
  recorded_tag (fst (snapshots (S (S t)))) n =
    if flag st PhysicalGuard.running then
       match choice st n with Some r => tag (fst (snapshots t)) r | None => 0 end
    else 0.
Proof.
  intros L N A st. rewrite (WbRobAlloc.capture _ _ _ _ _ L N A).
  rewrite (incoming_tag _ _ _ _ _ (DutEdge.previous _ _ _ _ L) N). reflexivity.
Qed.
Theorem preserved start env snapshots t k n :
  DutTrace.legal start env snapshots k -> (n<128)%nat -> (S (S t)<=k)%nat ->
  allocated snapshots t n -> unallocated snapshots (S (S t)) k n ->
  recorded_tag (fst (snapshots k)) n <> 0 ->
  let st := fst (snapshots (S t)) in
  flag st PhysicalGuard.running = true /\
  exists r, choice st n = Some r /\ In r MatchDispatch.dispatch /\
    (forall p, (S (S t)<=p<=k)%nat -> recorded_tag (fst (snapshots p)) n = tag (fst (snapshots t)) r).
Proof.
  intros L N T A U NZ st.
  pose proof (proj1 (WbRobHistory.tags _ _ _ _ _ _ L T N U NZ)) as R.
  pose proof (at_alloc _ _ _ _ _ (prefix _ _ _ _ _ L T) N A) as Q.
  rewrite (R _ (conj (Nat.le_refl _) T)) in Q. fold st in Q.
  cbv zeta in Q.
  destruct (flag st PhysicalGuard.running);[split;[reflexivity|]|contradiction].
  destruct (choice st n) as [r|] eqn:E;[exists r|contradiction].
  split;[reflexivity|]. split.
  - pose proof (MatchMux.selected _ _ _ E) as C.
    destruct (proj1 (Forall_forall _ _) MatchRoutes.all _ (proj2 (bank _ N))) as [_ B].
    rewrite B in C. now apply in_rev.
  - intros p P. exact (eq_trans (R _ P) Q).
Qed.
End WbRobOwner.
