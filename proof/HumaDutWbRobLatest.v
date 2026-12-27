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
Module WbRobLatest.
Import WbRob WbRobEdge WbRobRetained WbRobOrigin WbRobPacket WbRobExclusive WbRobOwner.
Lemma reset start env snapshots :
  DutTrace.legal start env snapshots O ->
  flag (fst (snapshots O)) PhysicalGuard.running = false.
Proof.
  intro L. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [P _]]].
  destruct L as (m & ins & outs & rows & M & I & O1 & R & S & [_ T] & _).
  pose proof (proj2 (Retire.reset_path _ _ false H (eq_trans (P _ _ _ Retire.reset_row) T))) as F.
  unfold flag,word. rewrite F. reflexivity.
Qed.
Definition last (snapshots:nat->IFF) k n t :=
  (S (S t)<=k)%nat /\ allocated snapshots t n /\ unallocated snapshots (S (S t)) k n.
Lemma find start env snapshots k n :
  DutTrace.legal start env snapshots k -> (0<k)%nat -> (n<128)%nat ->
  recorded_tag (fst (snapshots k)) n <> 0 -> exists t, last snapshots k n t.
Proof.
  induction k as [|k IH];intros L K N NZ;[lia|].
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  destruct (replaced (fst (snapshots k)) n) eqn:E.
  - destruct k as [|t].
    + pose proof (WbRobAlloc.capture _ _ _ _ _ L N E) as Q.
      cbv zeta in Q. rewrite (reset _ _ _ P) in Q. contradiction.
    + exists t. split;[lia|]. split;[exact E|intros p B;lia].
  - pose proof (WbRobTag.capture _ _ _ _ _ L N E) as Q.
    cbv zeta in Q. destruct (flag (fst (snapshots k)) PhysicalGuard.running) eqn:B;[|contradiction].
    assert (D:(0<k)%nat).
    { destruct k;[rewrite (reset _ _ _ P) in B;discriminate|lia]. }
    rewrite Q in NZ. destruct (IH P D N NZ) as [t [T [A U]]].
    exists t. split;[lia|]. split;[exact A|]. intros p J.
    destruct (Nat.eq_dec p k) as [->|D0];[exact E|apply U;lia].
Qed.
Lemma unique snapshots k n t u :
  last snapshots k n t -> last snapshots k n u -> t=u.
Proof.
  intros [T [A U]] [B [C V]]. unfold allocated in A,C.
  destruct (Nat.lt_trichotomy t u) as [D|[D|D]];[rewrite (U (S u) ltac:(lia)) in C;discriminate|exact D|].
  rewrite (V (S t) ltac:(lia)) in A. discriminate.
Qed.
End WbRobLatest.
