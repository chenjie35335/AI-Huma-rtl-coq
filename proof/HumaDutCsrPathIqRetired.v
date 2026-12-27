From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical.

From Huma Require Import HumaDutWbRobEnqueue HumaDutRobDoneEnqueue HumaDutRobDoneHistory.

From Huma Require Import HumaDutRobDoneDispatch.

From Huma Require Import HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeWait HumaDutRobDoneSpan
 HumaDutRobDoneCapacity.

From Huma Require Import HumaDutStqFastTypeQRing HumaDutStqFastTypeQRAge HumaDutStqFastTypeQBOrder
 HumaDutStqFastTypeQBBirth.
From Huma Require Import HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeQBPaidWindow
 HumaDutStqFastTypeQBKeep HumaDutStqFastTypeQRAge HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow
 HumaDutStqFastTypeQRing HumaDutStqFastTypeQBBirth.
From Huma Require Import HumaDutWbRobEnqueue.
From Huma Require Import HumaDutCsrPathIqExit HumaDutCsrPathIqSurvive HumaDutCsrPathIqOrdered
 HumaDutStqFastTypeQBNoKill HumaDutRobDoneDispatch.
Module CsrPathIqRetired.
Import StqFastTypeQBBirth StqFastTypeQBOrder StqFastTypeQRAge StqFastTypeQRing NpcDeepLifeWindow
 StqFastTypeQBPaidResident CsrPathIqOrdered.
Definition predecessor env (s:nat->IFF) k i a b :=
 exists j h,retired s j h /\ ((j<k)%nat /\ flag (fst(s j)) 89879=false \/ j=k /\ (h<i)%nat) /\
 branch env s j (RobPhysical.index (fst(s j)) h) a b.
Theorem before_front init env s k i a b u m:
 DutTrace.legal init env s k ->
 frontier s k i -> branch env s k (RobPhysical.index (fst(s k)) i) u m ->
 younger a b u m -> RobEnqueue.active (fst(s a)) b ->
 StqFastTypeQBNoKill.safe env s a u -> predecessor env s k i a b.
Proof.
 intros L A G Y V C. pose proof (proj1 (proj1 G)) as U.
 pose proof Y as Y0. unfold younger in Y0.
 set (n:=Z.to_nat (RobDispatch.index (fst(s a)) b)).
 assert (D:0<=RobDispatch.index (fst(s a)) b<128) by (unfold RobDispatch.index;apply Z.mod_pos_bound;lia).
 assert (N:(n<128)%nat) by (unfold n;lia).
 assert (T:WbRobEnqueue.targets (fst(s a)) n b) by (split;[exact V|unfold n;lia]).
 assert (Run:forall x,(a<=x<k)%nat -> NpcDeepLifeWindow.running env s x).
 { intros x X. destruct (Nat.lt_ge_cases x u) as [J|J].
   - destruct (C x ltac:(lia)) as (Power&Flush&_). exact (conj Power Flush).
   - destruct (proj1 (proj2 (proj1 G)) x ltac:(lia)) as (Power&Flush&_).
     exact (conj (StqFastTypeQBKeep.power _ Power) Flush). }
 assert (Hold:forall x,(a<x<k)%nat -> RobHistory.continuous env s a x n -> NpcDeepLifeWait.survives (fst(s x)) n).
 { intros x X G0. destruct (Nat.lt_ge_cases x u).
   - intros Flag. destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ x L ltac:(lia))) as [e Hx].
     pose proof (StqFastTypeQBPaidWindow.running _ _ Hx Flag) as Q0.
     rewrite (proj2 (proj2 (C x ltac:(lia)))) in Q0. discriminate.
   - exact (CsrPathIqSurvive.remains init env s k i u m n a b x L G Y ltac:(lia) (conj G0 T)). }
 destruct (CsrPathIqExit.path init env s a k b n L ltac:(lia) N T Run Hold)
  as [(j&J&h&E&Eq&F&B)|B].
 - exists j,h. split.
   + destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ j L (Nat.lt_le_incl _ _ (proj2 J)))) as [d H].
     split;[lia|exact (proj1 (proj2 (RobSpan.spec d _ H) h) E)].
   + split;[left;split;[lia|exact F]|rewrite Eq;exact B].
 - assert (W:branch env s k n a b) by exact (conj B T).
   pose proof (prior _ _ _ _ _ _ _ _ _ _ L W G Y) as X.
   pose proof (proj2 (entry_front _ _ _ _ _ L A)) as Z. cbv zeta in Z. rewrite Z in X.
   destruct k;[lia|]. pose proof (proj1 (RobCapacity.on_trace _ _ _ _ L)) as K.
   destruct (place _ _ K (current _ _ _ _ _ _ W)) as [R Q].
   exists (S k),(Z.to_nat (age (fst(s(S k))) n)). split.
   + destruct A. split;lia.
   + split;[right;split;lia|].
     change (RobPhysical.index (fst(s(S k))) (Z.to_nat (age (fst(s(S k))) n))) with
       (idx (fst(s(S k))) (Z.of_nat (Z.to_nat (age (fst(s(S k))) n)))).
     rewrite Z2Nat.id,Q by lia. exact W.
Qed.
Theorem before init env s k i a b u m:
 DutTrace.legal init env s k ->
 retired s k i -> branch env s k (RobPhysical.index (fst(s k)) i) u m ->
 younger a b u m -> RobEnqueue.active (fst(s a)) b ->
 StqFastTypeQBNoKill.safe env s a u -> predecessor env s k i a b.
Proof. intros. eapply (before_front init env s k i a b u m); eauto using arrived. Qed.
End CsrPathIqRetired.
