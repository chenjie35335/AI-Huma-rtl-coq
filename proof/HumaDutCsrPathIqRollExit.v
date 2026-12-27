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

From Huma Require Import HumaDutRobDoneHistory.

From Huma Require Import HumaDutRobDoneOccupancy HumaDutRobDoneSpan HumaDutRobDoneCapacity.

From Huma Require Import HumaDutStqFastTypeQRing HumaDutStqFastTypeQRAge HumaDutStqFastTypeQBOrder
 HumaDutStqFastTypeQBBirth.
From Huma Require Import HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeQRRepair
 HumaDutStqFastTypeQRAge HumaDutStqFastTypeQRing HumaDutStqFastTypeQBBirth.

From Huma Require Import HumaDutCsrPathIqExit HumaDutCsrPathIqOrdered HumaDutStqFastTypeQBNoKill.
From Huma Require Import HumaDutCsrPathIqRetired.
From Huma Require Import HumaDutCsrPathIqRoll.
Module CsrPathIqRollExit.
Import StqFastTypeQBBirth StqFastTypeQBOrder StqFastTypeQRAge StqFastTypeQRing
 StqFastTypeQBPaidResident CsrPathIqOrdered WbRobRetained.
Theorem before_front init env s a b q k i u m:
 DutTrace.legal init env s k -> RobHistory.redirects env s k -> frontier s k i ->
 branch env s q (slot (fst(s q))) a b ->
 DutTrace.signal (env q) reset_n_id 1 1 -> flag (fst(s q)) 89879=false -> flag (fst(s q)) 236994=true ->
 (q<u)%nat -> StqFastTypeQBNoKill.safe env s (S q) u ->
 branch env s k (RobPhysical.index (fst(s k)) i) u m ->
 CsrPathIqRetired.predecessor env s k i a b.
Proof.
 intros L D A Br Pow Clear Repair Bound C G.
 destruct (CsrPathIqRoll.remains _ _ _ _ _ _ _ i _ _ L D Br Pow Clear Repair Bound C G) as [Run Hold].
 set (n:=slot (fst(s q))) in *.
 pose proof (proj1 (current _ _ _ _ _ _ Br)) as N.
 pose proof (proj2 Br) as T. pose proof (proj1 (proj1 Br)) as Age. pose proof (proj1 (proj1 G)) as U.
 assert (Y:younger a b u m) by (left;lia).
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
Theorem before init env s a b q k i u m:
 DutTrace.legal init env s k -> RobHistory.redirects env s k -> retired s k i ->
 branch env s q (slot (fst(s q))) a b ->
 DutTrace.signal (env q) reset_n_id 1 1 -> flag (fst(s q)) 89879=false -> flag (fst(s q)) 236994=true ->
 (q<u)%nat -> StqFastTypeQBNoKill.safe env s (S q) u ->
 branch env s k (RobPhysical.index (fst(s k)) i) u m ->
 CsrPathIqRetired.predecessor env s k i a b.
Proof. intros. eapply (before_front init env s a b q k i u m); eauto using arrived. Qed.

Lemma paid init env s q a b j h k:
 DutTrace.legal init env s k -> (j<=k)%nat -> (q<=k)%nat -> retired s j h ->
 branch env s q (slot (fst(s q))) a b -> flag (fst(s q)) 236994=true ->
 branch env s j (RobPhysical.index (fst(s j)) h) a b -> (q<j)%nat.
Proof.
 intros L0 Le Q A B F X. pose proof (prefix _ _ _ _ j L0 Le) as L.
 pose proof (proj2 (entry _ _ _ _ _ L A)) as E. cbv zeta in E.
 pose proof (proj1 (proj1 X)) as Time. destruct A as [J H].
 destruct (Nat.lt_trichotomy j q) as [Y|[->|Y]];[| |lia].
 - exfalso. pose proof (proj2 (proj2 B)) as V.
   rewrite (proj2 (proj2 X)) in V. apply Nat2Z.inj in V.
   destruct (proj1 (proj2 (proj1 B)) j ltac:(lia)) as (P&G&R).
   destruct (StqFastTypeQRAge.advance _ _ _ _ _ (prefix _ _ _ _ (S j) L0 ltac:(lia)) P G R) as [_ [Z K]].
   rewrite <-V in K,Z. rewrite E in Z. unfold RobOccupancy.used in *. lia.
 - destruct (Frame.at_edge _ _ _ _ L) as [d O].
   pose proof (StqFastTypeQRRepair.suspended _ _ O F). unfold RobOccupancy.used in *. lia.
Qed.
End CsrPathIqRollExit.
