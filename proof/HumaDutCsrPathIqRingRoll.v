From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutCsrPathIqVersionWriter
 HumaDutCsrPathIqSampled HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQBUnited HumaDutStateNextRetiredTag HumaDutExDivTrace.

From Huma Require Import HumaDutRobDonePhysical.

From Huma Require Import HumaDutRobDoneHistory.
From Huma Require Import HumaDutCsrPathIqVersionRestore.
From Huma Require Import HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQBBirth HumaDutCsrPathIqPrefix
 HumaDutStqFastTypeQBLaneOrder HumaDutCsrPathIqRollExit HumaDutCsrPathIqRollOrder
 HumaDutCsrPathIqRollGap HumaDutCsrPathIqCheckpoint.
Module CsrPathIqRingRoll.
Import CsrPathIqOrdered CsrPathIqVersionWriter StqFastTypeQBOrder StqFastTypeQBBirth.
Lemma survives init env s k i p m q:
 DutTrace.legal init env s k -> RobHistory.redirects env s k -> retired s k i ->
 writer env s k i p m -> (q<p)%nat -> StqFastTypeQBNoKill.safe env s (S q) p ->
 exists u, (q<u)%nat /\ StqFastTypeQBNoKill.safe env s (S q) u /\
 branch env s k (RobPhysical.index (fst(s k)) i) u m.
Proof.
 intros L D A W Q T.
 destruct (source_generation _ _ _ _ _ _ _ L D A W) as (t&d&G&P).
 pose proof (proj1 (proj1 G)) as U. pose proof (proj1 (proj2 G)) as V.
 pose proof P as (Z&H&J&_&F&_).
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 exists (S t). split;[lia|]. split;[|exact G].
 intros x K. destruct (Nat.lt_ge_cases x p).
 - apply T;lia.
 - split.
   + destruct (Nat.eq_dec x p) as [->|];[exact H|exact (proj1 (F x ltac:(lia)))].
   + exact (CsrPathIqPrefix.before init env s p t m Lt (proj1 V)
       (StqFastTypeQBLaneOrder.active_offer _ _ _ _ _ Lt V)
       ltac:(lia) ltac:(intros;apply F;lia) x ltac:(lia)).
Qed.

Theorem previous init env s k i t m u h p l q :
 DutTrace.legal init env s k -> RobHistory.redirects env s k ->
 StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 retired s k i -> writer env s k i t m ->
 younger u h k i -> retired s u h -> writer env s u h p l ->
 (p<=q<t)%nat -> StqFastTypeQBNoKill.safe env s (S q) t ->
 ExDivTrace.rst env q=true -> flag (fst(s q)) 89879=false -> flag (fst(s q)) 236994=true ->
 exists j r y b,(j<=k)%nat /\ retired s j r /\ writer env s j r y b /\
 (younger u h j r \/ (u=j /\ h=r)) /\ (p<=y<q)%nat /\ (p=y -> (l<=b)%nat) /\
 (b<8)%nat /\ CsrPathIqVersionRestore.saved env s q y (7-b)%nat.
Proof.
 intros L D N P A W O E M Q T R F X.
 pose proof (proj1 (CsrPathIqSampled.active _ _ _ _ _ _ _ L D A W)) as Pos.
 assert (U:(u<=k)%nat) by (unfold younger in O;lia).
 pose proof (proj1 (CsrPathIqSampled.active _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ u L U)
    ltac:(intros x Z;apply D;lia) E M)) as Pos0.
 pose proof (WbRobRetained.prefix _ _ _ _ (S q) L ltac:(lia)) as Lq.
 pose proof (DutEdge.previous _ _ _ _ Lq) as L0.
 pose proof (StateNextRetiredTag.run _ _ _ _ L0 R) as Pow.
 destruct (CsrPathIqCheckpoint.saved _ _ _ _ Lq ltac:(intros x a Z;apply N;lia)
   ltac:(intros x Z;apply P;lia) ltac:(lia) Pow X) as (a&b&d&y&Br&Sa&Save).
 destruct (survives _ _ _ _ _ _ _ q L D A W (proj2 Q) T) as (v&V&C&G).
 destruct (CsrPathIqRollExit.before _ _ _ _ _ _ _ _ _ _ L D A Br Pow F X V C G)
   as (j&r&E0&Case&B).
 assert (K:(j<=k)%nat) by lia.
 pose proof (CsrPathIqRollExit.paid init env s q a b j r k L K ltac:(lia) E0 Br X B) as J0.
 pose proof (WbRobRetained.prefix _ _ _ _ j L K) as Lj.
 pose proof (CsrPathIqRollOrder.sampled _ _ _ _ _ _ _ _ _ Lj B Sa) as Wr.
 assert (Ord:younger u h j r \/ (u=j /\ h=r)).
 { destruct (Nat.lt_trichotomy u j) as [Z|[Z|Z]];[left;left;lia| |].
   - destruct (Nat.le_gt_cases h r);[unfold younger;lia|].
     pose proof (CsrPathIqRollOrder.after init env s q a b j r u h p l (WbRobRetained.prefix _ _ _ _ u L U)
       ltac:(intros z T0;apply D;lia) J0 ltac:(unfold younger;lia) E0 E X Br B M). lia.
   - pose proof (CsrPathIqRollOrder.after init env s q a b j r u h p l (WbRobRetained.prefix _ _ _ _ u L U)
       ltac:(intros z T0;apply D;lia) J0 ltac:(unfold younger;lia) E0 E X Br B M). lia. }
 exists j,r,y,b. split;[exact K|]. split;[exact E0|]. split;[exact Wr|]. split;[exact Ord|].
 pose proof (proj1 (proj1 (proj2 Br))) as Ib. pose proof (proj1 Save) as Y.
 assert (Z:(p<y \/ (p=y /\ l<=b))%nat).
 { destruct Ord as [Ord|[-> ->]].
   - pose proof (CsrPathIqOrdered.earlier _ _ _ _ _ _ _ _ _ _ _ Lj ltac:(intros z T0;apply D;lia)
       Ord E E0 M Wr) as Z. unfold younger in Z. lia.
   - destruct (CsrPathIqRollGap.unique _ _ _ _ _ _ _ _ _ Lj M Wr);lia. }
 split;[lia|]. split;[lia|]. exact (conj Ib Save).
Qed.
End CsrPathIqRingRoll.
