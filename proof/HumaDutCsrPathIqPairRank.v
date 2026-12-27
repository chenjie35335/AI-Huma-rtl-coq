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
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutResetOffers.
From Huma Require Import HumaDutCsrPathFreeOffer.

From Huma Require Import HumaDutCsrPathFreeFire.

From Huma Require Import HumaDutCsrPathWawReady.

From Huma Require Import HumaDutStateNextReusedTag.

From Huma Require Import HumaDutCsrPathFreeFire HumaDutRobDoneTally.
From Huma Require Import HumaDutCsrPathIqRingRank HumaDutCsrPathFreeOffer HumaDutStateNextReusedTag.
From Huma Require Import HumaDutCsrPathIqPairSource HumaDutCsrPathIqRingFire HumaDutRobDoneOffers HumaDutRobDoneEnqueue HumaDutEdge HumaDutStateNextSource.
Module CsrPathIqPairRank.
Import CsrPathFreeOffer ResetOffers CsrPathFreeFire CsrPathIqRingRank RobTally CsrPathIqRingFire.
Lemma ready init env s t i p:
 DutTrace.legal init env s (S t) -> RobEnqueue.active (fst(s(S t))) i ->
 StateNextSource.selected env s i t p -> flag (fst(s p)) (id (lp (item i)))=true.
Proof.
 intros L [I A] W. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (proj1 (RobOffers.eligible _ _ H _ I A))) as D.
 clear H A d. induction t as [|t IH];destruct W as (T&P&R&X&Y);[lia|].
 pose proof (CsrPathFreeOffer.step _ _ _ _ _ L I D) as Z. cbv zeta in Z.
 pose proof (DutEdge.previous _ _ _ _ L) as G.
 destruct (Nat.eq_dec p (S t)) as [->|N].
 - rewrite R in Z. exact (proj2 Z).
 - rewrite (proj2 (Y (S t) ltac:(lia))) in Z.
   apply (IH G);[|exact Z]. split;[lia|]. refine (conj P (conj R (conj X _))).
   intros q J. apply Y;lia.
Qed.
Lemma consumed init env s j n p m h v :
 DutTrace.legal init env s j -> CsrPathIqPairSource.hand env s j n p m h v ->
 Z.of_nat h<pop (fst(s p)) /\ tally (used (fst(s p))) (S m)=Z.of_nat h+1.
Proof.
 intros L [(t&d0&W&D&_) [K [_ [X _]]]].
 pose proof (proj1 (proj1 W)) as T.
 pose proof (proj1 (proj2 W)) as Act. pose proof (proj1 Act) as M.
 pose proof (proj1 D) as B.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(lia))) as [d H].
 set (st:=fst(s p)) in *.
 pose proof (ready _ _ _ t m p (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) Act D) as R.
 fold st in R. pose proof (proj1 (proj2 (proj2 D))) as Q. clear D.
 destruct (CsrPathIqRingRank.rank _ _ H _ _ M K X) as [D E].
 assert (A:tally (used st) (S m)=Z.of_nat h+1).
 { rewrite (equal _ (ask st) (S m) ltac:(intros l L0;refine (gate _ _ l H ltac:(lia) _ Q);
     destruct (Nat.eq_dec l m) as [->|];[exact R|exact (CsrPathWawReady.earlier _ _ H m l M ltac:(lia) R)])).
   cbn [tally]. now rewrite D,E. }
 pose proof (StateNextReusedTag.mono (used st) (S m) 8 M). unfold pop. split;[lia|exact A].
Qed.
End CsrPathIqPairRank.
