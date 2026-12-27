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
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical.

From Huma Require Import HumaDutRobDoneHistory.

From Huma Require Import HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeWait HumaDutRobDoneRecovery
 HumaDutRobDoneCapacity.

From Huma Require Import HumaDutStqFastTypeQRing HumaDutStqFastTypeQRAge HumaDutStqFastTypeQBBirth.
From Huma Require Import HumaDutStqFastTypeQBPaidWindow HumaDutStqFastTypeQBKeep
 HumaDutStqFastTypeQRShift HumaDutStqFastTypeQRRepair HumaDutStqFastTypeQRAge HumaDutNpcDeepLifeWait
 HumaDutNpcDeepLifeWindow HumaDutStqFastTypeQRing HumaDutStqFastTypeQBBirth.

From Huma Require Import HumaDutCsrPathIqSurvive HumaDutStqFastTypeQBNoKill.

Module CsrPathIqRoll.
Import StqFastTypeQBBirth StqFastTypeQRAge StqFastTypeQRing NpcDeepLifeWindow WbRobRetained.
Lemma below init env s x n:
 DutTrace.legal init env s (S x) -> DutTrace.signal (env x) reset_n_id 1 1 ->
 let st:=fst(s x) in flag st 89879=false -> flag st 57664=true -> RobRecover.resident (fst(s(S x))) n ->
 age st n <= RobRecover.offset st.
Proof.
 intros L P st F G X.
 destruct (StqFastTypeQRAge.advance _ _ _ _ _ L P F X) as [_ [E _]].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 rewrite (RobRecover.suspended _ _ H G) in E.
 pose proof (proj1 (place _ _ (proj1 (RobCapacity.on_trace _ _ _ _ L)) X)) as A.
 destruct (NpcDeepLifeWindow.next _ _ _ _ L (conj (StqFastTypeQBKeep.power _ P) F)) as (_&_&_&D).
 fold st in D,E. rewrite G in D. lia.
Qed.
Lemma holds init env s x n:
 DutTrace.legal init env s x -> DutTrace.signal (env x) reset_n_id 1 1 ->
 age (fst(s x)) n<=RobRecover.offset (fst(s x)) -> NpcDeepLifeWait.survives (fst(s x)) n.
Proof.
 intros L P Y G r R T.
 pose proof (proj1 (StqFastTypeQRShift.valid _ _ _ _ L P)) as Z.
 assert (I:idx (fst(s x)) r=n) by (unfold idx;rewrite T;lia).
 rewrite <-I,relative in Y;unfold RobCapacity.valid in Z;lia.
Qed.
Lemma remains init env s a b q k i u m:
 DutTrace.legal init env s k -> RobHistory.redirects env s k ->
 branch env s q (slot (fst(s q))) a b ->
 DutTrace.signal (env q) reset_n_id 1 1 -> flag (fst(s q)) 89879=false -> flag (fst(s q)) 236994=true ->
 (q<u)%nat -> StqFastTypeQBNoKill.safe env s (S q) u ->
 branch env s k (RobPhysical.index (fst(s k)) i) u m ->
 let n:=slot (fst(s q)) in
 (forall x,(a<=x<k)%nat -> running env s x) /\
 (forall x,(a<x<k)%nat -> RobHistory.continuous env s a x n -> NpcDeepLifeWait.survives (fst(s x)) n).
Proof.
 intros L D B P F R Q C G n.
 pose proof B as [[A [X _]] _]. pose proof G as [[U [Z _]] _].
 split.
 - intros x T. destruct (Nat.lt_trichotomy x q) as [J|[->|J]].
   + destruct (X x ltac:(lia)) as (M&Hf&_). exact (conj (StqFastTypeQBKeep.power _ M) Hf).
   + exact (conj (StqFastTypeQBKeep.power _ P) F).
   + destruct (Nat.lt_ge_cases x u).
     * destruct (C x ltac:(lia)) as (M&Hf&_). exact (conj M Hf).
     * destruct (Z x ltac:(lia)) as (M&Hf&_). exact (conj (StqFastTypeQBKeep.power _ M) Hf).
 - intros x T U0. pose proof (prefix _ _ _ _ x L ltac:(lia)) as J.
   destruct (Frame.at_edge _ _ _ _ J) as [d H].
   destruct (Nat.lt_trichotomy x q) as [Y|[E|Y]].
   + destruct (X x ltac:(lia)) as (M&Fl&V).
     intro W. exact (holds init env s x n J M
       (below init env s x n (prefix _ _ _ _ (S x) L ltac:(lia)) M Fl W V) W).
   + subst x. pose proof (StqFastTypeQRRepair.repair _ _ H R F) as W.
     apply (holds init env s q n J P).
     unfold n. rewrite (proj1 (proj2 (StqFastTypeQBBirth.physical _ _ H (D q ltac:(lia) P W)))). lia.
   + destruct (Nat.lt_ge_cases x u).
     * intro W. pose proof (StqFastTypeQBPaidWindow.running _ _ H W) as Z0.
       rewrite (proj2 (proj2 (C x ltac:(lia)))) in Z0. discriminate.
     * exact (CsrPathIqSurvive.remains init env s k i u m n a b x L G
        ltac:(left;lia) ltac:(lia) (conj U0 (proj2 B))).
Qed.
End CsrPathIqRoll.
