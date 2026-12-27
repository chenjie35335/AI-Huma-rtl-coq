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

From Huma Require Import HumaDutWbRobRetained HumaDutRobDoneHistory HumaDutRobDoneOffers
 HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQBDSample HumaDutStqFastTypeQBOrder
 HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeQRRepair HumaDutStqFastTypeQBLaneOrder
 HumaDutCsrPathIqOrdered HumaDutCsrPathIqPrefix HumaDutCsrPathIqRoll.
Import WbRobRetained StqFastTypeQBBirth StqFastTypeQBOrder StqFastTypeQBDSample CsrPathIqOrdered.
From Huma Require Import HumaDutCsrPathIqPairSource.
Module CsrPathIqPairAge.
Import CsrPathIqPairSource.
Lemma preceding init env s u n p l h tag q a b d t:
 DutTrace.legal init env s u -> RobHistory.redirects env s u -> hand env s u n p l h tag -> (p<=q<u)%nat ->
 flag (fst(s q)) 236994=true -> branch env s q (slot (fst(s q))) a b -> sampling env s a b d t ->
 (p<t \/ (p=t /\ l<=b))%nat.
Proof.
 intros L D [(v&r&Alloc&Sel&X&Y) _] U R B Sa.
 pose proof (proj1 (proj1 B)) as T. pose proof (proj1 (proj1 X)) as V.
 pose proof (prefix _ _ _ _ q L ltac:(lia)) as Lq. destruct (Frame.at_edge _ _ _ _ Lq) as [g H].
 assert (Z:(S v<q)%nat).
 { destruct (Nat.lt_ge_cases (S v) q);[lia|].
   pose proof (proj1 (proj2 X)) as I. destruct Y as (Ty&_&_&_&Hold&_).
   destruct (Nat.eq_dec q (S v)) as [->|].
   { pose proof (proj2 (proj1 (RobOffers.eligible _ _ H _ (proj1 I) (proj2 I)))). congruence. }
   pose proof (proj2 (CsrPathIqPrefix.before init env s p v l (prefix _ _ _ _ (S v) L ltac:(lia)) (proj1 I)
      (StqFastTypeQBLaneOrder.active_offer _ _ _ _ _ (prefix _ _ _ _ (S v) L ltac:(lia)) I)
      ltac:(lia) ltac:(intros;apply Hold;lia) q ltac:(lia))) as A. congruence. }
 destruct (proj1 (proj2 (proj1 X)) q ltac:(lia)) as (P&F&N).
 pose proof (StqFastTypeQRRepair.repair _ _ H R F) as G.
 pose proof (proj1 (proj2 (StqFastTypeQBBirth.physical _ _ H (D q ltac:(lia) P G)))) as Eq.
 assert (W:branch env s q n (S v) l)
   by exact (conj (truncate env s (S v) q u _ ltac:(lia) (proj1 X)) (proj2 X)).
 assert (Ord:younger (S v) l a b \/ (S v=a /\ l=b)).
 { destruct (Nat.lt_trichotomy (S v) a) as [O|[O|O]];[left;left;lia| |].
   - destruct (Nat.lt_trichotomy l b) as [A|[A|A]];[unfold younger;lia|right;auto|].
     pose proof (StqFastTypeQBPaidResident.prior _ _ _ _ _ _ _ _ _ _ Lq B W ltac:(unfold younger;lia)).
     pose proof (CsrPathIqRoll.below _ _ _ _ _ (prefix _ _ _ _ (S q) L ltac:(lia)) P F (proj1 G) N). lia.
   - pose proof (StqFastTypeQBPaidResident.prior _ _ _ _ _ _ _ _ _ _ Lq B W ltac:(left;lia)).
     pose proof (CsrPathIqRoll.below _ _ _ _ _ (prefix _ _ _ _ (S q) L ltac:(lia)) P F (proj1 G) N). lia. }
 destruct Ord as [Ord|[<- <-]].
 - pose proof (sample _ _ _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ a L ltac:(lia))
     (proj1 (proj2 X)) (proj1 (proj2 B)) Ord Y Sa) as Z0. unfold younger in Z0;lia.
 - destruct Y as (J1&_&P1&_&H1&_). destruct Sa as (J2&_&P2&_&H2&_).
   destruct (Nat.lt_trichotomy p t) as [Y|[Y|Y]];[lia|lia|].
   rewrite (proj2 (H2 p ltac:(lia))) in P1. discriminate.
Qed.
Lemma running init env s j n p m h tag:
 DutTrace.legal init env s j -> hand env s j n p m h tag ->
 forall q,(p<=q<j)%nat -> flag (fst(s q)) 89879=false.
Proof.
 intros L [(t&d&A&Sel&X&Y) _] q Q.
 pose proof (proj1 (proj1 X)) as T.
 destruct (Nat.lt_ge_cases q (S t));[|exact (proj1 (proj2 (proj1 (proj2 (proj1 X)) q ltac:(lia))))].
 pose proof (proj1 (proj2 X)) as I. destruct Y as (Ty&_&_&_&Hold&_).
 exact (proj1 (CsrPathIqPrefix.before init env s p t m (prefix _ _ _ _ (S t) L ltac:(lia)) (proj1 I)
      (StqFastTypeQBLaneOrder.active_offer _ _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia)) I)
      ltac:(lia) ltac:(intros;apply Hold;lia) q ltac:(lia))).
Qed.
End CsrPathIqPairAge.
