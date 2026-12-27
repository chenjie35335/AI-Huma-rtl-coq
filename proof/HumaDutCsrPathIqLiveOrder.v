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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical HumaDutRobDoneHistory
 HumaDutRobDoneOffers HumaDutRobDoneSpan HumaDutRobDoneOccupancy HumaDutRobDoneRecovery HumaDutRobDoneEnqueue
 HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQBDSample HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQBPaidResident
 HumaDutStqFastTypeQRAge HumaDutStqFastTypeQRing HumaDutStqFastTypeQRRepair HumaDutStqFastTypeQBLaneOrder
 HumaDutWbRobGeneration HumaDutNpcDeepTagOrder HumaDutCsrPathIqOrdered HumaDutCsrPathIqVersionWriter
 HumaDutCsrPathIqPrefix HumaDutCsrPathIqRoll HumaDutNpcDeepTagUnited.
Import WbRobRetained StqFastTypeQBBirth StqFastTypeQBOrder StqFastTypeQBDSample CsrPathIqVersionWriter
 CsrPathIqOrdered.
Module CsrPathIqLiveOrder.
Lemma prior init env s u h p l j n a b d t:
 DutTrace.legal init env s j -> RobHistory.redirects env s j -> retired s u h ->
 writer env s u h p l -> (u<j)%nat -> branch env s j n a b -> sampling env s a b d t ->
 younger p l t b.
Proof.
 intros L D E M U B Sa.
 pose proof (prefix _ _ _ _ u L ltac:(lia)) as Lu.
 destruct (source_generation _ _ _ _ _ _ _ Lu ltac:(intros v K;apply D;lia) E M) as (v&r&X&Y).
 pose proof (proj1 (proj1 B)) as T.
 refine (sample _ _ _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ a L ltac:(lia))
    (proj1 (proj2 X)) (proj1 (proj2 B)) _ Y Sa).
 destruct (Nat.lt_ge_cases a u) as [V|V];[|left;pose proof (proj1 (proj1 X));lia].
 pose proof (truncate env s a u j _ ltac:(lia) (proj1 B)) as Q.
 destruct (proj1 (proj2 (proj1 B)) u ltac:(lia)) as (P&F&R).
 destruct (StqFastTypeQRAge.advance _ _ _ _ _ (prefix _ _ _ _ (S u) L ltac:(lia)) P F R) as (_&K&N).
 pose proof (proj2 E). unfold RobOccupancy.used in K.
 pose proof (proj2 (entry _ _ _ _ _ Lu E)) as EH.
 exact (NpcDeepTagOrder.ordered _ _ _ _ _ _ _ _ _ _ Lu X (conj Q (proj2 B)) ltac:(lia)).
Qed.
Lemma preceding init env s u h p l q a b d t:
 DutTrace.legal init env s u -> RobHistory.redirects env s u -> retired s u h ->
 writer env s u h p l -> (p<=q<=u)%nat ->
 flag (fst(s q)) 236994=true -> branch env s q (slot (fst(s q))) a b -> sampling env s a b d t ->
 (p<t \/ (p=t /\ l<=b))%nat.
Proof.
 intros L D E M U R B Sa.
 destruct (source_generation _ _ _ _ _ _ _ L D E M) as (v&r&X&Y).
 pose proof (proj1 (proj1 B)) as T. pose proof (proj1 (proj1 X)) as V.
 pose proof (prefix _ _ _ _ q L ltac:(lia)) as Lq. destruct (Frame.at_edge _ _ _ _ Lq) as [g H].
 assert (J:(q<u)%nat).
 { destruct (Nat.eq_dec q u) as [->|];[|lia].
   pose proof (StqFastTypeQRRepair.suspended _ _ H R). unfold RobOccupancy.used in *. destruct E;lia. }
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
 assert (W:branch env s q (RobPhysical.index (fst(s u)) h) (S v) l)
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
End CsrPathIqLiveOrder.
