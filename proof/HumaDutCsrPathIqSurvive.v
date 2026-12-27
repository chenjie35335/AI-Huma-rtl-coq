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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutRobDonePhysical.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeWait HumaDutRobDoneCapacity.

From Huma Require Import HumaDutStqFastTypeQRing HumaDutStqFastTypeQRAge HumaDutStqFastTypeQBOrder
 HumaDutStqFastTypeQBBirth.
From Huma Require Import HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeQBPaidWindow
 HumaDutStqFastTypeQBKeep HumaDutStqFastTypeQRShift HumaDutStqFastTypeQRRepair
 HumaDutStqFastTypeQRAge HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow HumaDutRobDoneOffers
 HumaDutStqFastTypeQRing HumaDutStqFastTypeQBBirth.
Module CsrPathIqSurvive.
Import StqFastTypeQBBirth StqFastTypeQBOrder StqFastTypeQRing StqFastTypeQRAge NpcDeepLifeWindow
 StqFastTypeQBPaidResident.
Lemma remains start env s j i u m n a b x :
 DutTrace.legal start env s j -> branch env s j (RobPhysical.index (fst (s j)) i) u m ->
 younger a b u m -> (u<=x<j)%nat -> branch env s x n a b ->
 NpcDeepLifeWait.survives (fst (s x)) n.
Proof.
 intros L G Y X B F r R T.
 destruct G as [C H].
 destruct (proj1 (proj2 C) x X) as [P [V A]].
 pose proof (MatchPath.earlier _ _ _ _ (S x) L ltac:(lia)) as K.
 pose proof (DutEdge.previous _ _ _ _ K) as J.
 destruct (Frame.at_edge _ _ _ _ J) as [d O]. pose proof (StqFastTypeQBPaidWindow.running d _ O F) as M.
 assert (U:(u<x)%nat).
 { destruct (Nat.eq_dec u x) as [->|E];[|lia].
   pose proof (proj2 (proj1 (RobOffers.eligible _ _ O _ (proj1 (proj1 H)) (proj2 (proj1 H))))) as Q.
   congruence. }
 pose proof (proj1 (StqFastTypeQRShift.valid _ _ _ _ J P)) as Z.
 assert (W:branch env s x (RobPhysical.index (fst (s j)) i) u m).
 { split;[|exact H]. destruct C as [_ [C D]]. split;[lia|split;intros z Q;[apply C|apply D];lia]. }
 pose proof (prior _ _ _ _ _ _ _ _ _ _ J B W Y) as D.
 assert (N:age (fst (s x)) n=r).
 { assert (I:idx (fst (s x)) r=n) by (unfold idx;rewrite T;lia). rewrite <-I,relative;unfold RobCapacity.valid in Z;lia. }
 destruct (StqFastTypeQRAge.advance _ _ _ _ _ K P V A) as [_ [E _]].
 rewrite (StqFastTypeQRRepair.suspended _ _ O M) in E.
 pose proof (proj1 (place _ _ (proj1 (RobCapacity.on_trace _ _ _ _ K)) A)) as A0.
 destruct (NpcDeepLifeWindow.next _ _ _ _ K (conj (StqFastTypeQBKeep.power _ P) V)) as (_&_&_&J0).
 rewrite F in J0. lia.
Qed.
End CsrPathIqSurvive.
