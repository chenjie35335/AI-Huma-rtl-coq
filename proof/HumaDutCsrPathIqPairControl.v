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
 HumaDutRobDoneSpan HumaDutRobDoneOccupancy HumaDutRobDoneRecovery HumaDutRobDoneEnqueue
 HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQBDSample HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQBPaidResident
 HumaDutStqFastTypeQRAge HumaDutStqFastTypeQRing HumaDutStqFastTypeQRRepair HumaDutStqFastTypeQBLaneOrder
 HumaDutWbRobGeneration HumaDutNpcDeepTagOrder HumaDutCsrPathIqOrdered HumaDutCsrPathIqVersionWriter
 HumaDutCsrPathIqPrefix HumaDutCsrPathIqRoll HumaDutNpcDeepTagUnited.
Import WbRobRetained StqFastTypeQBBirth StqFastTypeQBOrder StqFastTypeQBDSample CsrPathIqVersionWriter
 CsrPathIqOrdered.
From Huma Require Import HumaDutRobDoneSurvivor HumaDutStateNextLocal HumaDutStateNextSource
 HumaDutWbRobNonzero HumaDutCsrPathCompletion HumaDutStqFastTypeQBOrigin HumaDutCsrPathIqLiveOrder.
From Huma Require Import HumaDutStateNextWindow HumaDutStateNextFree HumaDutWbRobOrdinary HumaDutEdge
 HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited HumaDutStateNextPoolHistory HumaDutStateNextInput
 HumaDutStateNextArray HumaDutStateNextDepth HumaDutStateNextMux HumaDutStqWrite HumaDutWbRobEnqueue
 HumaDutWbRobOwned HumaDutStateNextOwner HumaDutCsrPathIqMoveIdle HumaDutExDivTrace.
Import StateNextWindow.
From Huma Require Import HumaDutCsrPathIqPairUnique HumaDutCsrPathIqPairSource HumaDutCsrPathPendingControl
 HumaDutCsrPathPendingOwner HumaDutCsrPathClassHistory HumaDutWbRobTransition HumaDutRobFlags HumaDutPriority
 HumaDutCsrPathGroupDone HumaDutWbRob HumaDutWbRobExclusive HumaDutBus.
From Huma Require Import HumaDutCsrPathIqPairMemory.
From Huma Require Import HumaDutCsrPathIqLoadMatch.
Module CsrPathIqPairControl.
Import CsrPathPendingOwner.
Definition controls (env:nat->State) s k (n:nat) := StqFastTypeQPlain.no_atomic s k.
Lemma unique init env s k n t m p:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k ->
 WbRobGeneration.origin env s k n t m -> WbRobOrdinary.ordinary s t m ->
 (S(S t)<=p<k)%nat -> recorded_tag (fst(s p)) n<>0 -> CsrPathPendingOwner.unique (fst(s p)) n.
Proof.
 intros L N O F P X. pose proof (proj1 (proj2 (proj1 O)) p ltac:(lia)) as [R _].
 assert (Ru:ExDivTrace.rst env p=true).
 { unfold ExDivTrace.rst,flag,Bus.word. rewrite (proj2 R). reflexivity. }
 refine (CsrPathIqPairUnique.unique init env s k p n L N ltac:(lia) Ru _).
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as Lp.
 assert (B:WbRobGeneration.origin env s p n t m)
   by exact (conj (truncate env s (S t) p k n ltac:(lia) (proj1 O)) (proj2 O)).
 split;[exact (StqFastTypeQBPaidResident.current _ _ _ _ _ _ B)|]. split;[exact X|]. right.
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ Lp B)) as T.
 intros a b Y. destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ Lp Y T) as [-> ->]. exact F.
Qed.
Theorem exclusive init env s k i t m j w l r a :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let n:=RobPhysical.index old i in
 Priority.event (env k) (env (S k)) old i -> RobFlags.kind old i=7 ->
 WbRobGeneration.origin env s k n t m -> (S(S t)<=j<k)%nat -> WbRobTransition.clears s j n ->
 CsrPathGroupDone.owns (fst(s j)) n ->
 (CsrPathPendingControl.controls env s k n \/ controls env s k n) ->
 In (w,(l,r)) WbRob.mapping -> id (WbRob.completion w)=57471 ->
 a<>0 -> (forall p,(S(S t)<=p<=k)%nat -> recorded_tag (fst(s p)) n=a) ->
 WbRobExclusive.exclusive s j k a r.
Proof.
 intros L old n E K O J C G U I M NZ T.
 refine (CsrPathPendingControl.exclusive _ _ _ _ _ _ _ _ _ _ _ _ L E K O J C G _ I M NZ T).
 destruct U as [U|N];[exact (U t m O j J C)|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj2 (CsrPathClassHistory.decoded _ _ _ _ _ L E K) t m
     (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ P O))) as F.
 assert (All:forall p,(S(S t)<=p<k)%nat -> CsrPathPendingOwner.unique (fst(s p)) n).
 { intros p Y. exact (unique _ _ _ _ _ _ _ p P N O F Y ltac:(rewrite T by lia;assumption)). }
 split.
 - exact (conj (conj (CsrPathIqLoadMatch.issue _ _ _ _ _ P N (proj2 J)) (All _ J)) (CsrPathIqPairMemory.integer_only _ _ _ _ _ _ _ _ L E K O J N)).
 - intros p Y S0. exact (conj (CsrPathIqLoadMatch.issue _ _ _ _ _ P N (proj2 Y)) (All p ltac:(lia))).
Qed.
End CsrPathIqPairControl.
