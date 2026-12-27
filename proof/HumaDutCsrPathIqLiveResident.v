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
Module CsrPathIqLiveResident.
Lemma prior init env s j n t b y u h p l:
 DutTrace.legal init env s j -> RobHistory.redirects env s j -> StateNextLocal.reserved (fst(s j)) n ->
 WbRobNonzero.allocated_lane s j n t b -> StateNextSource.selected env s b t y ->
 retired s u h -> writer env s u h p l -> (u<j)%nat -> younger p l y b.
Proof.
 intros L D [[N [W _]] _] T Y A M U.
 assert (G:RobRecover.resident (fst(s j)) n) by exact (conj N (proj1 (RobSurvivor.member _ _ N) W)).
 destruct (WbRobGeneration.source _ _ _ _ _ L
    (RobHistory.resident_source _ _ _ _ _ L ltac:(lia) D G)) as (v&m&V).
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ L V)) as X.
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ L X T) as [-> ->].
 pose proof (proj1 (proj1 V)) as K. pose proof (proj1 (proj2 V)) as I.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ Lt ltac:(lia) I) as (d&E&_).
 destruct (StqFastTypeQBDSample.held _ _ _ _ _ _ Lt (proj1 I) E) as (z&Sa&_).
 assert (y=z).
 { destruct Y as (J&_&H&_&F). destruct Sa as (J'&_&H'&_&F'&_).
   destruct (Nat.lt_trichotomy y z) as [O|[O|O]];[|lia|].
   - rewrite (proj2 (F z ltac:(lia))) in H'. discriminate.
   - rewrite (proj2 (F' y ltac:(lia))) in H. discriminate. }
 subst z. exact (CsrPathIqLiveOrder.prior _ _ _ _ _ _ _ _ _ _ _ _ _ L D A M U V Sa).
Qed.
End CsrPathIqLiveResident.
