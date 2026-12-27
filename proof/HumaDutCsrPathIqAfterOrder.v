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
From Huma Require Import HumaDutRobDoneCapacity HumaDutReclaim HumaDutCsrPathFreeClaim
 HumaDutCsrIrq HumaDutPriority HumaDutEdge HumaDutCsrPathIqLiveResident.
Module CsrPathIqAfterOrder.
Import StqFastTypeQRAge.
Lemma later init env s j n h:
 DutTrace.legal init env s (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
 DutTrace.signal (env (S j)) reset_n_id 1 1 ->
 retired s j h -> CsrPathFreeClaim.alloc (fst(s j)) h=true ->
 StateNextLocal.reserved (fst(s j)) n -> Z.of_nat h<StqFastTypeQRing.age (fst(s j)) n.
Proof.
 intros L R U [J I] E [[N [W P]] _].
 assert (G:RobRecover.resident (fst(s j)) n) by exact (conj N (proj1 (RobSurvivor.member _ _ N) W)).
 pose proof (DutEdge.previous _ _ _ _ L) as Lj.
 assert (V:RobCapacity.valid (fst(s j))) by (destruct j;[lia|exact (proj1 (RobCapacity.on_trace _ _ _ _ Lj))]).
 destruct (place _ _ V G) as [B K].
 destruct (Frame.at_edge _ _ _ _ Lj) as [d H].
 assert (A:Priority.event (env j) (env (S j)) (fst(s j)) h)
    by exact (conj U (conj R (proj2 (proj2 (RobSpan.spec _ _ H) h) I))).
 assert (Q:CsrIrq.taken (fst(s j))=false).
 { unfold CsrPathFreeClaim.alloc,Reclaim.enabled in E.
   apply andb_prop in E as [E _]. apply andb_prop in E as [E _]. apply andb_prop in E as [_ F].
   exact (proj1 (negb_true_iff _) F). }
 apply Z.nle_gt. intro Y. apply P.
 pose proof (proj2 (proj2 (proj2 (RobPhysical.event _ _ _ _ _ L A))) (Z.to_nat (StqFastTypeQRing.age (fst(s j)) n)) ltac:(lia)) as T.
 specialize (proj2 (proj2 T) Q) as X.
 change (RobPhysical.index (fst(s j)) (Z.to_nat (StqFastTypeQRing.age (fst(s j)) n))) with
    (StqFastTypeQRing.idx (fst(s j)) (Z.of_nat (Z.to_nat (StqFastTypeQRing.age (fst(s j)) n)))) in X.
 rewrite Z2Nat.id,K in X by lia. exact X.
Qed.
Lemma prior init env s j n t b y h p l:
 DutTrace.legal init env s (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
 DutTrace.signal (env (S j)) reset_n_id 1 1 ->
 RobHistory.redirects env s j -> StateNextLocal.reserved (fst(s j)) n ->
 WbRobNonzero.allocated_lane s j n t b -> StateNextSource.selected env s b t y ->
 retired s j h -> CsrPathFreeClaim.alloc (fst(s j)) h=true -> writer env s j h p l -> younger p l y b.
Proof.
 intros L0 R U D Res T Y A Al M.
 pose proof (DutEdge.previous _ _ _ _ L0) as L.
 pose proof (later _ _ _ _ _ _ L0 R U A Al Res) as Age.
 pose proof (proj2 (entry _ _ _ _ _ L A)) as B. cbv zeta in B.
 destruct (source_generation _ _ _ _ _ _ _ L D A M) as (x&r&Orig&Sample).
 pose proof Res as [[N [W _]] _].
 assert (G:RobRecover.resident (fst(s j)) n) by exact (conj N (proj1 (RobSurvivor.member _ _ N) W)).
 destruct (WbRobGeneration.source _ _ _ _ _ L
    (RobHistory.resident_source _ _ _ _ _ L (proj1 A) D G)) as (v&m&V).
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
 subst z.
 pose proof (NpcDeepTagOrder.ordered _ _ _ _ _ _ _ _ _ _ L Orig V ltac:(lia)) as O.
 exact (sample _ _ _ _ _ _ _ _ _ _ _ Lt (proj1 (proj2 Orig)) I O Sample Sa).
Qed.
End CsrPathIqAfterOrder.
