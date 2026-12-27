From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutLoadCore HumaDutGuard HumaDutPipelineLoadPfEdge HumaDutPipelineLoadPfFold HumaDutRobFlags HumaDutSqNextFields HumaDutRobDoneCursor HumaDutRobDonePort HumaDutSqNextEntries HumaDutWbRobRest HumaDutDest HumaDutExLoadTimeline HumaDutWbRobEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcDeepLifeWait HumaDutFrontRetired HumaDutNpcDeepTagUnited HumaDutWbRobGeneration HumaDutWbRobLoadExpect HumaDutCsrPathCompletion HumaDutStqFastTypeReplay HumaDutStqFastTypeNormal HumaDutStqFastTypeEval HumaDutStqFastTypeLink HumaDutLdOwnerOrigin HumaDutWbRobEnqueue HumaDutMatchDispatch HumaDutCapture HumaDutRobDoneHistory HumaDutWbRobTransition.
From Huma Require Import HumaDutPipelineLoadPfDemand HumaDutPipelineLoadPfExclusive HumaDutPipelineLoadPfClear HumaDutPipelineLoadPfClaim HumaDutNpcDeepLdIqSc HumaDutNpcDeepPartSource HumaDutWbRobCommit.
From Huma Require Import HumaDutPipelineLoadHeld HumaDutPrf HumaDutPipelineWriteConflict
 HumaDutStateNextProducer HumaDutExLoadReplay HumaDutWbRobEdge HumaDutWbRobTransition.
From Huma Require Import HumaDutLoadCore HumaDutRobDoneRecovery.
From Huma Require Import HumaDutPipelineLoadReplay HumaDutPipelineLoadChannel HumaDutPipelineLoadPf
 HumaDutPipelineLoadAgReady HumaDutNpcDeepLdResponse HumaDutNpcDeepLdKeep HumaDutNpcDeepLdState
 HumaDutNpcDeepLdAg HumaDutNpcDeepLdIqAgAge HumaDutWbRobHistory HumaDutCsrPathIqLoadTag
 HumaDutCsrPathIqLoadSelect HumaDutCsrPathIqLoadPropagate HumaDutNpcDeepLdIqAgDest HumaDutExLoadQueue.
From Huma Require Import HumaDutExLoadTree HumaDutExLoadPaths HumaDutExLoadFinal HumaDutExLoadMux HumaDutReadZero.
From Huma Require Import HumaDutNpcDeepLdCutPins HumaDutNpcDeepLdCut HumaDutNpcDeepLdProtect
 HumaDutNpcDeepLdBrPush HumaDutNpcDeepLdBrLive HumaDutPipelineWakeReverse HumaDutPipelineWakeMulMask
 HumaDutNpcDeepLdWindow HumaDutNpcDeepLdIssue HumaDutCsrPathIqLoadPending HumaDutPipelineLoadReturn.
From Huma Require Import HumaDutPc HumaDutWbRobEnqueue HumaDutCsrPathCompletion.
Module PipelineLoadGuard.
Import PipelineLoadChannel NpcDeepLdWindow WbRobRetained.
Definition link q:=ReadZero.id (NpcDeepLdCutPins.dep (NpcDeepLdCutPins.route q)) =? LdOwnerRead.ff q 1.
Lemma linked:forallb (fun i=>link (Z.of_nat i)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma mask d st q:observed d st -> 0<=q<64 -> deps st q=NpcDeepLdCut.bits st q.
Proof.
 intros H Q. pose proof (proj1 (forallb_forall _ _) linked (Z.to_nat q) ltac:(apply in_seq;lia)) as Y.
 cbv beta in Y. rewrite Z2Nat.id in Y by lia. unfold link in Y. apply Z.eqb_eq in Y.
 unfold deps,NpcDeepLdCut.bits. rewrite <-Y. apply Z.mod_small.
 destruct (NpcDeepLdCutPins.valid _ Q) as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&R&_).
 exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ R)).
Qed.
Lemma alive init env s j k n q t m :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 (0<k<j)%nat -> 0<=q<64 -> present s q k=true -> LdOwnerRead.index (fst(s k)) q=Z.of_nat n ->
 WbRobGeneration.origin env s j n t m -> unallocated s k j n -> live (fst(s k)) q=true.
Proof.
 intros L N T Q B R O U.
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as P.
 pose proof (prefix _ _ _ _ (S k) L ltac:(lia)) as P1.
 assert (NA:StqFastTypeQPlain.no_atomic s k) by (intros u l X;apply N;lia).
 destruct (NpcDeepTagUnited.maintained _ _ _ _ P NA (FrontRetired.pending _ _ _ _ P NA)) as [Dr [_ G0]].
 pose proof (NpcDeepLdIssue.maintained _ _ _ _ _ P Q Dr G0 (CsrPathIqLoadPending.closes _ _ _ _ P NA)) as Active.
 destruct (NpcDeepLdBrLive.previous_generation _ _ _ _ q k n P1 ltac:(lia) Q Active B R) as (a&W&V&No).
 destruct (NpcDeepLdBrPush.origin_of _ _ _ _ _ _ _ P Q (recent _ _ _ _ W) R) as [i [A X]].
 pose proof W as (Time&F&Y&C).
 pose proof (prefix _ _ _ _ a P ltac:(lia)) as Pa.
 pose proof (proj1 (powered _ _ _ _ _ (prefix _ _ _ _ (S a) L ltac:(lia)) Q F)) as Pos.
 destruct a as [|a];[lia|].
 destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (_&J&_).
 destruct (Frame.at_edge _ _ _ _ Pa) as [e G].
 assert (Alloc:WbRobNonzero.allocated_lane s j n a i).
 { split;[|exact A]. split;[lia|]. split;[exact (proj1 (WbRobEnqueue.selected _ _ _ _ G J A))|].
   intros r Z. destruct (lt_dec r k);[apply No|apply U];lia. }
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) Alloc
   (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) O))) as [<- <-].
 destruct (Frame.at_edge _ _ _ _ P) as [d H]. unfold live. rewrite (mask _ _ _ H Q).
 destruct (LoadLogic.flag (fst(s k)) 236994) eqn:D;[|reflexivity].
 change (negb (true && negb (Z.land (NpcDeepLdCut.bits (fst (s k)) q) (word (fst(s k)) 165934)=?0))=true). rewrite andb_true_l,negb_involutive. apply Z.eqb_eq. refine (PipelineWakeMulMask.mask _ _ _ H _ D).
 intros h I Z Eq Hit. subst h.
 destruct O as [[_ [Run Rep]] _].
 refine (PipelineWakeReverse.absent _ _ _ _ n (S a) i P1 ltac:(intros u l J0;apply N;lia)
   ltac:(lia) _ D _).
 - split;[|exact A]. split;[lia|]. split;intros p E;[apply Run|apply Rep];lia.
 - refine (NpcDeepLdProtect.back init env s q (S a) k i _ P Q (proj1 (proj1 A)) I Time Y X _ Hit).
   intros p E. split;[exact (proj2 (C p E))|].
   destruct p as [|p];[lia|]. destruct (Nat.eq_dec p (S a)) as [->|Ne];[exact F|].
   exact (proj1 (C p ltac:(lia))).
Qed.
End PipelineLoadGuard.
