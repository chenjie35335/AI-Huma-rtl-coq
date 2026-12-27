From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutGprOpFlow HumaDutGprOpRaw HumaDutGprOpPins HumaDutGprLastImmRaw HumaDutGprLastImmPins
 HumaDutGprLastNormal HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeEval HumaDutStqFastTypeGate HumaDutExAlu.

From Huma Require Import HumaDutLoadHistory HumaDutStqFastTypeFlow HumaDutPc HumaDutCsrPathId HumaDutCsrPathFlow HumaDutCsrPathRaw HumaDutCsrPathField HumaDutCsrNormalImmediate HumaDutNpcDeepFormats HumaDutNpcDeepDecode HumaDutNpcDeepPins.

From Huma Require Import HumaDutGprIqHistory HumaDutCsrPathDecoded HumaDutRobDoneDispatch HumaDutGprOpIqTree
 HumaDutGprOpIqPacket HumaDutGprOpIqRoute HumaDutCsrPathIqFf HumaDutCsrPathIq.
From Huma Require Import HumaDutCsrPathDispatch HumaDutCsrPathLink HumaDutCsrNormalSlotFields HumaDutCsrNormalIssue.

From Huma Require Import HumaDutMatchRead HumaDutCsrPathRename HumaDutGprLastOp HumaDutSqNextReplay HumaDutStqFastTypeLink
 HumaDutGprIqGrant HumaDutCsrPathRequest HumaDutCsrPathWindow HumaDutCsrNormalSlotMux HumaDutCsrNormalSlotHistory HumaDutCsrPathCommit.
From Huma Require Import HumaDutCsrPathAllocation HumaDutCsrPathClassFlow.
From Huma Require Import HumaDutCsrPathElim HumaDutWbRobGroup HumaDutGprIqDispatch HumaDutGprIqLayout.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch HumaDutCsrPathClassHistory HumaDutCsrNormalSlotGate.
From Huma Require Import HumaDutCsrPathMux HumaDutGprOpSelect HumaDutGprOpSource HumaDutExAluGpr HumaDutCsrPathRowHistory.
From Huma Require Import HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeWait
 HumaDutRobDoneRecovery HumaDutRobDoneProgress HumaDutRobDoneStep HumaDutRobDoneOccupancy HumaDutRobDoneSpan
 HumaDutRobDoneCapacity HumaDutRobDoneRetention HumaDutSqNextFields HumaDutSqNextEntries HumaDutCsrPathHead HumaDutWbRobOrigin.
From Huma Require Import HumaDutCsrPathResident HumaDutCsrPathSerialFirst HumaDutCsrPathSerialType
 HumaDutCsrPathRowCsr HumaDutCsrPathClassHistory.
From Huma Require Import HumaDutCsrPathSerialOwner HumaDutCsrNormalBuffer HumaDutCsrNormalHistory.
From Huma Require Import HumaDutPipelineSlotTrace.
From Huma Require Import HumaDutCsrPathSerialLive HumaDutCsrPathProgress HumaDutCsrPathSerialType
 HumaDutCsrPathResident HumaDutRobDoneGrant.
Module PipelineSeipFront.
Import CsrNormalSlotMux CsrNormalSlotGate CsrNormalSlotHistory WbRobRetained CsrPathRowHistory.
Import CsrPathSerialOwner CsrPathSerialLive.
Lemma ordered init env s j k :
 DutTrace.legal init env s k -> (0<j<k)%nat ->
 CsrNormalSlotMux.load (fst(s j))=true ->
 (forall q,(j<=q<k)%nat -> running env s q) ->
 MatchDecodeBus.powered (env k)=true ->
 0<Done.count (fst(s k)).
Proof.
 intros L J Load R P.
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as Lj.
 destruct (Frame.at_edge _ _ _ _ Lj) as [d H].
 pose proof (eq_trans (eq_sym (CsrNormalIssue.accepted _ _ H)) Load) as E.
 destruct (CsrPathRowIssue.issued _ _ _ _ O Lj (proj1 J) ltac:(lia)
    (proj1 (proj1 (andb_true_iff _ _) E))) as (t&m&D&G&A&_&Run).
 destruct D as (i&Y&W). pose proof (proj1 (proj1 Y)) as T.
 destruct (CsrPathSerialType.sent _ _ _ t m j Lj ltac:(lia) (proj1 A)
    (fun q V=>proj2 (proj2 (Run q V))) G Load) as [X K].
 destruct (inserted _ _ _ _ _ (prefix _ _ _ _ _ Lj T) (Run (S t) ltac:(lia)) A X K)
   as (n&N&C&B&U).
 assert (S0:forall q,(S(S t)<=q<k)%nat -> running env s q).
 { intros q Q. destruct (Nat.lt_ge_cases q j);[apply Run|apply R];lia. }
 destruct (stable _ _ _ t _ n L ltac:(lia) N C S0 P) as [Hd Z0]. exact (proj1 (proj2 Hd)).
Qed.
Lemma live init env s h:DutTrace.legal init env s (S h) ->
 MatchDecodeBus.powered (env h)=true -> flag (fst(s h)) 52768=true ->
 CsrPathWindow.live s h (S h).
Proof.
 intros L P F. split;[lia|]. split;[exact F|]. intros q Q. replace q with h by lia.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H R]].
 unfold CsrPathWindow.keep. rewrite (CsrPathProgress.quiet _ _ H (executed _ _ H F)).
 unfold flag,word. rewrite (proj2 (Retire.reset_path _ _ _ H R)),P. reflexivity.
Qed.
Lemma full init env s h:DutTrace.legal init env s (S h) ->
 MatchDecodeBus.powered (env h)=true -> MatchDecodeBus.powered (env (S h))=true ->
 flag (fst(s h)) 52768=true -> 0<Done.count (fst(s(S h))).
Proof.
 intros P R Pow F. pose proof (live _ _ _ _ P R F) as V.
 destruct (CsrPathRowCsr.launched _ _ _ _ _ P V) as [T _].
 pose proof (DutEdge.previous _ _ _ _ P) as U.
 destruct (MatchDecodeBus.reset _ _ _ _ U) as [d [H Y]].
 pose proof (CsrNormalSlotGate.live _ _ H F) as O1.
 pose proof (proj1 (proj2 (CsrNormalSlotHistory.past _ _ _ _ U ltac:(lia) O1))) as D.
 refine (ordered _ _ _ (last_load s h) _ P ltac:(lia) D _ Pow).
 intros q Q. destruct (Nat.lt_ge_cases q h) as [B|B];[apply (recent _ _ _ _ U O1);lia|].
 replace q with h by lia. split;[exact R|]. split;[exact (executed _ _ H F)|].
 unfold flag,word. rewrite (proj2 (Retire.reset_path _ _ _ H Y)),R. reflexivity.
Qed.
Lemma ready d st:observed d st -> flag st 236994=false -> 0<Done.count st -> flag st 58457=true.
Proof.
 intros H G C.
  pose proof (RobGrant.logical_not d st H 58455 3 663 236994 _ ltac:(vm_compute;reflexivity)
    (tap_bit d st H 236994 849 1022 ltac:(vm_compute;auto))) as M.
  pose proof (CsrIrq.land d st H 58457 32 477 58455 57662 _ _ ltac:(vm_compute;reflexivity) M (RobGrant.nonempty _ _ H)) as E.
  rewrite (ReadRoute.bit_value _ _ _ _ E),andb_true_iff,!negb_true_iff,Z.eqb_neq.
 split;[exact G|lia].
Qed.
End PipelineSeipFront.
