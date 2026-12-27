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
From Huma Require Import HumaDutEdge HumaDutLoadCore HumaDutReadZero HumaDutMatchDecodeBus
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutCsrIrq HumaDutReadRoute HumaDutIssueHistory HumaDutMatchPipeEdge HumaDutPipelineIssue.
From Huma Require Import HumaDutPipelineOccupancy HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqReady HumaDutNpcDeepLdIqOcc HumaDutWbRobMask HumaDutGprPermitPins HumaDutGprPositiveMask HumaDutStq HumaDutRobFlags HumaDutReclaim HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqActive HumaDutNpcDeepLdIqWrite
 HumaDutNpcDeepLdIqRead HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqStay HumaDutNpcDeepLdIqPop
 HumaDutNpcDeepLdIqExclusive HumaDutNpcDeepLdIqOrder HumaDutNpcDeepLdIqAllocated HumaDutNpcDeepLdIqSingle
 HumaDutNpcDeepLdIqGrant HumaDutNpcDeepLdIqCurrent HumaDutNpcDeepLdIqEdge HumaDutNpcDeepLdIqFf
 HumaDutNpcDeepLdPulse HumaDutNpcDeepLdSample HumaDutNpcDeepLdLine HumaDutGprIqMask
 HumaDutWbRobRetained HumaDutGprOpIqPacket HumaDutMatchExtract.
Import Bus LoadLogic ReadZero NpcDeepLdIqLayout NpcDeepLdIqReady NpcDeepLdIqStage NpcDeepLdIqStay
  WbRobRetained NpcDeepLdIqEdge.
From Huma Require Import HumaDutNpcDeepLdIqHistory HumaDutNpcDeepLdIqCount HumaDutNpcDeepLdIqDispatch
 HumaDutNpcDeepLdIqTree HumaDutNpcDeepLdIqRoute HumaDutNpcDeepLdIqRequest
 HumaDutRobDoneEnqueue HumaDutRobDoneDispatch HumaDutWbRobEnqueue HumaDutStqWrite HumaDutMatchTree
 HumaDutLdOwnerOrigin HumaDutMatchDispatch HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory HumaDutMatchPipeEdge.
Import NpcDeepLdIqHistory NpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdIqOrigin HumaDutNpcDeepLdIntact HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState HumaDutLdOwnerRead HumaDutWbRobTransition HumaDutWbRobFall HumaDutStqFastTypeQPlain HumaDutNpcDeepPartGeneration.
Import NpcDeepLdIqOrigin NpcDeepLdWindow NpcDeepLdIntact NpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLifeWait HumaDutRobDoneGrant HumaDutCsrIrq HumaDutReadRoute.
From Huma Require Import HumaDutNpcDeepLdIqTagStep HumaDutNpcDeepLdIqLive HumaDutNpcDeepLdIqMaskPins
 HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBTrace HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBOr
 HumaDutStqFastTypeQBMatrix HumaDutRobDoneOffers HumaDutMatchFtqLogic HumaDutNpcDeepMaskBase.

From Huma Require Import HumaDutNpcDeepLdIqLifetime HumaDutNpcDeepLdArmed HumaDutExLoadAgUpdate HumaDutLdOwnerUpdate.
Import NpcDeepLdArmed.

From Huma Require Import HumaDutNpcDeepLdIqGuard HumaDutLdOwnerPins HumaDutStqUpdate
 HumaDutLdOwnerPaths HumaDutLdOwnerMux HumaDutLdOwnerEnable HumaDutLdOwnerWinner
 HumaDutLdOwnerMatrix HumaDutLdOwnerClass HumaDutLdOwnerMatrixRead HumaDutLdOwnerShift
 HumaDutLdOwnerRank HumaDutLdOwnerUnique HumaDutNpcDeepLdPosition HumaDutRobDoneTally.
Import Stq StqUpdate StqWrite LdOwnerPaths LdOwnerMux LdOwnerMatrix LdOwnerClass
 LdOwnerMatrixRead LdOwnerShift LdOwnerHistory NpcDeepLdIqGuard.

From Huma Require Import HumaDutNpcDeepLdIqSources HumaDutNpcDeepLdIqCard
 HumaDutArbMarks HumaDutStqDataForward HumaDutSqNextWaveCert HumaDutSqNextCert
 HumaDutExLoadAgSelect HumaDutRobDoneSend.

From Huma Require Import HumaDutNpcDeepLdIqForward HumaDutNpcDeepLdIqFit HumaDutExLoadMux
 HumaDutFtqPcIndex HumaDutMatchFtqLogic HumaDutPc.
Import LdOwnerRank.

From Huma Require Import HumaDutGprIqCompare HumaDutGprIqRequest HumaDutGprIqSelect HumaDutGprOpIqRoute
 HumaDutWbRobGroup HumaDutWbRobIssue HumaDutNpcNextExpect HumaDutNpcNextCond HumaDutArbKill
 HumaDutGprIqGrant HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch HumaDutWbRobLatest HumaDutWbRobNonzero
 HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu HumaDutWbRob
 HumaDutNpcDeepLdBrLive HumaDutNpcDeepLdIssue HumaDutNpcDeepLdIqPicker HumaDutNpcDeepLdIqFree
 HumaDutNpcDeepLdFinish HumaDutNpcDeepLdDefer HumaDutFrontRetired HumaDutNpcDeepTagUnited.

From Huma Require Import HumaDutNpcDeepLdIqInt HumaDutStqFastTypeQBHeldOneIssue HumaDutWbRobEdge HumaDutWbRobOwner HumaDutWbRobOwned HumaDutStqFastTypeQBUnited HumaDutRobDoneHistory.
Import WbRobRetained NpcDeepLdWindow.

From Huma Require Import HumaDutNpcDeepLdIqClash.

From Huma Require Import HumaDutNpcDeepLdIqDestDecode HumaDutNpcDeepLdIqDestLatch HumaDutExLoadAgSelect
 HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqRelease HumaDutNpcDeepLdIqReturn HumaDutPipelineJoint
 HumaDutPipelineCoverage HumaDutWbRobResident HumaDutLdOwnerRead HumaDutLdOwnerHistory.
From Huma Require Import HumaDutExLoadAgUpdate HumaDutExLoadWitness HumaDutExLoadLast
 HumaDutExLoadTree HumaDutExLoadResolve HumaDutExLoadValue HumaDutExLoadRetire HumaDutExLoadFields.
Import ExLoadAgUpdate.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadOrigin HumaDutExLoadObserver
 HumaDutExLoadFinal HumaDutExLoadPackets HumaDutExLoadQueue HumaDutExLoadResponse
 HumaDutExLoadLatest HumaDutExLoadMaskCore HumaDutExLoadSteps HumaDutExLoadAudit.

From Huma Require Import HumaDutPipelineLoadAgDecode HumaDutPipelineLoadAgLatch HumaDutPipelineAgPacket
 HumaDutPipelineLoadPaAccept HumaDutCsrPathFlow HumaDutCsrPathIqRs1 HumaDutExLoadAgIssue
 HumaDutNpcDeepLdIqLsuPort HumaDutNpcDeepLdAg HumaDutExLoadAgHistory HumaDutExLoadAgFinal HumaDutNpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdIqAgAge HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqOrigin HumaDutNpcDeepLdArrival.

From Huma Require Import HumaDutExDivTrace HumaDutNpcDeepLdResponse HumaDutPipelineLoadPaWake HumaDutPipelineLoadPaReason
 HumaDutPipelineLoadPaEarly HumaDutPipelineAgState HumaDutPipelineLoadPaForward HumaDutPipelineLoadAgReady
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdFlush HumaDutNpcDeepLdState HumaDutNpcDeepLdGate HumaDutExLoadMux HumaDutPipelineOverlap.
Module PipelineLoadPaTransit.
Import NpcDeepLdKeep NpcDeepLdFlush PipelineLoadPaEarly PipelineLoadPaReason.
Definition decis st q:=select st q && negb ((PipelineOverlap.code st (PipelineOverlap.lane q 17%nat)=?2) && (cause st q=?0)).
Definition cold (s:nat->IFF) q t:=PipelineLoadPaWake.valid (fst(s t)) q.
Lemma forward_one init env s p q:
 DutTrace.legal init env s (S p) -> 0<=q<64 -> present s q (S p)=true ->
 LdOwnerUpdate.allocated (fst(s p)) q=false -> ExLoadAgUpdate.accepted (fst(s p)) q=false ->
 cold s q p -> decis (fst(s p)) q=false -> cold s q (S p).
Proof.
 intros L Q A O I C M.
 destruct (ExDivTrace.timing _ _ _ _ L) as (d&H&U&R&_). unfold ExDivTrace.st in H,U,R.
 pose proof (proj2 (NpcDeepLdState.step _ _ _ _ _ L Q A)) as Y.
 change (state (fst(s(S p))) q=word (fst(s p)) (ReadZero.id (NpcDeepLdGate.incoming q))) in Y.
 rewrite (forward _ _ H _ Q) in Y.
 refine (PipelineLoadPaWake.step _ _ _ _ H R U Q C _ I O Y _).
 - intro T. unfold decis in M. rewrite T,andb_true_l,negb_false_iff,andb_true_iff,!Z.eqb_eq in M. exact M.
 - change (negb (state (fst(s(S p))) q=?0)=true) in A. now rewrite negb_true_iff,Z.eqb_neq in A.
Qed.
Lemma start init env s a q : DutTrace.legal init env s (S a) -> StqFastTypeQPlain.no_atomic s (S a) ->
 (0<a)%nat -> 0<=q<64 -> present s q (S a)=true ->
 LdOwnerUpdate.allocated (fst(s a)) q=false -> ExLoadAgUpdate.accepted (fst(s a)) q=true -> cold s q (S a).
Proof.
 intros L N T Q B O I.
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&R).
 destruct (PipelineLoadPaForward.source_of _ _ H _ Q I) as (i&P&G&X&_).
 pose proof (PipelineAgState.fresh _ _ _ _ _ L N T P G) as K. rewrite X in K.
 assert (W:writing (fst(s a)) q=false).
 { destruct (writing _ _) eqn:Z;[|reflexivity].
   pose proof (NpcDeepLdResponse.response d _ H q Q Z) as Y. unfold NpcDeepLdResponse.returning in Y.
   rewrite K in Y. discriminate. }
 destruct (NpcDeepLdKeep.early _ _ _ H R Q ltac:(lia) W) as [D E].
 pose proof (proj2 (NpcDeepLdState.step _ _ _ _ _ L Q B)) as Y.
 change (state (fst(s(S a))) q=word (fst(s a)) (ReadZero.id (NpcDeepLdGate.incoming q))) in Y.
 rewrite (forward _ _ H _ Q) in Y. unfold value_in in Y.
 rewrite (proj2 (proj2 (alive_reset d _ H _ Q))),D,E,O,I in Y.
 change (negb (state (fst(s(S a))) q=?0)=true) in B.
 rewrite negb_true_iff,Z.eqb_neq in B.
 destruct (replay (fst(s a)) q),(killed (fst(s a)) q) in Y;try contradiction;unfold cold,PipelineLoadPaWake.valid;rewrite Y;split;try now left. all: discriminate.
Qed.
Theorem point init env s j q n a:
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 0<=q<64 -> ExLoadAgHistory.paired s j q n a ->
 NpcDeepLdResponse.returning (fst(s j)) q=true ->
 exists p,(a<p<j)%nat /\ cold s q p /\ decis (fst(s p)) q=true.
Proof.
 intros L B Q [Last [T [J [Ac No]]]] Ret.
 assert (Iso:NpcDeepLdIqUnique.isolated s (S j)).
 { apply (NpcDeepLdIqActiveAge.reduce _ _ _ _ L B). apply NpcDeepLdIqRelease.reduce.
   exact (proj2 (NpcDeepLdIqReturn.maintained _ _ _ _ L B
     (PipelineJoint.sufficient _ _ _ _ L B (proj1 (PipelineCoverage.combined _ _ _ _ L B))))). }
 pose proof (NpcDeepLdIqActiveAge.maintained _ _ _ _ _ L B Iso Q) as Active.


 assert (P:present s q j=true).
 { unfold NpcDeepLdResponse.returning in Ret. rewrite !orb_true_iff,!Z.eqb_eq in Ret.
   change (negb (state (fst(s j)) q=?0)=true). rewrite negb_true_iff,Z.eqb_neq. lia. }
 destruct (history _ _ _ _ _ (DutEdge.previous _ _ _ _ L) ltac:(lia) Q
    ltac:(intros;apply Active;lia) P) as [r W].
 rewrite (recent _ _ _ _ W) in Last. inversion Last;subst r.
 destruct W as (_&_&_&C).
 assert (D:forall t,(a<t<=j)%nat -> cold s q t \/ exists p,(a<p<t)%nat /\ cold s q p /\ decis (fst(s p)) q=true).
 { intros t V. induction t as [|u IH];[lia|].
   pose proof (prefix _ _ _ _ (S u) L ltac:(lia)) as K.
   destruct (C u ltac:(lia)) as [Y O].
   destruct (Nat.eq_dec a u) as [->|G].
   - left. exact (start _ _ _ _ _ K (fun b l H=>B b l ltac:(lia)) ltac:(lia) Q Y O Ac).
   - destruct (IH ltac:(lia)) as [F|(p&U&X&M)].
     + destruct (decis (fst(s u)) q) eqn:Z.
       * right. exists u. split;[lia|auto].
       * left. exact (forward_one _ _ _ _ _ K Q Y O (No u ltac:(lia)) F Z).
     + right. exists p. split;[lia|auto]. }
 destruct (D j ltac:(lia)) as [[F _]|K];[|exact K].
 unfold NpcDeepLdResponse.returning in Ret. rewrite !orb_true_iff,!Z.eqb_eq in Ret. unfold clean in F. lia.
Qed.
End PipelineLoadPaTransit.
