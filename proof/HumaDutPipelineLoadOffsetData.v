From Huma Require Import HumaDutCsrPathIqLoadResult HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdIqLsuBack.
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
From Huma Require Import HumaDutPipelineLoadPrfMux HumaDutPipelineLoadRsIndex
 HumaDutPipelineOperandGrant HumaDutPipelineRegisterVersion HumaDutPipelineLoadAgRoute
 HumaDutPipelineLoadChecker HumaDutFrontTranslation HumaDutPipelineLoadChosen HumaDutChecker.
From Huma Require Import HumaDutPipelineLoadOperand HumaDutPipelineLoadPaCertain
 HumaDutPipelineLoadAgReady HumaDutNpcDeepLdIqLsuFault.
From Huma Require Import HumaDutPipelineLoadBusyLaunch HumaDutNpcDeepStaTlbBusyEffective
 HumaDutPipelineStoreBoth HumaDutPipelineLoadAgDecode HumaDutCsrPathIqRs1 HumaDutPc.
From Huma Require Import HumaDutPipelineLoadReturned HumaDutPipelineLoadPf HumaDutPipelineDelivery
 HumaDutPipelineStoreWindow HumaDutStqStaMode HumaDutNpcDeepStaTlbStable.
From Huma Require Import HumaDutPipelineLoadWrite HumaDutCsrEvent.
From Huma Require Import HumaDutPipelineLoadWindow HumaDutPipelineLoadPfFinal.
From Huma Require Import HumaDutPipelineLoadRetired HumaDutPipelineLoadWord HumaDutExLoadAgFinal
 HumaDutExLoadAgUpdate HumaDutPipelineLoadPaVa HumaDutExLoadReplay.
From Huma Require Import HumaDutPipelineLoadMatch HumaDutPipelineLoadReply HumaDutPipelineLoadConsensus.
From Huma Require Import HumaDutPipelineLoadBus HumaDutPipelineLoadReplay HumaDutPipelineLoadIssued
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdWindow HumaDutNpcDeepLdIssue HumaDutNpcDeepLdDistinct
 HumaDutNpcDeepTagUnited HumaDutFrontRetired HumaDutCsrPathIqLoadPending HumaDutPipelineLoadEqual
 HumaDutPipelineLoadSaved HumaDutPipelineLoadDevicePort HumaDutPipelineLoadDevice HumaDutPipelineLoadForward
 HumaDutPipelineLoadWordMux HumaDutPipelineLoadRealign HumaDutPipelineLoadExtract HumaDutExLoadTree HumaDutExLoadMux HumaDutPc
 HumaDutNpcDeepLdIqLsuResult HumaDutNpcDeepLdIqLsuMux.
From Huma Require Import HumaDutPipelineLoadFormat HumaDutPipelineLoadWordPins HumaDutReadZero.
From Huma Require Import HumaDutPipelineLoadHazard HumaDutPipelineStoreResidency
 HumaDutPipelineLoadPhysicalData HumaDutPipelineStoreReport HumaDutStqProtocol.
From Huma Require Import HumaDutPipelineLoadSample HumaDutPipelineLoadFallback HumaDutPipelineLoadTake
 HumaDutPipelineLoadErase HumaDutPipelineLoadSelect HumaDutPipelineLoadRawPins HumaDutPipelineLoadWordBank
 HumaDutPipelineLoadPaReport HumaDutPipelineLoadPaStep HumaDutPipelineLoadPaSelect HumaDutPipelineStorePhysical
 HumaDutPipelineLoadDirect HumaDutPipelineLoadSlice HumaDutPipelineLoadGuarded HumaDutPipelineMemoryChecker
 HumaDutPipelineWriteIndex HumaDutPipelineWriteRsMux HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuDirect
 HumaDutExLoadQueue HumaDutLoadCore HumaDutLoadAddress HumaDutExLoadAgHistory HumaDutPipelineLoadPfFinal
 HumaDutStqDataReg HumaDutPipelineWriteDc HumaDutPtwNextRefFault HumaDutWalkNext.
From Huma Require Import HumaDutPipelineLoadNormalCache.
From Huma Require Import HumaDutPipelineLoadNormal HumaDutPipelineLoadChannel
 HumaDutPipelineWriteLaunch HumaDutPipelineWriteDcl HumaDutPipelineWriteDuplicate
 HumaDutPipelineWriteFault HumaDutPipelineWriteRows HumaDutPipelineEpochWinner
 HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdIqLsuPort HumaDutNpcDeepLdIqLsuHasData
 HumaDutPipelineWriteMixed HumaDutPipelineWriteParkData HumaDutPipelineWriteParkState
 HumaDutPipelineWriteParkHit HumaDutNpcDeepLdWires HumaDutNpcDeepLdState
 HumaDutNpcDeepLdGate HumaDutNpcDeepLdFlush HumaDutStq.
From Huma Require Import HumaDutPipelineLoadNormalPort.
From Huma Require Import HumaDutPipelineLoadNoTake HumaDutPipelineLoadNoTakeCache
 HumaDutPipelineLoadField HumaDutNpcDeepLdArrival HumaDutNpcDeepLdArmed HumaDutNpcDeepLdIqLsuSpan
 HumaDutLdOwnerUpdate HumaDutLdEnable HumaDutPipelineLoadNoTakeDelivery HumaDutPipelineLoadBoundary.
Module PipelineLoadOffsetData.
Import PipelineLoadExtract PipelineLoadNormalCache PipelineLoadPhysicalData.
Definition piece op v:=if (op=?3)||(op=?16387) then bitSlice v 0 8
 else if (op=?4099)||(op=?20483) then bitSlice v 0 16 else v.
Definition compatible op raw a b:=a mod 4=b mod 4 \/ piece op (lane raw a)=piece op (lane raw b).
Lemma sx w x y:0<w -> bitSlice x 0 w=bitSlice y 0 w -> extend w x=extend w y.
Proof.
 intros B E. assert (R:forall z,bitSlice (bitSlice z 0 w) (w-1) w=bitSlice z (w-1) w).
 { intro z. pose proof (StqDataReg.nested z 0 w (w-1) 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as D.
   unfold StqWrite.cut in D. rewrite !Z.add_0_l in D. replace (w-1+1) with w in D by lia. exact D. }
 unfold extend,high. rewrite <-(R x),E,(R y). reflexivity.
Qed.
Lemma compatible_value op raw a b:compatible op raw a b ->
 extract op (lane raw a)=extract op (lane raw b).
Proof.
 intros [X|X].
 - unfold lane. rewrite !PipelineLoadRealign.offset. unfold PipelineLoadRealign.off. now rewrite X.
 - unfold piece in X. unfold extract.
   destruct (Z.eqb_spec op 3) as [->|];[apply sx;[lia|exact X]|].
   destruct (Z.eqb_spec op 4099) as [->|];[apply sx;[lia|exact X]|].
   destruct (op=?16387),(op=?20483);exact X.
Qed.
Lemma accepted init env s p q:DutTrace.legal init env s (S p) ->
 StqFastTypeQNoA.rv32im s (S p) -> (0<p)%nat -> 0<=q<64 ->
 PipelineLoadWordMux.cached (fst(s p)) q=true -> ExLoadAgUpdate.accepted (fst(s p)) q=false.
Proof.
 intros L N J Q C. destruct (ExLoadAgUpdate.accepted _ _) eqn:T;[|reflexivity].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (PipelineLoadNoTakeCache.source _ _ _ H Q C) as S0.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N) as NA.
 pose proof (NpcDeepLdArrival.prior _ _ _ _ _ P Q J T) as F.
 pose proof (NpcDeepLdArrival.launch _ _ _ _ L (proj1 (NpcDeepLdIqLsuSpan.launches _ _ _ _ L NA)) p ltac:(lia) _ Q F) as Y.
 pose proof (NpcDeepLdArmed.armed _ _ _ _ _ P Q Y). lia.
Qed.
Lemma read init env s p q:DutTrace.legal init env s (S p) ->
 StqFastTypeQNoA.rv32im s (S p) -> 0<=q<64 -> NpcDeepLdKeep.state (fst(s(S p))) q=9 ->
 PipelineLoadWordMux.cached (fst(s p)) q=true ->
 let d:=fst(s p) in let e:=fst(s(S p)) in
 PipelineLoadWordMux.device e q=false /\ raw e q=word d (ReadZero.id (PipelineLoadWordPins.y (PipelineLoadWordPins.row q))).
Proof.
 intros L N Q V C d e.
 pose proof (PipelineLoadNoTake.inactive _ _ _ _ _ L Q V) as A.
 assert (D:PipelineLoadWordMux.device d q=false).
 { destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [a H].
   pose proof (PipelineLoadNoTakeCache.source _ _ _ H Q C) as S0.
   destruct (PipelineLoadWordMux.device d q) eqn:Z;[|reflexivity].
   pose proof (PipelineLoadDevicePort.active _ _ _ H Q Z). unfold d in *. lia. }
 destruct (Frame.at_edge _ _ _ _ L) as [g H].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [h J].
 pose proof (proj1 (PipelineLoadTake.inactive _ _ _ H Q A)) as Y.
 assert (T:PipelineLoadSample.taking d q=true).
 { destruct (PipelineLoadSample.taking d q) eqn:W;[reflexivity|].
   rewrite (proj1 (proj2 (PipelineLoadTake.inactive _ _ _ J Q W))) in C. discriminate. }
 pose proof (PipelineLoadFallback.read _ _ _ _ _ L Q A T
  (PipelineLoadErase.retained _ _ _ _ _ L N Q ltac:(lia))) as R.
 unfold d in D.
 rewrite (PipelineLoadWordMux.select _ _ _ H Q),(PipelineLoadWordMux.select _ _ _ J Q),Y,D,C in R.
 split;[exact Y|]. unfold raw,e,d. destruct (PipelineLoadWordMux.cached (fst(s(S p))) q);exact R.
Qed.
End PipelineLoadOffsetData.
