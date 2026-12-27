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
From Huma Require Import HumaDutLdOwnerUpdate.
From Huma Require Import HumaDutPipelineLoadSample HumaDutPipelineLoadFallback HumaDutPipelineLoadTake
 HumaDutPipelineLoadErase HumaDutPipelineLoadSelect HumaDutPipelineLoadRawPins HumaDutPipelineLoadWordBank
 HumaDutPipelineLoadPaReport HumaDutPipelineLoadPaStep HumaDutPipelineLoadPaSelect HumaDutPipelineStorePhysical
 HumaDutPipelineLoadDirect HumaDutPipelineLoadSlice HumaDutPipelineLoadGuarded HumaDutPipelineMemoryChecker
 HumaDutPipelineWriteIndex HumaDutPipelineWriteRsMux HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuDirect
 HumaDutExLoadQueue HumaDutLoadCore HumaDutLoadAddress HumaDutExLoadAgHistory HumaDutPipelineLoadPfFinal
 HumaDutStqDataReg HumaDutPipelineWriteDc HumaDutPtwNextRefFault HumaDutWalkNext.
Module PipelineLoadNormalCache.
Import PipelineLoadPhysicalData WbRobRetained.
Lemma offset old i va:PipelineStorePhysical.compose old i va mod 4=va mod 4.
Proof.
 unfold PipelineStorePhysical.compose. destruct (StqStaMode.direct old);[reflexivity|].
 change 4 with (2^2). destruct (PtwRefFault.table _); rewrite <- (StqWrite.cut_zero _ 2 ltac:(lia)) at 1;
 rewrite StqWrite.cut_split by lia.
 - change (StqWrite.cut (StqWrite.cut va 0 12) 0 2=va mod 4).
   rewrite StqDataReg.nested by lia. apply StqWrite.cut_zero;lia.
 - change (StqWrite.cut (StqWrite.cut va 0 22) 0 2=va mod 4).
   rewrite StqDataReg.nested by lia. apply StqWrite.cut_zero;lia.
Qed.
Lemma low x: x mod 2^32 mod 4=x mod 4.
Proof. apply Z.mod_mod_divide. exists 1073741824. reflexivity. Qed.
Lemma decoded op:LoadHistory.loads op=true -> LoadHistory.funct3 op mod 8=LoadHistory.funct3 op.
Proof.
 unfold LoadHistory.loads. rewrite !orb_true_iff,!Z.eqb_eq. intros [<-|[<-|[<-|[<-| <-]]]];reflexivity.
Qed.
Lemma prior init env s p q old i va op:
 DutTrace.legal init env s (S p) -> 0<=q<64 ->
 PipelineLoadPaSelect.hit (fst(s p)) q=false ->
 PipelineLoadPaStep.result (fst(s(S p))) q=(1,PipelineStorePhysical.compose old i va) ->
 ExLoadAgUpdate.stored (fst(s(S p))) q=LoadHistory.funct3 op mod 8 ->
 LoadHistory.loads op=true ->
 ExLoadAgUpdate.stored (fst(s p)) q=LoadHistory.funct3 op /\
 word (fst(s p)) (LdOwnerRead.ff q 9) mod 4=va mod 4.
Proof.
 intros L Q A B C K. rewrite (PipelineLoadPaHistory.stable _ _ _ _ _ L Q),A in B.
 unfold ExLoadAgUpdate.stored in C. rewrite (ExLoadAgUpdate.on_trace _ _ _ _ _ L Q) in C.
 destruct (LdOwnerUpdate.allocated (fst(s p)) q);[discriminate|].
 destruct (ExLoadAgUpdate.accepted (fst(s p)) q);[discriminate|].
 rewrite (decoded _ K) in C. unfold ExLoadAgUpdate.stored in C. rewrite Zmod_mod in C.
 split;[exact C|]. unfold PipelineLoadPaStep.result in B. injection B as _ H.
 rewrite <- (offset old i va),<-H. symmetry;apply low.
Qed.
Definition path (s:nat->IFF) p q:=
 let d:=fst(s p) in let e:=fst(s(S p)) in
 NpcDeepLdKeep.state e q=9 /\ PipelineLoadSample.taking e q=false /\
 PipelineLoadWordMux.device d q=false /\ PipelineLoadWordMux.cached d q=true /\
 PipelineLoadPaSelect.hit d q=false /\
 exists l,(14<=l<18)%nat /\ PipelineLoadSelect.selected d q l /\
 PipelineLoadDirect.chosen d l=false /\
 In (PipelineLoadDirect.lane l) (NpcDeepLdIqLsuPriority.inputs e q).
Lemma read init env s p q:
 DutTrace.legal init env s (S p) -> StqFastTypeQNoA.rv32im s (S p) ->
 0<=q<64 -> path s p q ->
 let d:=fst(s p) in let e:=fst(s(S p)) in
 PipelineLoadWordMux.device e q=false /\
 raw e q=word d (ReadZero.id (PipelineLoadWordPins.y (PipelineLoadWordPins.row q))).
Proof.
 intros L N Q [V [A [D [C _]]]] d e.
 destruct (Frame.at_edge _ _ _ _ L) as [g H].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [h J].
 pose proof (proj1 (PipelineLoadTake.inactive _ _ _ H Q A)) as Y.
 assert (T:PipelineLoadSample.taking d q=true).
 { destruct (PipelineLoadSample.taking d q) eqn:W;[reflexivity|].
   rewrite (proj1 (proj2 (PipelineLoadTake.inactive _ _ _ J Q W))) in C. discriminate. }
 pose proof (PipelineLoadFallback.read _ _ _ _ _ L Q A T
  (PipelineLoadErase.retained _ _ _ _ _ L N Q ltac:(lia))) as R.
 rewrite (PipelineLoadWordMux.select _ _ _ H Q),(PipelineLoadWordMux.select _ _ _ J Q),Y,D,C in R.
 split;[exact Y|]. unfold raw,e,d. destruct (PipelineLoadWordMux.cached (fst(s(S p))) q);exact R.
Qed.
Lemma head e q l: PipelineLoadFormat.boundary e q -> NpcDeepLdKeep.state e q=9 ->
 In l (NpcDeepLdIqLsuPriority.inputs e q) ->
 NpcDeepLdIqLsuMux.result e q=PipelineLoadEqual.payload e l.
Proof.
 intros U V A. unfold NpcDeepLdIqLsuMux.result.
 destruct (NpcDeepLdIqLsuPriority.inputs e q) as [|a xs] eqn:W;[contradiction|].
 rewrite (PipelineLoadEqual.head e q NpcDeepLdIqLsuDirect.portset a xs W).
 destruct (Z.eq_dec (PipelineLoadEqual.payload e a) (PipelineLoadEqual.payload e l)) as [X|X];[exact X|].
 exfalso. apply (U V). exists a,l. rewrite W. auto with datatypes.
Qed.
Theorem result init env s p q va op:
 DutTrace.legal init env s (S p) -> StqFastTypeQNoA.rv32im s (S p) ->
 0<=q<64 -> path s p q -> PipelineLoadFormat.boundary (fst(s(S p))) q ->
 LoadHistory.loads op=true -> ExLoadAgUpdate.stored (fst(s p)) q=LoadHistory.funct3 op ->
 word (fst(s p)) (LdOwnerRead.ff q 9) mod 4=va mod 4 ->
 let e:=fst(s(S p)) in PipelineLoadWordMux.device e q=false /\
 NpcDeepLdIqLsuMux.result e q=PipelineLoadExtract.extract op (PipelineLoadExtract.lane (raw e q) va).
Proof.
 intros L N Q P U K F Y e. destruct (read _ _ _ _ _ L N Q P) as [D R].
 destruct P as (V&A&B&C&H&l&W&S0&M&T). split;[exact D|].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [g J].
 destruct (PipelineLoadSelect.match_slot _ _ _ J Q (proj1 (andb_prop _ _ C))) as (m&I&Sel&Z).
 destruct (PipelineLoadSelect.unique _ _ l m ltac:(lia) S0 Sel).
 destruct S0 as [[_ [_ [X _]]] _]. unfold e.
 rewrite (head _ _ _ U V T),R,Z,(PipelineLoadDirect.value _ _ _ _ _ _ L W K).
 - unfold PipelineLoadDirect.shifted,PipelineLoadDirect.address. rewrite M,X.
   unfold PipelineLoadExtract.lane. rewrite !PipelineLoadRealign.offset. unfold PipelineLoadRealign.off.
   rewrite Y. reflexivity.
 - unfold PipelineLoadDirect.field,PipelineLoadDirect.address. now rewrite M,X.
Qed.
End PipelineLoadNormalCache.
