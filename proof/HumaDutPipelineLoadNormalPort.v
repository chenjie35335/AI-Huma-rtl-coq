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
Module PipelineLoadNormalPort.
Import WbRobRetained LoadLogic ReadZero.
Lemma cache init env s p q:DutTrace.legal init env s (S p) -> 0<=q<64 ->
 NpcDeepLdKeep.state (fst(s(S p))) q=9 -> flag (fst(s p)) (PipelineWriteRows.bank true q)=true ->
 PipelineLoadWordMux.cached (fst(s p)) q=true.
Proof.
 intros L Q V B.
 destruct (Stq.on_trace _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&U).
 assert (E:PipelineWriteDc.returned (fst(s p)) q=true).
 { rewrite (proj2 (PipelineWriteMixed.aligned _ Q)) in B. exact B. }
 unfold PipelineLoadWordMux.cached. rewrite E. cbn [andb]. apply Z.eqb_eq.
 destruct (Z.eq_dec (word (fst(s p)) (id (NpcDeepLdWires.wires q 49%nat))) 1) as [X|X];[exact X|].
 pose proof (PipelineWriteParkHit.miss _ _ _ H Q E X) as Y.
 pose proof (PipelineWriteParkData.blocked _ _ _ H U Q Y (PipelineWriteParkState.blocked _ _ _ H Q Y)) as W.
 assert (R:NpcDeepLdState.busy (fst(s(S p))) q=true)
   by (unfold NpcDeepLdState.busy;unfold NpcDeepLdKeep.state in V;rewrite V;reflexivity).
 pose proof (proj2 (NpcDeepLdState.step _ _ _ _ _ L Q R)) as Z.
 change (NpcDeepLdKeep.state (fst(s(S p))) q=word (fst(s p)) (id (NpcDeepLdGate.incoming q))) in Z.
 rewrite (NpcDeepLdFlush.forward _ _ H _ Q),V in Z. contradiction (W (eq_sym Z)).
Qed.
Definition isolated d q:=
 (forall i,(14<=i<18)%nat -> ~PipelineWriteLaunch.wbd d q i) /\
 (forall i l,PipelineWriteFault.pair d q i l -> False).
Lemma ingress init env s p q r:DutTrace.legal init env s (S p) ->
 isolated (fst(s p)) q ->
 In r (NpcDeepLdIqLsuPriority.inputs (fst(s(S p))) q) ->
 let i:=PipelineWriteDuplicate.index_of r in
 (14<=i<18)%nat /\ PipelineWriteDcl.returned (fst(s p)) q i /\
 PipelineLoadDirect.chosen (fst(s p)) i=false.
Proof.
 intros L [W _] A i. apply filter_In in A as [J U].
 destruct (PipelineWriteDuplicate.layout _ J) as [I [B C]]. fold i in I,B,C.
 unfold NpcDeepLdIqLsuPriority.matches in U. rewrite B,C,andb_true_iff,Z.eqb_eq in U.
 destruct (PipelineWriteLaunch.launch _ _ _ _ _ _ L I (proj1 U) (proj2 U)) as [F|D].
 - contradiction (W i I F).
 - destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   exact (conj I (conj (PipelineWriteDcl.decoded _ _ _ _ H I D) (proj1 D))).
Qed.
Lemma identity r: In r ExLoadQueue.lanes ->
 PipelineLoadDirect.lane (PipelineWriteDuplicate.index_of r)=r.
Proof. intros [<-|[<-|[<-|[<-|[]]]]];reflexivity. Qed.
Theorem ready init env s p q:DutTrace.legal init env s (S p) ->
 isolated (fst(s p)) q -> PipelineLoadFormat.boundary (fst(s(S p))) q.
Proof.
 intros L A _ (r&u&X&Y&D).
 destruct (ingress _ _ _ _ _ _ L A X) as [I [R _]].
 destruct (ingress _ _ _ _ _ _ L A Y) as [J [T _]].
 destruct (Nat.eq_dec (PipelineWriteDuplicate.index_of r) (PipelineWriteDuplicate.index_of u)) as [E|N].
 - apply D. apply filter_In in X,Y. rewrite <- (identity _ (proj1 X)),<- (identity _ (proj1 Y)),E. reflexivity.
 - exact (proj2 A _ _ (conj (conj I (conj J N)) (conj R T))).
Qed.
Lemma lane init env s k n b:DutTrace.legal init env s k -> ExLoadLast.issued (fst(s k)) n b ->
 let d:=fst(s k) in let q:=ExLoadAgIssue.slot d b in
 NpcDeepLdKeep.state d q=9 -> exists r,In r (NpcDeepLdIqLsuPriority.inputs d q).
Proof.
 intros L T d q V. destruct (PipelineLoadChannel.channel _ _ _ _ _ _ L T) as (c&e&M&W&_&X).
 destruct (Frame.at_edge _ _ _ _ L) as [a H].
 assert (G:NpcDeepLdIqLsuClean.lane d q (ExLoadQueue.response d (snd e))).
 { exists c,e. exact (conj M (conj W (conj (eq_sym X) eq_refl))). }
 destruct (PipelineLoadSlice.selected _ _ _ _ H G V) as (i&_&Y&_).
 exists (PipelineLoadDirect.lane i). exact Y.
Qed.
Theorem route init env s p n b:DutTrace.legal init env s (S p) ->
 ExLoadLast.issued (fst(s(S p))) n b ->
 let d:=fst(s p) in let e:=fst(s(S p)) in let q:=ExLoadAgIssue.slot e b in
 NpcDeepLdKeep.state e q=9 -> isolated d q ->
 PipelineLoadWordMux.cached d q=true /\
 exists l,(14<=l<18)%nat /\ PipelineLoadSelect.selected d q l /\
 PipelineLoadDirect.chosen d l=false /\
 In (PipelineLoadDirect.lane l) (NpcDeepLdIqLsuPriority.inputs e q).
Proof.
 intros L T d e q V A. pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ L T)) as Q.
 destruct (lane _ _ _ _ _ _ L T V) as (r&J).
 destruct (ingress _ _ _ _ _ _ L A J) as [I [R C]].
 pose proof (proj2 (proj2 (proj2 (proj2 R)))) as B.
 split;[exact (cache _ _ _ _ _ L Q V B)|].
 destruct (PipelineEpochWinner.priority _ _ _ _ _ L Q V B) as (l&(U&W&Y&_)&_).
 assert (E:PipelineWriteDuplicate.index_of r=l).
 { destruct (Nat.eq_dec (PipelineWriteDuplicate.index_of r) l) as [Z|Z];[exact Z|].
   contradiction (proj2 A _ _ (conj (conj I (conj U Z)) (conj R Y))). }
 exists l. split;[exact U|]. split;[exact W|]. rewrite <-E.
 split;[exact C|]. pose proof J as F. apply filter_In in F. rewrite (identity _ (proj1 F)). exact J.
Qed.
End PipelineLoadNormalPort.
