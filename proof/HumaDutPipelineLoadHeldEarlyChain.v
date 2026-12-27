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
From Huma Require Import HumaDutPipelineStoreChecker HumaDutPipelineSv32Load HumaDutPipelineFetchReport
 HumaDutPipelineWalk HumaDutPipelineDirect HumaDutPtwNextLineRecords HumaDutFaultData
 HumaDutKnownMismatch HumaDutCsrPathExact HumaDutPipelineLoadGuarded HumaDutPipelineLoadWordMux.
From Huma Require Import HumaDutPipelineMemoryChecker HumaDutPipelineEpochScan.
From Huma Require Import HumaDutPipelinePulseCheck HumaDutPipelinePulseRetire HumaDutPipelineWakeFind
 HumaDutPipelineEpochService HumaDutPipelineLoadEqual HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutPipelineStoreBoth HumaDutPipelineLoadWindow.
From Huma Require Import HumaDutPipelineLoadWrite.
From Huma Require Import HumaDutPipelinePulseEvidence HumaDutPipelineLoadPfFinal
 HumaDutWbRobNonzero.
From Huma Require Import HumaDutPipelinePulseFinal.
From Huma Require Import HumaDutPipelinePulseLoad HumaDutPrf HumaDutWbRobCommit HumaDutPipelineLoadHeld HumaDutStateNextProducer HumaDutNpcDeepLdIqLsuStable HumaDutArbReplay HumaDutArbResults HumaDutStqFastHistory.
From Huma Require Import HumaDutPipelineLoadNormal.
From Huma Require Import HumaDutPipelineTranslated HumaDutPipelineRetirement HumaDutPipelineConsumer HumaDutPipelineSv32Load HumaDutStqFastTypeStore.
From Huma Require Import HumaDutPipelineLoadNormalSingle HumaDutPipelinePeripheral.
From Huma Require Import HumaDutPipelineLoadBoundary HumaDutPipelineLoadFlushReply
 HumaDutPipelineLoadFlushData HumaDutPipelineLoadFieldMapped HumaDutCsrIrq HumaDutLdEnable.
From Huma Require Import HumaDutPipelineLoadOffsetHit HumaDutPipelineLoadField HumaDutPipelineLoadMatch
 HumaDutPipelineLoadNormalCache HumaDutPipelineLoadPaHistory HumaDutPipelineLoadPaStep
 HumaDutPipelineLoadOffsetData HumaDutPipelineStorePhysical HumaDutPipelineLoadFieldReference
 HumaDutPipelineLoadEffective HumaDutExLoadAgFinal HumaDutExLoadAgHistory HumaDutLdOwnerHistory
 HumaDutExLoadFields HumaDutExLoadResolve HumaDutPipelineLoadExact HumaDutPipelineLoadFlushValue
 HumaDutPipelineLoadNormal HumaDutLdOwnerRead HumaDutExLoadAgUpdate HumaDutPipelineLoadPaSelect
 HumaDutPipelineLoadDevice HumaDutPipelineLoadRealign HumaDutPipelineLoadExtract HumaDutPipelineLoadReply
 HumaDutPipelineLoadWordBank HumaDutLoadAddress HumaDutEdge HumaDutBus.
From Huma Require Import HumaDutPipelineLoadDeliveryExact HumaDutPipelineFiltered.
From Huma Require Import HumaDutPipelineDeviceOffsets.
From Huma Require Import HumaDutPipelineAccess HumaDutPipelineDataEffective HumaDutPipelineWalkRequest
 HumaDutPipelineIrqAdmits HumaDutIrqExact.
From Huma Require Import HumaDutPipelineLoadPaActual HumaDutPipelineLoadField.
From Huma Require Import HumaDutPipelineLoadNormal.
From Huma Require Import HumaDutPipelineLoadSelect HumaDutPipelineLoadDirect
 HumaDutPipelineLoadNoTake HumaDutPipelineLoadNoTakeCache HumaDutNpcDeepLdIqLsuPriority.
From Huma Require Import HumaDutPipelineLoadBits.
From Huma Require Import HumaDutPipelineLoadNormalPort HumaDutPipelineLoadMatch.
From Huma Require Import HumaDutPipelineLoadPaSource HumaDutPipelineL1Unique
 HumaDutPipelineLoadPaWire HumaDutPipelineAgState HumaDutPipelineRpUnique
 HumaDutNpcDeepLdIqRpResident HumaDutNpcDeepLdIqRpLive HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutPipelineLoadLaunchSet HumaDutNpcDeepLdIqLsuHasData HumaDutExLoadQueue.
From Huma Require Import HumaDutPipelineEpochWinner HumaDutPipelineWriteRows HumaDutPipelineWriteDcl.
From Huma Require Import HumaDutPipelineLoadFlushIssued HumaDutNpcDeepLdWindow
 HumaDutPipelineLoadPending HumaDutPipelineLoadUnique HumaDutPipelineLoadEqual.
From Huma Require Import HumaDutPipelineLoadRawPins HumaDutPipelineWriteLaunch HumaDutPipelineWriteDuplicate.
From Huma Require Import HumaDutPipelineLoadTake HumaDutPipelineLoadShifted
 HumaDutPipelineLoadExpand HumaDutPipelineLoadExpandPins HumaDutCapture HumaDutExLoadMux
 HumaDutExLoadResponse HumaDutPc HumaDutPipelineLoadExtend HumaDutLoadCore HumaDutPipelineLoadWbd
 HumaDutPipelineLoadRawBypass HumaDutPipelineLoadFallback HumaDutNpcBankCheck HumaDutPipelineLoadErase.
From Huma Require Import HumaDutResultCheck HumaDutStore HumaDutPipelineLoadWordBank HumaNative.
From Huma Require Import HumaDutPipelineLoadSample HumaDutPipelineLoadNoTake.
Import Bus ReadZero LoadLogic NpcBankCheck.
From Huma Require Import HumaDutPipelineLoadNoTakePort HumaDutPipelineLoadNoTakeWake
 HumaDutPipelineLoadDeviceSeen HumaDutPipelineLoadChannel HumaDutPipelineLoadEntry HumaDutPipelineLoadEntryPf
 HumaDutNpcDeepLdIqLsuDataGate HumaDutNpcDeepLdIqLsuResult HumaDutNpcDeepLdIqLsuCapture
 HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdIqLsuWbp HumaDutNpcDeepLdIqLsuFault
 HumaDutNpcDeepLdGate HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcDeepLdAg
 HumaDutNpcDeepLdState HumaDutPipelineLoadGroup HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineLoadHeldStep HumaDutExLoadAgPins HumaDutStq HumaDutLdOwnerUpdate
 HumaDutNpcDeepLdResponse HumaDutPipelineLoadAgReady HumaDutPipelineLoadDeviceSeen HumaDutNpcDeepLdFree.
From Huma Require Import HumaDutPipelineLoadHeldWindow HumaDutNpcDeepLdIqLsuDataPins HumaDutPipelineWriteParkPins
 HumaDutPipelineLoadFwdMux HumaDutRobFlags HumaDutReadRoute.
From Huma Require Import HumaDutPipelineLoadHeldCapture HumaDutPipelineLoadHeldDecode
 HumaDutNpcDeepLdArrival HumaDutNpcDeepLdArmed HumaDutNpcDeepLdIqLsuSpan.
From Huma Require Import HumaDutPipelineLoadHeldMeta HumaDutNpcDeepLdEligible HumaDutPipelineWriteDc.
From Huma Require Import HumaDutPipelineLoadHeldMux.
From Huma Require Import HumaDutPipelineLoadHeldReport HumaDutPipelineLoadHeldIdle.
From Huma Require Import HumaDutPipelineLoadHeldExact HumaDutPipelineLoadWakeSet HumaDutPipelineLoadWakeSetPins
 HumaDutPipelineLoadWakeCapture HumaDutPipelineLoadWakeCtrl HumaDutPipelineLoadWakeGo HumaDutPipelineLoadWakePins
 HumaDutPipelineLoadWakePmux HumaDutPipelineLoadWakePack HumaDutPipelineLoadWakeIdle HumaDutReclaim.
From Huma Require Import HumaDutPipelineLoadHeldWakePins HumaDutPipelineLoadHeldRetry.
From Huma Require Import HumaDutPipelineLoadHeldWakeBus.
From Huma Require Import HumaDutPipelineLoadHeldStage HumaDutPipelineLoadHeldLatePins HumaDutPipelineLoadHeldCache.
From Huma Require Import HumaDutPipelineLoadHeldEarlyPins HumaDutPipelineLoadDirect.
From Huma Require Import HumaDutPipelineLoadHeldEarlyDecode HumaDutPipelineLoadHeldEarlyCode
 HumaDutPipelineLoadHeldLeaf HumaDutPipelineWriteWinner HumaDutPipelineWritePriority HumaDutPipelineLoadWbd
 HumaDutPipelineLoadHeldLate.
From Huma Require Import HumaDutNpcDeepLdIqLsuValid.
From Huma Require Import HumaDutSelect.
Module PipelineLoadHeldEarlyChain.
Import PipelineLoadWakeSetPins PipelineLoadHeldLatePins PipelineLoadHeldEarlyPins PipelineLoadHeldEarlyDecode.
Local Opaque pin stage node_at controller.
Definition root f q:=
 widthb f (pin q 0%nat 1%nat) 1 &&
 widthb f (late (row q)) 32 &&
 mux f (PipelineLoadHeldWakePins.raw (PipelineLoadHeldWakePins.row q)) (pin q 0%nat 1%nat) (node_at q 1) (late (row q)).
Lemma root_ok:let f:=ResultCheck.cache PipelineLoadHeldLatePins.active in forallb (fun j=>root f (Z.of_nat j)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Section Circuit.
Variables (d st:State) (q code:Z).
Hypotheses (H:observed d st) (U:routed d st) (Q:0<=q<64) (K:LoadHistory.loads code=true).
Hypothesis Field:forall i,(14<=i<18)%nat -> PipelineWriteWinner.target st q i=true ->
 PipelineLoadDirect.fn st i=LoadHistory.funct3 code.
Definition sample n:=PipelineLoadExtract.extract code (word st (id (node_at q n)) mod 2^32).
Definition path n:=PipelineLoadHeldLeaf.delivers (word st (id (pin q n 0%nat))) (sample n).
Lemma widths n:(1<=n<=4)%nat -> atwidth (pin q n 0%nat) 43 /\ atwidth (node_at q n) 32.
Proof.
 intro I. pose proof (proj1 (layout q n Q I)) as V. unfold route in V. rewrite !andb_true_iff in V.
 destruct V as [[[[_ _] A] B] _]. exact (conj (width_ok _ _ _ A) (width_ok _ _ _ B)).
Qed.
Lemma step n:(1<=n<=4)%nat -> (n<>4%nat -> path (S n)) -> path n.
Proof.
 intros I IH.
 pose proof (proj1 (layout q n Q I)) as V. unfold route in V. rewrite !andb_true_iff,Z.eqb_eq in V.
 destruct V as [[[[Eq B] _] _] D]. apply drive_ok in D.
 assert (J:(14<=lane n<18)%nat) by (unfold lane;lia).
 pose proof (PipelineWriteWinner.gate d st q H Q (lane n) J) as G.
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ B)) as C.
 assert (Sync:flag st (id (pin q n 1%nat))=PipelineWriteWinner.target st q (lane n)).
 { rewrite Eq. exact (ReadRoute.bit_value _ _ _ _ G). }
 assert (Ctrl:flag st (id (controller q n))=PipelineWriteWinner.target st q (lane n)).
 { pose proof (PipelineLoadWbd.pins _ Q _ J) as P. unfold PipelineLoadWbd.cert in P. rewrite !andb_true_iff in P.
   destruct (NpcDeepLdIqLsuValid.checked _ J) as [(_&A&_) _].
   exact (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _
    (drive_ok _ _ _ _ (proj2 (proj1 P))) (tap_bit _ _ H _ _ _ A) (PipelineLoadWbd.compare _ _ _ H Q _ J))). }
 rewrite Ctrl in C.
 pose proof (proj2 (Nat.eqb_neq n 0) ltac:(lia)) as NZ.
 apply (PipelineLoadHeldStage.layer d st H U _ _ _ _ (verified q n Q ltac:(lia))
  (fun F=>proj1 (widths (S n) ltac:(lia)))).
 - rewrite Sync,NZ. intro F. rewrite F in C.
   destruct (values _ _ _ _ _ H U Q I K (Field _ J F)) as [W Ready].
   unfold sample.
   destruct (Nat.eqb_spec n 4) as [->|E].
   + rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ true _ 0 ltac:(lia) D C
       (PhysicalPc.get _ _ H _ _ _ _ W) ltac:(split;[lia|reflexivity])). exact Ready.
   + rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ true _ _ ltac:(lia) D C
       (PhysicalPc.get _ _ H _ _ _ _ W) (PhysicalPc.get _ _ H _ _ _ _ (proj2 (widths (S n) ltac:(lia))))). exact Ready.
 - intros E F. rewrite Sync,NZ in F. rewrite F in C. rewrite (proj2 (Nat.eqb_neq _ _) E) in D.
   pose proof (proj2 (layout _ _ Q I)) as A. unfold test in A. cbv zeta in A.
   do 5 (apply andb_prop in A as [A _]).
   pose proof (width_of _ _ _ (drive_ok _ _ _ _ (proj2 (andb_prop _ _ A)))) as W.
   unfold sample.
   rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ false _ _ ltac:(lia) D C
       (PhysicalPc.get _ _ H _ _ _ _ W) (PhysicalPc.get _ _ H _ _ _ _ (proj2 (widths (S n) ltac:(lia))))). exact (IH E).
Qed.
Lemma full:path 1%nat.
Proof. do 4 (apply step;[lia|intro]). lia. Qed.
Lemma redirect:PipelineLoadHeldLate.early st q=true ->
 PipelineLoadHeldWakeBus.source st q=word st (id (node_at q 1)).
Proof.
 intro E. unfold PipelineLoadHeldLate.early in E.
 destruct (widths 1%nat ltac:(lia)) as [N W].
 pose proof (proj1 (forallb_forall _ _) root_ok (Z.to_nat q) ltac:(apply in_seq;lia)) as T.
 cbv beta in T. rewrite Z2Nat.id in T by lia. unfold root,mux in T. rewrite !andb_true_iff in T.
 destruct T as [[G L] D]. unfold PipelineLoadHeldWakeBus.source.
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ G)) as C. rewrite E in C.
 exact (ExLoadResponse.conditional _ _ H _ 32 _ _ _ true _ _ ltac:(lia) (drive_ok _ _ _ _ D) C
   (PhysicalPc.get _ _ H _ _ _ _ W) (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ L))).
Qed.
Lemma valid:PipelineLoadHeldLate.early st q=true -> Z.testbit (word st (PipelineLoadWakePins.ew q)) 32=true ->
 PipelineLoadHeldWakeBus.value st q=PipelineLoadExtract.extract code (PipelineLoadHeldWakeBus.source st q mod 2^32).
Proof.
 intros E V. unfold PipelineLoadHeldLate.early in E.
 pose proof (proj1 (forallb_forall _ _) PipelineLoadWakeSet.root (Z.to_nat q) ltac:(apply in_seq;lia)) as R.
 cbv beta zeta in R. rewrite Z2Nat.id,Z.eqb_eq in R by lia. unfold PipelineLoadWakeSet.ew in R.
 unfold PipelineLoadHeldWakeBus.value. rewrite R in V |- *.
 destruct (widths 1%nat ltac:(lia)) as [N W].
 refine (PipelineLoadHeldStage.layer d st H U _ _ _ _ (verified q 0%nat Q ltac:(lia)) (fun _=>N) _ _ V).
 { rewrite E. discriminate. }
 intros _ _.
 rewrite (redirect E). exact full.
Qed.
End Circuit.
End PipelineLoadHeldEarlyChain.
