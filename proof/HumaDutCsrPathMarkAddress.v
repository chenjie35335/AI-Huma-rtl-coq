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
From Huma Require Import HumaDutTrapPriority HumaDutBankRead HumaDutCsrPathSerialLive.
From Huma Require Import HumaDutWbRobExpected HumaDutWbRobCapture HumaDutCsrPathProgress.
From Huma Require Import HumaDutCsrPathCompletion HumaDutCsrPathGroup HumaDutCsrPathGroupFlow
 HumaDutCsrPathGroupElim.
From Huma Require Import HumaDutCsrPathMarkReplay HumaDutCsrPathMarkLookup HumaDutCsrPathGroupDone HumaDutCsrPathDenied HumaDutStoreRetirement HumaDutLoadFetch.
Module CsrPathMarkAddress.
Import CsrPathRequest.
Theorem effect init env s k :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let st:=fst(s(S k)) in
 let i:=Slots.slot (env(S k)) in let x:=instruction s k old i in
 Priority.event (env k) (env (S k)) old i -> CsrIrq.arbitration old st ->
 (CsrIrq.taken old=false -> PhysicalChecker.matching old st i) ->
 LdEnable.trap old=false -> RobFlags.kind old i=7 ->
 GprOrigin.destination (GprOrigin.source s k i) (RobFlags.exceptions old i) (CsrIrq.taken old)=GprAddr.rd st x.
Proof.
 intros L old st i x E C M N K.
 destruct (RobPhysical.event _ _ _ _ _ L E) as [I _].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (B:StqFastTypeLink.kind (GprOrigin.source s k i)=7).
 { pose proof (proj1 (proj2 (SqNextReplay.event _ _ _ _ _ L E))) as U.
   destruct k as [|k].
   - destruct E as [_ [Reset _]]. destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & Y & _).
     discriminate (Retire.unique _ _ _ _ _ Reset Y).
   - rewrite <- (StqFastTypeLink.selected _ _ _ _ _ P I),<- U. exact K. }
 pose proof (StqFastTypeRetire.clean _ _ _ _ _ L I E N) as Ex. fold old in Ex.
 pose proof (GprPositive.no_fault _ _ _ _ _ P I Ex) as Fault.
 pose proof (CsrPathMarkReplay.row _ _ _ _ (RobPhysical.index old i) P B Fault) as F.
 pose proof (GprPositiveAddress.effect (GprOrigin.source s k i) (RobFlags.exceptions old i) (CsrIrq.taken old) F) as A.
 rewrite A,Ex,(proj1 (proj1 (orb_false_iff _ _) N)).
 pose proof (proj1 (CsrPathClassHistory.decoded _ _ _ _ _ L E K)) as X. fold old x in X.
 pose proof (StoreRetirement.active _ _ _ _ L E) as Active.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (CsrPathDenied.normal _ _ H _ Active C N)) as Acc. fold st in Acc.
 pose proof (LoadFetch.fetch _ _ _ _ L Active) as Fetch. fold st i in Fetch.
 pose proof (CsrPathRequest.retired _ _ _ _ L Active C M Acc) as Origin. fold old st i x in Origin.
 rewrite Acc,Origin in Fetch.
 assert (Z:x=GprOriginMatch.insn (GprOrigin.source s k i)).
 { apply (GprOriginCommit.dispatched _ _ _ _ _ L I E).
   left. intro W. rewrite W in B. discriminate. }
 cbn [orb]. rewrite <-Z,<-Fetch.
 symmetry. apply (CsrPathMarkLookup.address _ _ _ _ L Active C N). fold st. rewrite Fetch.
 exact (proj1 (code x) X).
Qed.
Theorem address init env s k :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let st:=fst(s(S k)) in
 let i:=Slots.slot (env(S k)) in let x:=instruction s k old i in
 Priority.event (env k) (env (S k)) old i -> CsrIrq.arbitration old st ->
 (CsrIrq.taken old=false -> PhysicalChecker.matching old st i) ->
 LdEnable.trap old=false -> candidate x=true ->
 CsrPathGroupDone.contract env s k (RobPhysical.index old i) ->
 GprOrigin.destination (GprOrigin.source s k i) (RobFlags.exceptions old i) (CsrIrq.taken old)=GprAddr.rd st x.
Proof.
 intros L old st i x E C M N X G. apply (effect _ _ _ _ L E C M N).
 pose proof (CsrPathGroupDone.fires _ _ _ _ _ L E N X G) as F.
 destruct (CsrPathProgress.witnessed _ _ _ _ (DutEdge.previous _ _ _ _ L) F) as (h&V&R).
 exact (proj1 (CsrPathSerialLive.trace _ _ _ _ _ _ L E V R)).
Qed.
(* Address assertions can be discharged independently of PRF completion. *)
Theorem needs init env s k n :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let st:=fst(s(S k)) in
 let i:=Slots.slot (env(S k)) in
 Priority.event (env k) (env (S k)) old i -> CsrIrq.arbitration old st ->
 (CsrIrq.taken old=false -> PhysicalChecker.matching old st i) ->
 LdEnable.trap old=false -> RobFlags.kind old i=7 -> GprAddr.needs old st i n.
Proof.
 intros L old st i E C M N K.
 apply GprPositive.needs.
 pose proof (StoreRetirement.active _ _ _ _ L E) as A.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (CsrPathDenied.normal _ _ H _ A C N)) as Acc.
 pose proof (CsrPathRequest.retired _ _ _ _ L A C M Acc) as Y.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I,Y.
 rewrite (FetchLine.previous _ _ _ _ _ L I) in Y. fold old st i in Y. rewrite Y.
 pose proof (effect _ _ _ _ L E C M N K) as Eff. fold old st i in Eff. rewrite <- Eff.
 destruct k as [|k];[exfalso;exact (CsrPathCommit.positive _ _ _ _ L E eq_refl)|].
 exact (GprOrigin.exact_destination _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I).
Qed.
End CsrPathMarkAddress.
