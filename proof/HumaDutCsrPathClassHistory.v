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
Module CsrPathClassHistory.
Import WbRobNonzero WbRobRetained CsrPathLink CsrPathRequest CsrPathAllocation.
Theorem decoded start env s k i :
 DutTrace.legal start env s (S k) -> let old:=fst (s k) in
 Priority.event (env k) (env (S k)) old i -> RobFlags.kind old i=7 ->
 candidate (instruction s k old i)=true /\
 forall t m, allocated_lane s k (RobPhysical.index old i) t m -> WbRobOrdinary.ordinary s t m.
Proof.
 intros L old E K. set (x:=instruction s k old i).
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I & Cursor & _).
 set (n:=RobPhysical.index old i).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (J:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ Cursor I)).
 assert (B:StqFastTypeLink.kind (GprOrigin.source s k i)=7).
 { pose proof (proj1 (proj2 (SqNextReplay.event _ _ _ _ _ L E))) as U.
   destruct k as [|k].
   - destruct E as [_ [Reset _]]. destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & Y & _).
     discriminate (Retire.unique _ _ _ _ _ Reset Y).
   - rewrite <- (StqFastTypeLink.selected _ _ _ _ _ P I),<- U. exact K. }
 assert (NZ:GprOrigin.replay s k n<>0).
 { change (GprOrigin.source s k i<>0). intro Y. rewrite Y in B. discriminate. }
 pose proof (GprOriginCommit.dispatched _ _ _ _ _ L I E (or_introl NZ)) as D.
 change (x=GprOriginMatch.insn (GprOrigin.source s k i)) in D.
 destruct (lifetime _ _ _ _ n P J NZ) as (t&m&A&Run).
 pose proof (GprLastOp.allocated _ _ _ _ n t m P J A NZ) as Alloc.
 change (GprOrigin.source s k i=WbRobOrdinary.packet s t m) in Alloc.
 rewrite Alloc in B,D. rewrite D.
 pose proof (proj1 (proj1 (proj2 A))) as M.
 pose proof (proj1 (proj1 A)) as Bound.
 pose proof (prefix _ _ _ _ t P ltac:(lia)) as At. split.
 - exact (CsrPathClassFlow.sent _ _ _ _ _ At M B).
 - intros u l A2. destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ P A A2) as [<- <-].
   split;[|exact (CsrPathElim.sent _ _ _ _ _ At M B)].
   unfold StqFastTypeLink.kind in B. rewrite B. repeat split.
Qed.
(* The S1 move eliminator requires type 3. For a CSR the port therefore
   follows from the dispatch rank, independently of rd, rs1 and zimm. *)
Definition issue s k old i :=
 RobFlags.kind old i=7 ->
 forall t m, allocated_lane s k (RobPhysical.index old i) t m ->
 forall h, CsrPathLink.relevant s h k ->
 let j:=CsrNormalSlotHistory.last_load s h in
 exists row, GprIqHistory.bound s t j row /\
   GprIqDispatch.placed (fst (s (S t))) m row /\
   pick (fst (s j)) 1 (GprIqLayout.take 0 row)=1.
Lemma routed start env s k i :
 DutTrace.legal start env s (S k) -> let old:=fst (s k) in
 Priority.event (env k) (env (S k)) old i -> issue s k old i ->
 CsrPathAllocation.routed s k old i (instruction s k old i).
Proof.
 intros L old E R K. destruct (decoded _ _ _ _ _ L E K) as [X A].
 split;[exact X|]. intros t m B h V.
 apply (GprIqDispatch.select _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) B (A _ _ B)).
 destruct (R K _ _ B _ V) as (row&U&G&T).
 exists row,0%nat. split;[exact U|]. split;[lia|]. split;[reflexivity|exact (conj G T)].
Qed.
End CsrPathClassHistory.
