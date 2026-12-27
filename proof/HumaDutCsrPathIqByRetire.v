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
From Huma Require Import HumaDutCsrNormalBuffer HumaDutCsrNormalHistory HumaDutCsrPathAllocation HumaDutCsrPathIqZeroIssue HumaDutCsrPathPrf HumaDutCsrPathSource HumaDutCsrPathRs1.
From Huma Require Import HumaDutCsrPathIqByIssue HumaDutCsrPathIqByVersion HumaDutCsrPathIqFpFlow
 HumaDutCsrPathIqEnRoute HumaDutStqFastTypeQBDVersion HumaDutStqFastTypeQBDSample HumaDutStqFastTypeQBOrigin HumaDutCsrPathIqSrcRead.
Module CsrPathIqByRetire.
Import WbRobRetained CsrPathLink CsrPathRequest CsrPathAllocation StqFastTypeQBDSample StqFastTypeQBDVersion.
Definition physical env s k old i x st :=
 CsrNormalSlotFields.incoming st 125 1=1 /\
 exists t m r p,WbRobNonzero.allocated_lane s k (RobPhysical.index old i) t m /\
 sampling env s (S t) m r p /\
 CsrPathPrf.tag st=read_at (fst(s p)) m (bitSlice x 15 20).
Theorem read start env s k i h :
 DutTrace.legal start env s (S k) -> let old:=fst (s k) in
 Priority.event (env k) (env (S k)) old i -> LdEnable.trap old=false ->
 RobFlags.kind old i=7 -> CsrPathLink.relevant s h k ->
 let x:=instruction s k old i in candidate x=true -> CsrPathAllocation.origin s k old i ->
 physical env s k old i x (CsrPathLink.src s h).
Proof.
 intros L old E Trap K V x X O.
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
 change (instruction s k old i=GprOriginMatch.insn (GprOrigin.source s k i)) in D.
 pose proof (GprPositive.no_fault _ _ _ _ _ P I (StqFastTypeRetire.clean _ _ _ _ _ L I E Trap)) as F.
 destruct (lifetime _ _ _ _ n P J NZ) as (t&m&A&Run).
 pose proof (GprLastOp.allocated _ _ _ _ n t m P J A NZ) as Alloc.
 change (GprOrigin.source s k i=WbRobOrdinary.packet s t m) in Alloc.
 rewrite Alloc in D,B,F. fold x in D.
 pose proof (O _ _ A h V) as G.
 set (j:=CsrNormalSlotHistory.last_load s h).
 assert (JJ:(j<=k)%nat).
 { assert (Q:forall u, (CsrNormalSlotHistory.last_load s u<=u)%nat).
   { induction u as [|u IH];[reflexivity|]. cbn [CsrNormalSlotHistory.last_load].
     destruct (CsrNormalSlotMux.load _);lia. }
   exact (Nat.le_trans _ _ _ (Q h) (Nat.lt_le_incl _ _ (proj1 (proj1 V)))). }
 pose proof (prefix _ _ _ _ j P JJ) as T.
 pose proof (GprIqGrant.select _ _ _ _ _ _ _ T G) as R.
 assert (S0:(S t<=j)%nat) by (destruct R as (u&p&l&[U _]&_);fold j in U;lia).
 pose proof (proj1 (proj1 (proj2 A))) as M.
 pose proof (prefix _ _ _ _ (S t) T S0) as U. pose proof (proj1 (proj2 A)) as Active.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ m U ltac:(lia) Active) as (r&Z&_).
 destruct (StqFastTypeQBDSample.held _ _ _ _ _ _ U M Z) as (p&W&_).
 pose proof (CsrPathIqByIssue.issued _ _ _ _ _ _ _ _ _ T Active W (fun q B=>Run q ltac:(lia)) G) as Tag.
 pose proof (proj1 (proj2 (proj2 (CsrPathIqSrcRead.issued _ _ _ t m j 16304 T M (fun q B=>Run q ltac:(lia)) G)))) as En.
 split;[exact (eq_trans En (CsrPathIqEnRoute.sent _ _ _ _ _ U M B F))|].
 exists t,m,r,p. refine (conj A (conj W _)).
 pose proof (proj1 W) as Clock. destruct p;[lia|].
 pose proof (CsrPathIqFpFlow.decoded _ _ _ _ m CsrPathIqFpFlow.A (prefix _ _ _ _ (S p) U ltac:(lia)) M) as Q.
 change (CsrPathIqByVersion.floating (fst(s(S p))) m=false) in Q. cbv zeta in Tag. rewrite Q in Tag.
 pose proof (proj1 (CsrNormalImmediate.instruction _ (proj1 (code x) X))) as Op.
 change (StqWrite.cut x 0 7=115) in Op. rewrite StqWrite.cut_zero in Op by lia.
 rewrite D in Op |- *. rewrite (CsrPathIqByIssue.address _ _ _ _ _ _ _ U M W Op F) in Tag. exact Tag.
Qed.
End CsrPathIqByRetire.
