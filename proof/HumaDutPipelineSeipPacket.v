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
From Huma Require Import HumaDutPipelineSeipRoute HumaDutStqFastTypeQNoA HumaDutStqFastTypeQNoAVector HumaDutCsrPathAllocation.
Module PipelineSeipPacket.
Import WbRobNonzero WbRobRetained CsrPathLink CsrPathRequest CsrPathAllocation.
Lemma clear start env s k i :
 DutTrace.legal start env s (S k) -> let old:=fst (s k) in
 Priority.event (env k) (env (S k)) old i ->
 let x:=instruction s k old i in
 RobFlags.kind old i=7 -> candidate x=true ->
 let n:=RobPhysical.index old i in
 GprOrigin.replay s k n<>0 /\ StqFastTypeLink.kind (GprOrigin.source s k i)=7 /\ MatchRead.robid old i=Z.of_nat n /\
 x=GprOriginMatch.insn (GprOrigin.source s k i) /\
 StqFastTypeQNoA.blocked (GprOrigin.source s k i)=0.
Proof.
 intros L old E x K X.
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
 assert (Tag:MatchRead.robid old i=Z.of_nat n).
 { destruct k;[contradiction|]. exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P I)
     (GprOriginLink.retained _ _ _ _ n P J NZ)). }
 pose proof (GprOriginCommit.dispatched _ _ _ _ _ L I E (or_introl NZ)) as D.
 change (x=GprOriginMatch.insn (GprOrigin.source s k i)) in D.
 destruct (lifetime _ _ _ _ n P J NZ) as (t&m&A&Run).
 pose proof (GprLastOp.allocated _ _ _ _ n t m P J A NZ) as Alloc.
 change (GprOrigin.source s k i=WbRobOrdinary.packet s t m) in Alloc.
 split;[exact NZ|]. split;[exact B|]. split;[exact Tag|]. split;[exact D|].
 rewrite Alloc in D,B.
 assert (F:StqFastTypeQNoA.blocked (WbRobOrdinary.packet s t m)=0).
 { assert (Y:StqFastTypeQNoA.obey (WbRobOrdinary.packet s t m)).
   { exact (StqFastTypeQNoA.sent _ _ _ _ _ (prefix _ _ _ _ t P ltac:(pose proof (proj1 (proj1 A));lia))
       (proj1 (proj1 (proj2 A)))). }
   unfold StqFastTypeQNoA.obey,StqFastTypeQNoA.safe in Y.
   assert (Op:GprOriginMatch.insn (WbRobOrdinary.packet s t m) mod 128=115).
   { rewrite <-D. destruct (Z.eq_dec (x mod 128) 115) as [Y0|Z0];[exact Y0|].
     rewrite (PipelineSeipRoute.opcode x Z0) in X. discriminate. }
   rewrite Op in Y. destruct (Y ltac:(unfold StqFastTypeQNoAVector.other;lia)) as [_ Stop].
   destruct (Z.eqb_spec (StqFastTypeQNoA.blocked (WbRobOrdinary.packet s t m)) 0);[assumption|].
   specialize (Stop eq_refl). congruence. }
 rewrite Alloc. exact F.
Qed.
Lemma single start env s k i h :
 DutTrace.legal start env s (S k) -> let old:=fst (s k) in
 Priority.event (env k) (env (S k)) old i ->
 let x:=instruction s k old i in
 RobFlags.kind old i=7 -> CsrPathLink.relevant s h k -> candidate x=true ->
 (forall t m, allocated_lane s k (RobPhysical.index old i) t m ->
  GprIqGrant.route s t m (CsrNormalSlotHistory.last_load s h) 16304) ->
 CsrNormalIssue.rob (src s h)=MatchRead.robid old i /\ fields (src s h) x.
Proof.
 intros L old E x K V X O.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I & Cursor & _).
 set (n:=RobPhysical.index old i).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (J:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ Cursor I)).
 destruct (clear _ _ _ _ _ L E K X) as (NZ&B&Tag&D&F).
 fold x in D. fold old n in NZ,Tag.
 destruct (lifetime _ _ _ _ n P J NZ) as (t&m&A&Run).
 pose proof (GprLastOp.allocated _ _ _ _ n t m P J A NZ) as Alloc.
 change (GprOrigin.source s k i=WbRobOrdinary.packet s t m) in Alloc.

 rewrite Alloc in B,D,F.
 pose proof (O _ _ A) as G.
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
 pose proof (CsrPathDispatch.mapped _ _ _ _ _ _ T S0 M (fun v W=>Run v ltac:(lia)) R) as Y.
 destruct (CsrPathRename.read start env s t m (fst (s j)) x (prefix _ _ _ _ (S t) T S0)
  M (proj1 (code x) X) (eq_sym D) F B Y) as [Address Data].
 split;[rewrite Tag;exact (eq_trans Address (proj2 (proj2 A)))|exact Data].
Qed.
End PipelineSeipPacket.
