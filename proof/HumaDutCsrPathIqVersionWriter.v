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
From Huma Require Import HumaDutStqFastTypeQBDSample HumaDutStateNextFresh HumaDutStateNextSource HumaDutStateNextInput HumaDutSpecMap HumaDutSpecZero HumaDutSpecTimeline.
Module CsrPathIqVersionWriter.
Import StqFastTypeQBDSample WbRobRetained WbRobNonzero.
Definition writer env (s:nat->IFF) k h p m :=
 exists t r, allocated_lane s k (RobPhysical.index (fst(s k)) h) t m /\ sampling env s (S t) m r p.
Lemma enabled d st i r:observed d st -> (i<8)%nat -> SpecMap.hit st r i=true ->
 StateNextInput.disabled st i=false.
Proof.
 intros H I.
 destruct (SpecZero.checked i I) as (D&M&F&A&B&C&_).
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ D (tap_bit _ _ H _ _ _ (width_of _ _ _ M)) (SpecZero.invert_fp _ _ _ H F C)) as R.
 unfold SpecMap.hit. rewrite (ReadRoute.bit_value _ _ _ _ R).
 assert (Y:id (SpecZero.fpbit (SpecZero.port i))=id (StateNextFresh.fp (StateNextFresh.port i)))
    by (do 8 (destruct i;[reflexivity|]);lia).
 rewrite Y. intros X. apply andb_prop in X as [X _]. apply andb_prop in X as [_ X]. now apply negb_true_iff in X.
Qed.
Import StateNextSource StateNextInput.
Lemma forward start env s t m p :
 DutTrace.legal start env s t -> (m<8)%nat ->
 StateNextSource.selected env s m t p ->
 WbRobOwned.rename s t m=SpecTimeline.allocation (fst (s p)) m.
Proof.
 intros L I T. change (fst (packet (fst (s t)) m)=SpecTimeline.allocation (fst (s p)) m).
 induction t as [|t IH];[destruct T as [B _];lia|].
 destruct T as (B & R & A & D & W).
 rewrite (update _ _ _ _ _ L I). destruct (Nat.eq_dec p (S t)) as [->|N].
 - rewrite R,A. unfold StateNextInput.result. rewrite D. reflexivity.
 - destruct (W (S t) ltac:(lia)) as [X Y]. rewrite X,Y,(hold _ _ _ _ _ L I).
   apply (IH (DutEdge.previous _ _ _ _ L)).
   split;[lia|]. refine (conj R (conj A (conj D _))). intros k K. apply W. lia.
Qed.
Lemma recorded init env s k n t m:
 DutTrace.legal init env s k -> (n<128)%nat -> allocated_lane s k n t m ->
 (forall q,(S t<=q<k)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 recorded_tag (fst(s k)) n=WbRobOwned.rename s t m.
Proof.
 intros L N [[T [A U]] I] R. unfold unallocated in U.
 induction k as [|k IH];[lia|].
 destruct (Nat.eq_dec k (S t)) as [->|E].
 - destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   destruct (WbRobEnqueue.selected _ _ _ _ H N I) as [B C].
   rewrite (WbRobOwner.at_alloc _ _ _ _ _ L N B),(R (S t) ltac:(lia)),C. reflexivity.
 - rewrite (WbRobTag.capture _ _ _ _ _ L N (U k ltac:(lia))), (R k ltac:(lia)).
   apply (IH (DutEdge.previous _ _ _ _ L));[lia|intros;apply U;lia|intros;apply R;lia].
Qed.
Theorem from_hit init env s k h r p m :
 DutTrace.legal init env s k -> (h<8)%nat -> DutTrace.signal (env k) reset_n_id 1 1 ->
 StateNextCondition.hit (fst(s k)) r h=true -> writer env s k h p m -> SpecMap.hit (fst(s p)) r m=true ->
 SpecTimeline.allocation (fst(s p)) m=Prf.preg (fst(s k)) h.
Proof.
 intros P I Reset W (t&b&A&Samp) Hit.
 destruct k as [|k].
 { destruct P as (a1&a2&a3&a4&_&_&_&_&_&Z&_). discriminate (Retire.unique _ _ _ _ _ Reset Z). }
 set (st:=fst(s(S k))) in *. set (n:=RobPhysical.index st h) in *.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (RobCursor.on_trace _ _ _ _ P) as V.
 assert (N:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ V I)).
 pose proof (GprOrigin.read _ _ _ _ _ GprOriginCert.Address P I) as Read.
 change (Dest.dest st h=GprOrigin.get (GprOrigin.replay s (S k) n) GprOriginCert.Address) in Read.
 assert (NZ:GprOrigin.replay s (S k) n<>0).
 { intro Z. rewrite Z in Read. change (Dest.dest st h=0) in Read.
   unfold StateNextCondition.hit,Dest.write in W. rewrite Read in W. destruct (_=?1);discriminate. }
 destruct (CsrPathAllocation.lifetime _ _ _ _ n P N NZ) as (t'&m'&A'&R).
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ P A' A) as [-> ->].
 rewrite (slot_tag d st _ H V I). fold n. unfold st. rewrite (recorded _ _ _ _ _ _ _ P N A R).
 pose proof (proj1 (proj1 A)) as T. pose proof (proj1 (proj1 (proj2 A))) as M.
 destruct Samp as (B&Y&Q&_&Keep&_).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p P ltac:(lia))) as [e G].
 symmetry. apply (forward _ _ _ _ m p (prefix _ _ _ _ t P ltac:(lia)) M).
 split;[lia|]. refine (conj Y (conj Q (conj (enabled _ _ _ _ G M Hit) _))). intros;apply Keep;lia.
Qed.
End CsrPathIqVersionWriter.
