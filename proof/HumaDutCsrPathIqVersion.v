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
From Huma Require Import HumaDutCsrPathIqVersionWriter HumaDutStqFastTypeQBDVersion HumaDutStqFastTypeQBDLookup
 HumaDutStqDataVersion HumaDutStqDataFold HumaDutStqDataArch HumaDutStqFastMap HumaDutSpecCommit
 HumaDutSpecLast HumaDutSpecAnchor HumaDutMoveSample.
From Huma Require Import HumaDutCsrPathIqVersionCurrent HumaDutCsrPathIqVersionRestore HumaDutSpecSwitch.
Module CsrPathIqVersion.
Import StqFastTypeQBDVersion CsrPathIqVersionCurrent.
(* A source is tracked by its rename clock and lane, independently of
   physical numbers. A branch recovery follows its saved prefix. *)
Inductive linked env (s:nat->IFF) k i r : nat -> nat -> Prop :=
 | bypass p m u : prior (fst(s p)) m r=Some u ->
   current env s k i r p u -> linked env s k i r p m
 | anchor p m : prior (fst(s p)) m r=None -> prefix (fst(s k)) i r=None ->
   SpecAnchor.sync env s r (Nat.pred p) (Nat.pred k) -> linked env s k i r p m
 | renamed p m q u : prior (fst(s p)) m r=None ->
   SpecAnchor.final_event env s r (Nat.pred p) q ->
   flag (fst(s q)) PhysicalGuard.running=true -> flag (fst(s q)) 89879=false ->
   flag (fst(s q)) 236994=false -> SpecMap.grant (fst(s q)) r=Some u ->
   current env s k i r q u -> linked env s k i r p m
 | repaired p m q t h : prior (fst(s p)) m r=None ->
   SpecAnchor.final_event env s r (Nat.pred p) q ->
   flag (fst(s q)) PhysicalGuard.running=true -> flag (fst(s q)) 89879=false ->
   flag (fst(s q)) 236994=true -> CsrPathIqVersionRestore.saved env s q t h ->
   linked env s k i r t (8-h)%nat -> linked env s k i r p m.
Lemma lookup init env s p r v : DutTrace.legal init env s p -> (0<p)%nat -> 0<r<32 ->
 SpecLast.matches env s r (Nat.pred p) v -> StqFastTypeQBDLookup.mapped (fst(s p)) r=v.
Proof.
 intros L P B M. destruct p;[lia|].
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [G U]].
 pose proof (Capture.capture _ _ _ G U _ _ _ (MoveSample.mapff (Z.to_nat r) ltac:(lia))) as E.
 rewrite Z2Nat.id in E by lia.
 exact (eq_trans E (SpecLast.sound _ _ _ r _ _ L ltac:(lia) M)).
Qed.
Theorem sound init env s k i r p m :
 DutTrace.legal init env s k -> DutTrace.signal (env k) reset_n_id 1 1 ->
 (i<=8)%nat -> 0<r<32 -> (0<p<=k)%nat -> linked env s k i r p m ->
 StqFastTypeQBDVersion.read_at (fst(s p)) m r=snd (StqDataVersion.version (fst(s k)) k i r).
Proof.
 intros L U I B P D. induction D as [p m u Y C|p m Y A S0|p m q u Y T F R V G C|p m q t h Y T F R V S0 _ IH];
 rewrite (rename _ _ _),Y.
 - apply (value _ _ _ _ _ _ _ _ L U I B C). unfold prior in Y. exact (proj2 (find_some _ _ Y)).
 - rewrite (selected _ _ _ _),A. destruct k;[lia|].
   rewrite (StqFastMap.architectural _ _ _ _ _ L B).
   exact (lookup _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(lia)) (proj1 P) B
     (SpecAnchor.sound _ _ _ r _ _ (DutEdge.previous _ _ _ _ L) B S0)).
 - refine (eq_trans _ (value _ _ _ _ _ _ _ _ L U I B C _)).
   + apply (lookup _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(lia)) (proj1 P) B).
     apply (SpecAnchor.unique _ _ _ _ _ _ T). unfold SpecTimeline.event. rewrite F,R,V,G. reflexivity.
   + unfold SpecMap.grant in G. exact (proj2 (find_some _ _ G)).
 - pose proof (proj1 T) as Q. pose proof (proj1 S0) as A.
   refine (eq_trans _ (IH ltac:(lia))).
   apply (lookup _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(lia)) (proj1 P) B).
   apply (SpecAnchor.unique _ _ _ _ _ _ T). unfold SpecTimeline.event. rewrite F,R,V.
   exact (f_equal Some (CsrPathIqVersionRestore.restore _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L ltac:(lia)) B S0)).
Qed.
End CsrPathIqVersion.
