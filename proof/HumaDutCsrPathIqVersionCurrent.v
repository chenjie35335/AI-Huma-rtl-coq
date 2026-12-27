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
Module CsrPathIqVersionCurrent.
Import StateNextStep StateNextCondition StateNextTimeline CsrPathIqVersionWriter StqFastTypeQBDVersion.
Definition prefix st i r:=find (hit st r) (newest i).
Definition prior st m r:=find (SpecMap.hit st r) (newest m).
Lemma selected st k i r : snd (StqDataVersion.version st k i r)=
 match prefix st i r with Some h=>Prf.preg st h|None=>StqDataArch.tag_at st r end.
Proof.
 induction i as [|h IH];[reflexivity|]. unfold prefix. cbn [StqDataVersion.version newest find].
 change (StqDataFold.hit st h r) with (hit st r h). destruct (hit _ _ _);[reflexivity|exact IH].
Qed.
Lemma rename st m r:read_at st m r=
 match prior st m r with Some j=>SpecTimeline.allocation st j |None=>StqFastTypeQBDLookup.mapped st r end.
Proof.
 induction m as [|j IH];[reflexivity|]. unfold prior. cbn [read_at newest find].
 destruct (SpecMap.hit _ _ _);[reflexivity|exact IH].
Qed.
Lemma member i h:In h (newest i) -> (h<i)%nat.
Proof. induction i;[contradiction|]. intros [Y|Y];[lia|specialize (IHi Y);lia]. Qed.
Definition current env (s:nat->IFF) k i r p m:=
 match prefix (fst(s k)) i r with
 | Some h=>writer env s k h p m
 | None=>exists q h,(q<k)%nat /\ SpecCommit.quiet env s r q (Nat.pred k) /\
       word (env q) reset_n_id=1 /\ winner (fst(s q)) r=Some h /\ writer env s q h p m
 end.
Theorem value init env s k i r p m:
 DutTrace.legal init env s k -> DutTrace.signal (env k) reset_n_id 1 1 -> (i<=8)%nat -> 0<r<32 ->
 current env s k i r p m -> SpecMap.hit (fst(s p)) r m=true ->
 SpecTimeline.allocation (fst(s p)) m=snd (StqDataVersion.version (fst(s k)) k i r).
Proof.
 intros L U I B C H. rewrite selected. unfold current in C.
 destruct (prefix _ _ _) as [h|] eqn:W.
 - unfold prefix in W. apply find_some in W as [M F]. apply member in M.
   exact (from_hit _ _ _ _ h r p m L ltac:(lia) U F C H).
 - destruct C as (q&h&Q&D&F&A&Y). destruct k as [|k];[lia|].
   rewrite (StqFastMap.architectural _ _ _ _ _ L B),(SpecCommit.preserved env s r k q ltac:(lia) D).
   assert (T:word (env (S q)) reset_n_id=1).
   { destruct (Nat.eq_dec q k) as [->|N].
     - unfold word. rewrite (proj2 U). reflexivity.
     - exact (proj1 (D (S q) ltac:(cbn;lia))). }
   pose proof (WbRobRetained.prefix _ _ _ _ (S q) L ltac:(lia)) as P.
   rewrite (proj2 (SpecCommit.writes _ _ _ _ _ _ P F T A)).
   unfold winner in A. apply find_some in A as [M X]. apply member in M.
   exact (from_hit _ _ _ _ h r p m (DutEdge.previous _ _ _ _ P) M (SpecCommit.running _ _ _ _ (DutEdge.previous _ _ _ _ P) F) X Y H).
Qed.
End CsrPathIqVersionCurrent.
