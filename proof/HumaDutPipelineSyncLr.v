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
From Huma Require Import HumaDutCsrPathClassRaw HumaDutCsrPathRequest.
From Huma Require Import HumaDutPipelineDut HumaDutPipelineRob HumaDutCsrPathMark HumaDutCsrPathMarkDecode.
Import PipelineDut.
From Huma Require Import HumaDutPipelineSeipRaw HumaDutPipelineSeipKnownBus.
From Huma Require Import HumaDutPipelineIllegalRaw HumaDutPipelineIllegalFlow.
From Huma Require Import HumaDutStqFastTypeRetire HumaDutGprPositive HumaDutLdEnable HumaDutPriority HumaDutRobDonePhysical.
From Huma Require Import HumaDutPipelineIllegalTrace HumaDutPipelineIllegalEdge HumaDutPipelineEncodingGap HumaDutFrontRetired HumaDutStqFastTypeQNoA HumaDutStqFastTypeQBOrigin HumaDutWbRobGeneration HumaDutStqFastTypeQRank HumaDutStqFastTypeQIssue HumaDutCsrPathIqAmoRaw HumaDutCsrPathIqAmoKind HumaDutPipelineClosure HumaDutCsrPathIqPaid HumaDutSharedIssue HumaDutNpcDeepJalIbAgeGeneration HumaDutNpcDeepLifeAllocate.
From Huma Require Import HumaDutCsrPathIqAmoAddr HumaDutStqFastTypeQOpClass HumaDutStqFastTypeQOpLink HumaDutStqFastTypeQOrigin HumaDutStq HumaDutGprOpPins.
From Huma Require Import HumaDutPipelineIrqAdmits HumaDutIrqExact HumaDutPipelineAccess HumaDutPipelineTrapEvent
 HumaDutPipelinePrivGap HumaDutPipelineReturnGap HumaDutPipelineSeipRoute HumaDutStqFastTypeStore
 HumaDutPipelineStable HumaDutPipelineFetchDirect HumaDutPipelineBranchLow HumaDutPipelineBranch
 HumaDutPipelineSv32Store HumaDutPipelineSv32Load HumaDutStqStaMode HumaDutStqProtocol HumaDutPipelineDataExact HumaDutPipelineDataEffective.
From Huma Require Import HumaDutPipelineMajorRaw.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutRobDoneEnqueue.
Module PipelineSyncLr.
Module Kd:=PipelineIllegalFlow.
Import GprPositiveFlow GprPositiveOp MatchPipe MatchDecodeBus MatchExtract GprOrigin GprOriginCert.
Module Fault := StqFastTypeFault.
Module Op:=GprOpFlow.

Section Atom.
Import WbRobMask GprPositivePins.
Definition valid (o:option nat) x fn:=match o with Some _=>StqWrite.cut fn 2 5=2 -> bitSlice x 27 32=2|None=>True end.
Lemma raw_ok d st i:observed d st -> (i<8)%nat ->
 valid (Some O) (fst (fst (queued st i))) (slice st (single (Op.raw Op.Fn7 i)) 7).
Proof.
 intros H I. set (x:=StqFastTypePins.port i). set (q:=StqFastTypeTree.queue x). pose proof (StqFastTypePins.each i I) as S.
 destruct S as (Q&_&A&_). fold x q in Q,A.
 assert (V:PhysicalGuard.read d st (id (StqFastTypeTree.valid x)) (StqFastTypeEval.accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K R].
   apply (compute _ _ H _ _ _ _ _ _ A). fold q.
   unfold ev,RV.resize,RV.cast,StqFastTypeEval.accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K) as [b Z]. rewrite Z. destruct b;reflexivity. }
 destruct (GprOpPins.verified _ I) as (_&_&_&_&_&P).
 assert (Y:bitSlice (cut (word st (queue_key i)) 11 32) 27 32=pick st 5 (t q 43 38)).
 { rewrite <-(proj1 (GprLastNormal.ids _ I)).
   exact (nested _ 11 32 27 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
 change (StqWrite.cut (StqWrite.cut (word st (Op.raw Op.Fn7 i)) 0 7) 2 5=2 ->
         bitSlice (cut (word st (queue_key i)) 11 32) 27 32=2).
 rewrite Y. destruct (StqFastTypeEval.accepts st q).
 - intros E. destruct (Z.eq_dec (pick st 5 (t q 43 38)) 2) as [G|G];[assumption|].
   exact (False_rect _ (CsrPathIqAmoRaw.func _ _ _ _ _ H Q P V G E)).
 - destruct (GprPositiveOp.piece_value _ _ H _ Q 36 7 ltac:(lia) ltac:(lia) ltac:(lia)) as [N7 E7].
   assert (A0:word st (Op.raw Op.Fn7 i)=0).
   { apply (MatchFtqBus.same d st _ 7 _). split;[cbn;lia|].
     fold x q in P. apply (compute _ _ H _ _ _ _ _ _ P).
     apply Pack.resize_same;[lia|cbn;lia|]. unfold ev,StqFastTypeTree.band,GprPositiveMask.spread7,op,node,join,RV.cast.
     cbn [evalExpr sfbits]. unfold ev in E7. unfold PhysicalGuard.read in V. rewrite E7,V.
     change (value 7 (Z.land (pick st 7 (t q 43 36) mod 2^7 mod 2^7) 0)=value 7 0).
     now rewrite Z.land_0_r. }
   rewrite A0. discriminate.
Qed.
End Atom.
Lemma decoded_ok start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
  let st:=fst (s (S j)) in valid (MatchPipeEdge.decode_time env s (S j)) (fst (fst (decoded st i))) (Op.db Op.Fn7 st i).
Proof.
  intros L I. cbv zeta. pipeline_stage j L k Prev take_decode.

    rewrite (Op.latchD _ _ _ _ _ Op.Fn7 L I);
    pose proof (MatchPipeEdge.decode _ _ _ _ _ L I) as D;unfold MatchReplay.at_cycle in D;rewrite D.
  cbn [MatchPipeEdge.decode_time MatchPipeEdge.rename_time]. unfold MatchReplay.at_cycle. pipeline_cases Prev j Hold Logic.I.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (raw_ok _ _ _ H I).
 - exact (Hold eq_refl).
Qed.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
  let z:=word (fst(s j)) (in_key i) in valid (MatchPipeEdge.rename_time env s (S j)) (GprOriginMatch.insn z) (Op.wb Op.Fn7 (fst(s j)) i).
Proof.
  intros L I. set (st:=fst (s j)).
  change (valid (MatchPipeEdge.rename_time env s (S j)) (fst (fst (MatchLatch.packet (word st (in_key i))))) (Op.wb Op.Fn7 st i)).
  unfold st. clear st. pipeline_stage j L k Prev take_rename.
    rewrite (input_rename _ _ _ _ _ L I),(Op.dispatch _ _ _ _ _ Op.Fn7 L I).
  cbn [MatchPipeEdge.decode_time MatchPipeEdge.rename_time]. unfold MatchReplay.at_cycle. pipeline_cases Prev j Hold Logic.I.
 - exact (decoded_ok _ _ _ _ _ L I).
 - specialize (Hold eq_refl).
    rewrite (Op.latchR _ _ _ _ _ Op.Fn7 L I).
    pose proof (MatchPipeEdge.rename _ _ _ _ _ L I) as A. unfold MatchReplay.at_cycle in A. rewrite A.
    exact Hold.
Qed.

Lemma funct init env s j t m:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 (S t<j)%nat -> RobEnqueue.active (fst(s(S t))) m ->
 StqFastTypeQOrigin.kind (fst(s(S t))) m=18 ->
 bitSlice (GprOriginMatch.insn (word (fst(s t)) (in_key m))) 27 32=2.
Proof.
 intros P NoA Jt V Ty. pose proof (proj1 V) as M.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) P ltac:(lia)) as Lt.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ Lt ltac:(lia) V) as (a&X&_).
 pose proof (sent _ _ _ _ _ (DutEdge.previous _ _ _ _ Lt) M) as U.
 rewrite X in U. apply U.
 destruct (Z.eq_dec (StqWrite.cut (Op.wb Op.Fn7 (fst(s t)) m) 2 5) 2) as [D|D];[exact D|].
 exfalso. destruct (Frame.at_edge _ _ _ _ Lt) as [d H].
 refine (NoA (S t) m ltac:(lia) V _ Ty).
 rewrite (StqFastTypeQOpClass.request _ _ _ H V),Ty.
 assert (Y:StqFastTypeQOpLink.lane (fst(s(S t))) m=GprOpFlow.wb Op.Fn7 (fst(s t)) m).
 { destruct (DutEdge.at_edge _ _ _ _ Lt) as [z [G B]].
   destruct (GprOpFlow.layout Op.Fn7 m M) as (_&_&_&_&_&_&R).
   pose proof (Capture.capture _ _ _ G B _ _ _ R) as O.
   rewrite (proj1 (proj2 (StqFastTypeQOpClass.wiring _ _ M))).
   assert (E:Stq.id (StqFastTypeQOpClass.fieldpin m)=GprOpFlow.ren Op.Fn7 m) by (do 8 (destruct m;[reflexivity|]);lia).
   rewrite E. exact O. }
 rewrite Y,(proj2 (Z.eqb_neq _ _) D). reflexivity.
Qed.
End PipelineSyncLr.
