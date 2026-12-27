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
From Huma Require Import HumaDutPipelineFenceRaw HumaDutStqFastTypeLink HumaDutSqNextReplay
 HumaDutCsrPathCommit HumaDutFenceNextFetch HumaDutFenceNextSlot HumaDutFenceNextDenied HumaDutPclenDecode.
From Huma Require Import HumaDutPipelineTrapRaw HumaDutGprPermit HumaDutTrapEffects
 HumaDutRobWrite HumaDutRobDonePort HumaDutSqNextFields HumaDutSqNextEntries HumaDutRobDoneCursor.
Module PipelineTrapDecoder.
Module Kd:=CsrPathFlow.
Import MatchPipe MatchDecodeBus MatchExtract GprOrigin GprOriginCert.
Module En:=GprPermitFlow.
Definition safe (_:Z) k e := k=10 -> e=0.
Definition obey z := safe (GprOriginMatch.insn z) (cut z 109 5) (get z Permit).
Lemma raw_ok d st i:observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (slice st (single (Kd.raw Kd.Kind i)) 5)
    (slice st (single (En.raw i)) 1).
Proof.
 intros H I K. destruct (GprPermit.ids _ I) as [_ P]. destruct (GprLastNormal.ids _ I) as [_ Q].
 change (cut (word st (StqFastTypeFlow.raw i)) 0 5=10) in K. rewrite <-Q in K.
 change (cut (word st (En.raw i)) 0 1=0).
 rewrite <-P,(PipelineTrapRaw.typed _ _ _ H I K). reflexivity.
Qed.
Lemma zero:safe 0 0 0.
Proof. discriminate. Qed.
Lemma decoded_ok start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
  let st:=fst (s (S j)) in safe (fst (fst (decoded st i))) (Kd.db Kd.Kind st i) (En.db st i).
Proof.
  intros L I. cbv zeta. pipeline_stage j L k Prev take_decode.

    rewrite (Kd.latchD _ _ _ _ _ Kd.Kind L I),(En.latchD _ _ _ _ _ L I);
    pose proof (MatchPipeEdge.decode _ _ _ _ _ L I) as D;unfold MatchReplay.at_cycle in D;rewrite D.
  pipeline_cases Prev j Hold zero.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (raw_ok _ _ _ H I).
 - exact (Hold eq_refl).
Qed.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
  obey (word (fst (s j)) (in_key i)).
Proof.
  intros L I. set (st:=fst (s j)).
  change (safe (fst (fst (MatchLatch.packet (word st (in_key i))))) (Kd.wb Kd.Kind st i) (En.wb st i)).
  unfold st. clear st. pipeline_stage j L k Prev take_rename.
    rewrite (input_rename _ _ _ _ _ L I),(Kd.dispatch _ _ _ _ _ Kd.Kind L I),(En.dispatch _ _ _ _ _ L I).
  pipeline_cases Prev j Hold zero.
 - exact (decoded_ok _ _ _ _ _ L I).
 - specialize (Hold eq_refl).
    rewrite (Kd.latchR _ _ _ _ _ Kd.Kind L I),(En.latchR _ _ _ _ _ L I).
    pose proof (MatchPipeEdge.rename _ _ _ _ _ L I) as A. unfold MatchReplay.at_cycle in A. rewrite A.
    exact Hold.
Qed.
Lemma row start env s j n : DutTrace.legal start env s j -> obey (replay s j n).
Proof.
  assert (Z:obey 0) by exact zero.
  exact (PipelineRob.row start env s j n obey Z (sent start env s)).
Qed.
Lemma kind init env s j i:
 DutTrace.legal init env s (S j) -> (i<8)%nat ->
 RobFlags.kind (fst(s(S j))) i=StqFastTypeLink.kind (GprOrigin.source s (S j) i).
Proof.
 intros L I. set (st:=fst(s(S j))). set (a:=RobPhysical.index st i).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (RobCursor.on_trace _ _ _ _ L) as V.
 pose proof (RobPhysical.read d st i H V I) as R.
 pose proof (proj1 (RobPort.coordinates st i V I)) as N. change (a<128)%nat in N. fold a in R.
 assert (B:(a mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (U:(a/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 pose proof (proj1 (SqNextFields.fields d st H i _ _ B U R)) as X.
 rewrite <-(StqFastTypeLink.selected _ _ _ _ _ L I).
 change (RobFlags.kind st i=fst (SqNextReplay.replay s (S j) (a mod 8) (a/8))).
 rewrite (SqNextReplay.history _ _ _ _ _ _ L B U). exact X.
Qed.
Theorem inhibit init env s j i:
 DutTrace.legal init env s (S j) -> (i<8)%nat ->
 let st:=fst(s(S j)) in RobFlags.kind st i=10 -> RobFlags.on st i 85=false.
Proof.
 intros L I st K. unfold st in K. rewrite (kind _ _ _ _ _ L I) in K.
 pose proof (row _ _ _ _ (RobPhysical.index st i) L K) as P.
 change (get (GprOrigin.source s (S j) i) Permit=0) in P.
 rewrite <-(GprOrigin.read _ _ _ _ _ Permit L I) in P.
 change ((StqWrite.cut (word (fst(s(S j))) (Dest.row i)) (GprOriginCert.off Permit) (GprOriginCert.width Permit)=?1)=false).
 rewrite P. reflexivity.
Qed.
Theorem decoder init env s j:
 DutTrace.legal init env s (S j) -> TrapEffects.decoder (fst(s(S j))).
Proof. intros L _ _ K. left. exact (inhibit _ _ _ _ O L ltac:(lia) K). Qed.
Theorem on_event init env s j i:
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env (S j)) (fst(s j)) i ->
 TrapEffects.decoder (fst(s j)).
Proof.
 intros L E. destruct j as [|j];[|exact (decoder _ _ _ _ (DutEdge.previous _ _ _ _ L))].
 destruct E as [_ [R _]]. destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & F & _).
 discriminate (Retire.unique _ _ _ _ _ R F).
Qed.
End PipelineTrapDecoder.
