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
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
From Huma Require Import HumaDutCsrPathIqRs1 HumaDutCsrPathIqZeroDecode HumaDutCsrPathIqZeroRename HumaDutCsrPathIqSrcRead HumaDutGprIqGrant HumaDutWbRobRetained.
From Huma Require Import HumaDutCsrPathIqByVersion HumaDutCsrPathIqByDecode
 HumaDutMoveFlow HumaDutStqFastTypeFault HumaDutStqFastTypeQBDVersion HumaDutStqFastTypeQBDSample HumaDutStqFastTypeQBOrigin.
Module CsrPathIqByIssue.
Import MatchTree MatchExtract MatchPipe MatchDecodeBus StqFastTypeQBDSample CsrPathIqByVersion.
Module T:=CsrPathIqRs1.
Module F:=StqFastTypeFault.
Lemma held init env s t m r p:
 DutTrace.legal init env s (S t) -> (m<8)%nat -> sampling env s (S t) m r p ->
 let st:=fst(s p) in let z:=WbRobOrdinary.packet s t m in
 T.wb (fst(s t)) m=T.db st m /\
 MatchLatch.packet z=decoded st m /\ F.wb (fst(s t)) m=F.db st m.
Proof.
 induction t as [|t IH];intros L I [B [P [Y [D [W X]]]]];[lia|].
 cbv zeta. change (WbRobOrdinary.packet s (S t) m) with (word (fst(s(S t))) (in_key m)).
 pose proof (DutEdge.previous _ _ _ _ L) as U.
 rewrite (T.dispatch _ _ _ _ _ U I),(input_rename _ _ _ _ _ U I),(F.dispatch _ _ _ _ _ U I).
 destruct (Nat.eq_dec (S t) p) as [A|N].
 - subst p. rewrite P,Y. repeat split.
 - destruct (W (S t) ltac:(lia)) as [R V]. rewrite R,V.
   rewrite (T.latchR _ _ _ _ _ U I),(F.latchR _ _ _ _ _ U I).
   change (renamed (fst(s (S t))) m) with (renamed (MatchReplay.at_cycle s (S t)) m).
   rewrite (MatchPipeEdge.rename _ _ _ _ _ U I).
   apply (IH U I). split;[lia|]. refine (conj P (conj Y (conj D (conj _ X)))). intros;apply W;lia.
Qed.
Theorem issued init env s t m j k r p :
 DutTrace.legal init env s j -> RobEnqueue.active (fst(s(S t))) m ->
 sampling env s (S t) m r p ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 GprIqGrant.route s t m j k ->
 let st:=fst(s p) in
 cut (word (fst(s j)) k) 151 7=if floating st m then 0 else StqFastTypeQBDVersion.read_at st m (MoveFlow.db st m).
Proof.
 intros L A W Run G st. pose proof (proj1 A) as I.
 pose proof (proj1 (CsrPathIqSrcRead.issued _ _ _ _ _ _ _ L I Run G)) as X.
 destruct G as (x&b&l&[N _]&_). rewrite X.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as U.
 destruct (DutEdge.at_edge _ _ _ _ U) as [d [H Y]].
 unfold st. rewrite <- (version _ _ _ _ _ _ _ U A W).
 exact (eq_trans (Capture.capture _ _ _ H Y _ _ _ (proj2 (proj2 (T.layout _ I)))) (proj1 (held _ _ _ _ _ _ _ U I W))).
Qed.
Lemma address init env s t m r p:
 DutTrace.legal init env s (S t) -> (m<8)%nat -> sampling env s (S t) m r p ->
 let z:=WbRobOrdinary.packet s t m in
 GprOriginMatch.insn z mod 128=115 -> cut z 8 1=0 ->
 MoveFlow.db (fst(s p)) m=bitSlice (GprOriginMatch.insn z) 15 20.
Proof.
 intros L I W z O B. pose proof (proj1 W) as N. destruct p;[lia|].
 destruct (held _ _ _ _ _ _ _ L I W) as (_&D&E).
 change (F.wb (fst(s t)) m=0) in B. rewrite E in B.
 assert (Y:GprOriginMatch.insn z=fst (fst (decoded (fst(s(S p))) m))).
 { change (fst (fst (MatchLatch.packet z))=fst (fst (decoded (fst(s(S p))) m))). now rewrite <-D. }
 rewrite Y in O |- *. exact (CsrPathIqByDecode.decoded_ok _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(lia)) I O B).
Qed.
End CsrPathIqByIssue.
