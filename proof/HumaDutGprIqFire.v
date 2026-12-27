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
From Huma Require Import HumaDutWbRobIngress HumaDutStq HumaDutStqWrite HumaDutWbRobGroup HumaDutWbRobIssue HumaDutNpcNextExpect HumaDutNpcNextCond
 HumaDutGprIqRequest HumaDutGprIqCount HumaDutGprOpIqRoute HumaDutGprLastOp.
Module GprIqFire.
Import MatchDispatch NpcNextExpect WbRobGroup WbRobIssue.
Lemma grouped m : (m<8)%nat ->
 exists q g, wired (WbRobEnqueue.lane m) q /\ certified (WbRobEnqueue.lane m) q g /\
 id (fire g)=Stq.id (GprIqRequest.fire m).
Proof.
 intro M.
 assert (T:exists g, nth_error stages m=Some g /\ id (fire g)=Stq.id (GprIqRequest.fire m)).
 { do 8 (destruct m;[eexists;split;reflexivity|]);lia. }
 destruct T as [g [A B]].
 change (m < List.length dispatch)%nat in M.
 unfold WbRobEnqueue.lane,WbRobIngress.lane.
 set (x:=Stq.id (GprIqRequest.fire m)) in B |- *. clearbody x.
 revert A M. generalize WbRobGroup.checked NpcNextExpect.checked.
 generalize stages routes dispatch. intros xs ys zs E F. revert xs E m B.
 induction F;intros xs E m B A M;[cbn in M;lia|].
 destruct xs as [|h tl];inversion E;subst.
 destruct m as [|m].
 - cbn in A. injection A as U. subst h. exists y,g. split;[assumption|split;[assumption|reflexivity]].
 - cbn in M. apply IHF with (xs:=tl);[assumption| |exact A|lia].
   reflexivity.
Qed.
Section Frame.
Variables d st:State.
Hypothesis H:observed d st.
Lemma sent r q g : wired r q -> certified r q g -> normal st r ->
 flag st (id (fire g))=true.
Proof.
  intros (X & Y & K & _ & _ & _ & Eq & _)
    (E4 & E5 & E6 & T1 & T2 & N18 & T3 & E19 & S & Fit & Neg & Int & F & L & Z & Sel & LD & O & Q & D)
    [Class Free].
  rewrite X in Class. rewrite F in Free.
  change (standard (word st (id (kind q)))) in Class.
  change (word st (id (eliminated g))=0) in Free.
  destruct Class as (A4 & A5 & A6 & A18 & A19).
  pose proof (PhysicalPc.get _ _ H _ _ _ _ K) as V.
  pose proof (neq d st H _ _ _ _ E4 ltac:(lia) V) as R4.
  pose proof (neq d st H _ _ _ _ E5 ltac:(lia) V) as R5.
  pose proof (neq d st H _ _ _ _ E6 ltac:(lia) V) as R6.
  pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 18 Eq ltac:(lia) V) as R18.
  pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 19 E19 ltac:(lia) V) as R19.
  rewrite A4 in R4. rewrite A5 in R5. rewrite A6 in R6. rewrite A18 in R18. rewrite A19 in R19.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T1 R4 R5) as A.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T2 A R6) as B0.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T3 B0 (ArbKill.invert _ _ H _ _ _ _ _ N18 R18)) as C.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Fit R19 (tap_bit _ _ H _ _ _ S)) as FP.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Int C (ArbKill.invert _ _ H _ _ _ _ _ Neg FP)) as U.
  pose proof (tap_bit _ _ H _ _ _ L) as W. unfold flag in W. rewrite Free in W.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Sel U (ArbKill.invert _ _ H _ _ _ _ _ Z W)) as J.
  exact (ReadRoute.bit_value _ _ _ _ J).
Qed.
End Frame.
Import WbRobRetained.
Lemma fired start env s k n t m :
 DutTrace.legal start env s k ->
 WbRobNonzero.allocated_lane s k n t m -> WbRobOrdinary.ordinary s t m ->
 StqWrite.flag_of (fst (s (S t))) (GprIqRequest.fire m)=true.
Proof.
 intros L [[T _] [A _]] O. pose proof (proj1 A) as M.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 destruct (grouped m M) as (q & g & W & C & E).
 unfold StqWrite.flag_of. rewrite <- E. apply (sent _ _ H _ _ _ W C).
 assert (I:In (WbRobEnqueue.lane m) dispatch) by (apply nth_In;exact M).
 destruct (proj1 (Forall_forall _ _) WbRobOrdinary.latches _ I) as [X Y].
 destruct (DutEdge.at_edge _ _ _ _ K) as [e [G U]].
 unfold WbRobGroup.normal. rewrite (Capture.capture _ _ _ G U _ _ _ X),
    (Capture.capture _ _ _ G U _ _ _ Y). exact O.
Qed.
Lemma owned start env s k n t m j :
 DutTrace.legal start env s k ->
 WbRobNonzero.allocated_lane s k n t m -> WbRobOrdinary.ordinary s t m ->
 (j<7)%nat -> GprIqRank.rank (fst (s (S t))) m=Z.of_nat j ->
 GprOpIqRoute.owns (fst (s (S t))) m j.
Proof.
 intros L A O J R. pose proof (proj1 (proj1 A)) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 exact (GprIqRequest.selected d _ H _ _ (proj1 (proj2 A)) (fired _ _ _ _ _ _ _ L A O) J R).
Qed.
End GprIqFire.
