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
From Huma Require Import HumaDutGprLast HumaDutGprLastIssue HumaDutGprLastAlu HumaDutGprLastTrace
 HumaDutExAlu HumaDutExMulPermit HumaDutStatusBits.
Module GprLastPath.
Import WbRob WbRobNonzero WbRobOwner WbRobRetained WbRobTransition GprLastIssue.
Lemma timing start env s j :
  DutTrace.legal start env s (S j) ->
  flag (fst (s j)) PhysicalGuard.running=true ->
  PrfEdge.timing (fst (s j)) (fst (s (S j))).
Proof.
  intros L R. apply (PrfEdge.running _ _ _ _ L).
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [A B]]].
  destruct (B _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  destruct (Retire.reset_path _ _ b H (eq_trans (A _ _ _ Retire.reset_row) V)) as [_ T].
  unfold flag,word in R. rewrite T in R. destruct b;[exact (conj Z V)|discriminate].
Qed.
Lemma path start env s k n t m j w r c a x y :
  DutTrace.legal start env s k -> (n<128)%nat -> recorded_tag (fst (s k)) n<>0 ->
  allocated_lane s k n t m -> (S (S t)<=j<k)%nat ->
  let st:=fst (s j) in
  launch (fst (s (Nat.pred j))) st c a x y (id (packet w)) (id (ArbExec.result r)) ->
  WbRobPacket.allowed st w=true /\ WbRobPacket.writes st w=true /\ regtag st w=a /\
  GprLastAlu.execution st c x y (id (ArbExec.result r)).
Proof.
  intros L N NZ [[T [A U]] _] P st Q. destruct j as [|j];[lia|].
  pose proof (proj2 (WbRobHistory.tags _ _ _ _ _ _ L T N U NZ)) as R.
  assert (F:flag (fst (s j)) PhysicalGuard.running=true).
  { destruct (Nat.eq_dec j (S t)) as [->|];[exact (proj1 (preserved _ _ _ _ _ _ L N T A U NZ))|apply R;lia]. }
  pose proof (prefix _ _ _ _ (S j) L ltac:(lia)) as K.
  destruct (Frame.at_edge _ _ _ _ K) as [e J].
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ K)) as [d H].
  destruct (drive _ _ _ _ _ _ _ _ _ _ H J (timing _ _ _ _ K F) Q) as (V & Tag & D).
  assert (Flush:flag st 53563=false).
  { destruct Q;unfold live in *;tauto. }
  destruct (ExMulPermit.no_flush _ _ J Flush) as [S0 S1].
  fold st in S0,S1,V,Tag,D.
  split.
  - unfold WbRobPacket.allowed. unfold st in *. rewrite (R (S j) P),S0,S1. reflexivity.
  - split;[apply Z.eqb_eq;exact V|exact (conj Tag D)].
Qed.
Definition lsu st a :=
  forall l r, In (l,r) (firstn 4 WbRobExclusive.routes) -> ArbResults.hit st a l r=false.
Lemma integer_route st a l r :
  lsu st a -> In (l,r) WbRobExclusive.routes -> ArbResults.hit st a l r=true ->
  exists w, In (w,(l,r)) mapping.
Proof.
  intros F M B. rewrite <- (firstn_skipn 4 WbRobExclusive.routes) in M.
  destruct (in_app_or _ _ _ M) as [I|I];[rewrite (F _ _ I) in B;discriminate|].
  change (In (l,r) (map snd mapping)) in I.
  apply in_map_iff in I. destruct I as ([w p] & E & H). cbn in E. subst p. now exists w.
Qed.
End GprLastPath.
