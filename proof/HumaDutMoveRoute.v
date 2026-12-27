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
From Huma Require Import HumaDutGprLast HumaDutGprLastAlu HumaDutExAlu HumaDutExAluGpr.
From Huma Require Import HumaDutShiftRef HumaDutShiftProducer HumaDutGprIqDispatch HumaDutArithmetic HumaDutNormalBank HumaDutUpperExecution HumaDutAddProducer HumaDutLogicProducer HumaDutCompareImm HumaDutCompareReg
 HumaDutSequential HumaDutRefinement HumaDutCsrRoute HumaDutCsrNormalMasks HumaDutGprOpIq HumaDutGprIqHistory HumaDutGprIq
 HumaDutExMulRetire HumaDutExMulGpr HumaDutExMulProducer HumaDutExMulResult HumaDutExMulLookup HumaDutStatusBits
 HumaDutExDiv HumaDutExDivRoute HumaDutExDivBus HumaDutExDivFinal HumaDutExDivCommit HumaDutExDivGpr
 HumaDutExDivTrace HumaDutExDivSign HumaDutExDivTrans HumaDutArbResults HumaDivControl.
From Huma Require HumaMul.

From Huma Require Import HumaDutGprLastOp HumaDutCompareExecution HumaDutShiftExecution.
From Huma Require Import HumaDutArithmeticMask HumaDutMoveFacts HumaDutMoveProtected HumaDutRobDoneHistory HumaDutNpcNextIndirect HumaDutRobDonePort HumaDutWbRobSource HumaDutMoveHistory HumaDutAddMove
 HumaDutStqFastTypeNormal HumaDutStqFastTypeReplay HumaDutGprOrigin HumaDutGprOriginMatch HumaDutWbRobGroup.
From Huma Require Import HumaDutMoveUpperFacts HumaDutUpper.
From Huma Require Import HumaDutSharedIssue.
Module MoveRoute.
Import Sequential WbRob WbRobRetained WbRobNonzero WbRobExecution WbRobTransition GprLast.
Definition marker s k i:=StqWrite.cut (GprOrigin.source s k i) 132 1.
Definition regular (s:nat->IFF) k i x:=ArithmeticMask.data s k i (fun st a=>
 UpperExecution.selected st a false (word (fst (s (S k))) 215200) (NpcNextIndirect.immediate x)).
Definition needed env s k i x:=
 if marker s k i =? 1 then SharedIssue.recovery env s k /\ MoveProtected.discipline s k /\ MoveHistory.aligned env s k i x
 else regular s k i x.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let prev:=fst (s k).
Let i:=Slots.slot (env (S k)).
Let x:=fetch env s k i.
Let z:=GprOrigin.source s k i.
Hypothesis L:DutTrace.legal start env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) prev i.
Hypothesis C:Arithmetic.normal env s k i.
Hypothesis Op:x mod 128=19.
Lemma fields:GprOriginMatch.insn z=x /\ StqWrite.cut z 8 1=0.
Proof.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 destruct (Arithmetic.facts _ _ _ _ L E C) as (_ & _ & _ & R).
 pose proof (StqFastTypeNormal.clear _ _ _ _ _ L I E (proj1 C)) as Z.
 destruct C as (_ & _ & _ & _ & _ & _ & _ & K).
 exact (conj (eq_trans (eq_sym (GprOriginCommit.dispatched _ _ _ _ _ L I E K)) R) Z).
Qed.
Lemma shape: marker s k i=1 -> bitSlice x 15 20<>0 /\ bitSlice x 20 32=0 /\ bitSlice x 12 15=0.
Proof.
 intro M. destruct fields as [X F].
 pose proof (MoveFacts.row _ _ _ _ (RobPhysical.index prev i) (DutEdge.previous _ _ _ _ L) M F) as Q.
 change (GprOriginMatch.insn z mod 128=19 -> bitSlice (GprOriginMatch.insn z) 15 20<>0 /\ bitSlice (GprOriginMatch.insn z) 20 32=0 /\ bitSlice (GprOriginMatch.insn z) 12 15=0) in Q.
 rewrite X in Q. exact (Q Op).
Qed.
Lemma ordinary_mask t m:allocated_lane s k (RobPhysical.index prev i) t m ->
 z<>0 -> (DutTrace.legal start env s t -> (m<8)%nat ->
 let w:=WbRobOrdinary.packet s t m in z=w -> GprOriginMatch.insn w=x -> StqWrite.cut w 8 1=0 ->
 StqWrite.cut w 109 5=3 /\ StqWrite.cut w 132 1=0) -> expects s t m.
Proof.
 intros A NZ H. pose proof (DutEdge.previous _ _ _ _ L) as P.
 apply (WbRobOrdinary.mask _ _ _ _ _ _ _ P A).
 destruct fields as [X F].
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I & V & _).
 pose proof (GprLastOp.allocated _ _ _ _ (RobPhysical.index prev i) _ _ P
    (proj1 (RobPort.coordinates _ _ V I)) A NZ) as T.
 change (z=WbRobOrdinary.packet s t m) in T. rewrite T in X,F.
 destruct A as [[D _] [[M _] _]].
 destruct (H (prefix _ _ _ _ t P ltac:(lia)) M T X F) as [Y B].
 unfold WbRobOrdinary.ordinary. rewrite Y. split;[repeat split;reflexivity|exact B].
Qed.
Lemma upper_mask:Upper.upper x -> forall t m,allocated_lane s k (RobPhysical.index prev i) t m -> expects s t m.
Proof.
 intros O t m A. apply (ordinary_mask _ _ A).
 - intro D. pose proof (proj1 fields) as X. rewrite D in X. rewrite <-X in O.
   destruct O;discriminate.
 - intros P M w _ X F. rewrite <- X in O. exact (MoveUpperFacts.sent _ _ _ _ m P M O F).
Qed.
Lemma mask:marker s k i<>1 -> forall t m,allocated_lane s k (RobPhysical.index prev i) t m -> expects s t m.
Proof.
 intros B t m A. pose proof (proj1 fields) as X.
 assert (O:GprOriginMatch.insn z mod 128=19) by now rewrite X.
 assert (NZ:z<>0) by (intro D;rewrite D in O;discriminate).
 apply (ordinary_mask _ _ A NZ). intros P M w T Y F.
 assert (J:GprOriginMatch.insn w mod 128=19) by now rewrite Y.
 split;[exact (proj1 (MoveFacts.sent_fields _ _ _ _ _ P M J F))|].
 change (StqWrite.cut z 132 1<>1) in B. rewrite <-T.
 pose proof (bitSlice_bounds 132 133 z) as R. change (0<=StqWrite.cut z 132 1<2) in R. lia.
Qed.
Lemma regular_mask:bitSlice x 12 15<>0 ->
 forall t m, allocated_lane s k (RobPhysical.index prev i) t m -> expects s t m.
Proof. intro N. apply mask. intro M. exact (N (proj2 (proj2 (shape M)))). Qed.
Lemma produce:marker s k i<>1 -> regular s k i x -> AddProducer.data s k i x.
Proof.
 intros B (N&D&G). exact (conj N (conj (fun t m A=>conj (mask B t m A) (D t m A)) G)).
Qed.
End Trace.
Theorem evidence start env s k:
 DutTrace.legal start env s (S k) ->
 let i:=Slots.slot (env (S k)) in let x:=fetch env s k i in
 Priority.event (env k) (env (S k)) (fst (s k)) i ->
 Arithmetic.normal env s k i -> AddProducer.encoding x -> needed env s k i x ->
 AddProducer.data s k i x \/ (bitSlice x 20 32=0 /\ AddMove.alias s k i x).
Proof.
 intros L i x E C Enc. unfold needed. destruct (marker _ _ _ =? 1) eqn:M.
 - apply Z.eqb_eq in M. intros (R&D&A). right. split.
   + exact (proj1 (proj2 (shape _ _ _ _ L E C (proj1 Enc) M))).
   + apply (MoveHistory.derive _ _ _ _ L E C Enc). split;[exact M|]. split;[exact (SharedIssue.redirects _ _ _ _ (DutEdge.previous _ _ _ _ L) R)|].
     split;[intro;exact D|exact A].
 - apply Z.eqb_neq in M. intro W. left. exact (produce _ _ _ _ L E C (proj1 Enc) M W).
Qed.
End MoveRoute.
