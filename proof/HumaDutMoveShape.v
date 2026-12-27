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
From Huma Require Import HumaDutMoveFlow HumaDutMoveLatch HumaDutStateNextFresh HumaDutStateNextInput HumaDutStateNextSource HumaDutTrapLogic HumaDutCsrIrq HumaDutGprPermitPins HumaDutMatchFtqLogic HumaDutNpcDeepFlow HumaDutNpcDeepBundle HumaDutNpcDeepVector.
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate HumaDutStqFastTypePins HumaDutStqFastTypeQCutPath.
From Huma Require Import HumaDutMoveGate.
From Huma Require Import HumaDutNpcDeepSrcFlow.
Module MoveShape.
Import MoveGate.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma src u v :atwidth u 6 -> drives v 1 (VExprUniOp VUniOr (op u)) ->
 PhysicalGuard.read d st (id v) (negb (word st (id u) =? 0)).
Proof.
 intros A D. destruct (PhysicalPc.get _ _ H _ _ _ _ A) as [B X].
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in X. rewrite X.
 set (x:=word st (id u)) in *.
 change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (x mod 2^6 =? 0)))))=value 1 (Z.b2z (negb (x=?0)))).
 rewrite (Z.mod_small _ _ B). destruct (x=?0);reflexivity.
Qed.
Lemma imm u v:atwidth u 32 -> drives v 1 (VExprUniOp VUniNot (op u)) ->
 PhysicalGuard.read d st (id v) (word st (id u) =? 0).
Proof.
 intros A D. destruct (PhysicalPc.get _ _ H _ _ _ _ A) as [B X].
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in X. rewrite X.
 set (x:=word st (id u)) in *.
 change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (x mod 2^32 =? 0))))=value 1 (Z.b2z (x=?0))).
 rewrite (Z.mod_small _ _ B). destruct (x=?0);reflexivity.
Qed.
Lemma funct u v:atwidth u 3 -> drives v 1 (VExprUniOp VUniNot (op u)) ->
 PhysicalGuard.read d st (id v) (word st (id u) =? 0).
Proof.
 intros A D. destruct (PhysicalPc.get _ _ H _ _ _ _ A) as [B X].
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in X. rewrite X.
 set (x:=word st (id u)) in *.
 change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (x mod 2^3 =? 0))))=value 1 (Z.b2z (x=?0))).
 rewrite (Z.mod_small _ _ B). destruct (x=?0);reflexivity.
Qed.
Lemma forced i:(i<8)%nat -> StateNextInput.elim st i=true ->
 MoveFlow.db st i<>0 /\ NpcDeepFlow.db NpcDeepFlow.Imm st i=0 /\ NpcDeepFlow.db NpcDeepFlow.Fn3 st i=0 /\ NpcDeepSrcFlow.db NpcDeepSrcFlow.Src st i=1.
Proof.
 intros I A. destruct (layout _ I) as (V&M&S&J&F).
 destruct (checked _ I) as (U&W&T13&T14&T15&T16&T17&T18&T20&T22&D19&D21&D0&D1&D2&D3&D4&D5&D6&D8&D9&D10&D11).
 pose proof (src _ _ U D6) as B6. pose proof (imm _ _ W D11) as B11.
 pose proof (tap_bit _ _ H _ _ _ T13) as B13.
 pose proof (tap_bit _ _ H _ _ _ T14) as B14.
 pose proof (tap_bit _ _ H _ _ _ T15) as B15.
 pose proof (tap_bit _ _ H _ _ _ T16) as B16.
 pose proof (tap_bit _ _ H _ _ _ T17) as B17.
 pose proof (tap_bit _ _ H _ _ _ T18) as B18.
 pose proof (tap_bit _ _ H _ _ _ T20) as B20.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ D19 B20 (funct _ _ T22 D21)) as B19.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ D10 B19 B11) as B10.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ D9 B10 B18) as B9.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ D8 B9 B17) as B8.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ D5 B8 B6) as B5.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ D4 B5 B16) as B4.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ D3 B4 B15) as B3.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ D2 (RobFlags.bit_at _ _ H _ V) B3) as B2.
 pose proof (gate_and _ _ H _ _ _ _ _ _ _ D1 B2 B14) as B1.
 pose proof (gate_and _ _ H _ _ _ _ _ _ _ D0 B1 B13) as B0.
 pose proof (ReadRoute.bit_value _ _ _ _ B0) as E. rewrite M in E.
 unfold StateNextInput.elim in A. rewrite A in E. symmetry in E.
 repeat match goal with X: _ && _ = true |- _=>apply andb_true_iff in X as [? ?] end.
 change (StqWrite.cut (word st (MoveFlow.dec i)) 0 6<>0 /\
    StqWrite.cut (word st (NpcDeepFlow.dec NpcDeepFlow.Imm i)) 0 32=0 /\ StqWrite.cut (word st (NpcDeepFlow.dec NpcDeepFlow.Fn3 i)) 0 3=0 /\ StqWrite.cut (word st (NpcDeepSrcFlow.dec NpcDeepSrcFlow.Src i)) 0 1=1).
 assert (R:id (pin i 18)=NpcDeepSrcFlow.dec NpcDeepSrcFlow.Src i) by (do 8 (destruct i;[reflexivity|]);lia).
 rewrite <-S,<-J,<-F,<-R,!StqWrite.cut_zero by lia.
 rewrite (Z.mod_small _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ U))),
   (Z.mod_small _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ W))), (Z.mod_small _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ T22))), (Z.mod_small _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ T18))).
 split;[apply Z.eqb_neq,negb_true_iff;assumption|split;[apply Z.eqb_eq;assumption|split;[apply Z.eqb_eq;assumption|apply Z.eqb_eq;assumption]]].
Qed.
End Circuit.
End MoveShape.
