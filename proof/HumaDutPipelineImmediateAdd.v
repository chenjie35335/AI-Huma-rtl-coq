From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs declsVModuleDecl.

From Huma Require Import HumaDutChecker HumaDutReadTrace HumaDutReadRoute HumaDutFrame HumaDutPriority
 HumaDutRetire HumaDutRetirement HumaDutRefinement HumaDutTrapOrigin HumaDutTrapAgreement
 HumaDutIrqCoverage HumaDutTrapNextEpc HumaDutSlots HumaDutEdgeRetire HumaDutEdge
 HumaDutRobDoneProgress HumaDutRobDonePhysical HumaDutResetWindow HumaDutResetOffers
 HumaDutResetFifth HumaDutResetSafety HumaDutValidation HumaDutEnvironment HumaDutExistence.
From Huma Require Import HumaDutArithmeticRoute HumaDutStoreDecoded HumaDutArithmeticProducer HumaDutArithmetic HumaDutCsrNormalMasks HumaDutCsrRoute.
From Huma Require Import HumaDutOrdinaryEntry HumaDutMatchSource HumaDutMatchFront
 HumaDutGprPositiveLookup HumaDutMatchRobPath HumaDutGprOriginCommit HumaDutSequential.
From Huma Require Import HumaDutFaultStore HumaDutFaultPage HumaDutFetchValid HumaDutIrqWinner HumaDutBus.
From Huma Require Import HumaDutCsrPathExact HumaDutTrapNextAdmits HumaDutTrapNextVector HumaDutTrapNextIrq HumaDutCsrIrq.
From Huma Require Import HumaDutFrontOrigin HumaDutFrontSweep HumaDutSharedIssue.
From Huma Require Import HumaDutFrontTranslation.
From Huma Require Import HumaDutFrontRetired.
From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA
 HumaDutLoadHistory HumaDutStqProtocol HumaDutStqFastTypeQBDFinal HumaDutStqFastTypeStore.
From Huma Require Import HumaDutCsrEvent HumaDutPipelineWidth.
From Huma Require Import HumaDutPipelineWriteback HumaDutCsrPathFreeRetire HumaDutCsrPathGpr
 HumaDutMoveRoute HumaDutPrf HumaDutGprPositive HumaDutRobFlags HumaDutStqFastTypeRetire
 HumaDutGprLastOp HumaDutRobDonePort HumaDutWbRobOrdinary HumaDutStqWrite.
From Huma Require Import HumaDutGprLastElimTrace HumaDutMoveFacts HumaDutMoveUpperFacts HumaDutStqFastTypeNormal
 HumaDutWbRobRetained HumaDutMoveUpperRaw.
From Huma Require Import HumaDutNpcDeepLdIqReplay HumaDutNpcDeepLdIqSupplied HumaDutPipelinePending HumaDutPipelineDispatch HumaDutPipelineCompletion HumaDutPipelineInteger HumaDutGprOpIq HumaDutWbRobNonzero.
From Huma Require Import HumaDutUpperExecution HumaDutNpcNextIndirect.
From Huma Require Import HumaDutExAlu HumaDutExLoadReplay HumaDutGprLastTrace.
From Huma Require Import HumaDutPipelineRegisterGrant HumaDutPipelineRegisterWindow.
From Huma Require Import HumaDutNpcDeepLdIqWakeWindow.
From Huma Require Import HumaDutPipelineImmediateTrace HumaDutPipelineImmediateWindow HumaDutPipelineArithmetic
 HumaDutUValue HumaDutAddProducer HumaDutUpper HumaDutSlotsBank0 HumaDutCapture HumaDutCapture0.
From Huma Require Import HumaDutPipelineImmediateWake HumaDutPipelineImmediateMove HumaDutPipelineImmediateReplay
 HumaDutPipelineOperandGrant HumaDutAddMove.
Module PipelineImmediateAdd.
Definition request s j i x :=
 bitSlice x 7 12<>0 -> MoveRoute.marker s j i<>1 -> PipelineImmediateWake.inputs s j i x.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Let i:=Slots.slot (env (S j)).
Let old:=fst (s j).
Let st:=fst (s (S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis E:Priority.event (env j) (env (S j)) old i.


Theorem move_clear :
 PipelineArithmetic.decoded env s j -> AddProducer.encoding x -> MoveRoute.marker s j i=1 ->
 Arithmetic.value_ok env s j i.
Proof.
 intros C Enc M.
 pose proof (PipelineArithmetic.normal_clear _ _ _ _ L N E C) as K.
 pose proof (PipelineImmediateMove.alias _ _ _ _ L E N K (proj1 Enc) M) as A.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W,A.
 rewrite W in A,Enc. exact (AddMove.value _ _ _ _ L E K Enc
    (proj1 (proj2 (MoveRoute.shape _ _ _ _ L E K (proj1 Enc) M))) A).
Qed.
Theorem readback_clear :
 PipelineArithmetic.decoded env s j -> AddProducer.encoding x -> request s j i x ->
 Arithmetic.value_ok env s j i.
Proof.
 intros C Enc D. destruct (Z.eq_dec (MoveRoute.marker s j i) 1) as [M|No];[exact (move_clear C Enc M)|].
 pose proof (PipelineArithmetic.normal_clear _ _ _ _ L N E C) as K.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
 intro NZ. fold i in NZ. rewrite <-W in NZ.
 pose proof (PipelineArithmetic.allocated_clear _ _ _ _ L N E C ltac:(fold i;rewrite <- W;exact NZ) (fun _=>No)) as Tag.
 pose proof (PipelineImmediateWake.read _ _ _ _ _ L E N (proj1 K) (proj1 Enc) (D NZ No)) as Read.
 assert (O:PipelineImmediateTrace.encoding x) by (split;[left;exact (proj1 Enc)|intros;exact (proj2 Enc)]).
 assert (Issued:PipelineImmediateReplay.issued s j i x (PipelineImmediateWindow.source s j i x)).
 { intros t m A p P Cl u U En Y q Q G.
   pose proof (proj1 Q) as J.
   pose proof (proj1 (PipelineOperandGrant.issued _ _ _ _ t m q u L E N K A ltac:(lia) U G
      (proj1 O) (fun _=>Read t m A p P Cl u U En Y q Q G))) as Val.
   fold i x in Val. unfold PipelineImmediateTrace.pc,PipelineImmediateWindow.source.
   rewrite (proj1 Enc) in Val |- *. exact Val. }
 pose proof (PipelineImmediateReplay.from_issue _ _ _ _ _ _ L E N (proj1 K) O (fun _=>No) NZ Tag Issued) as V.
 pose proof (PipelineImmediateWindow.add _ _ _ _ Enc V) as B. rewrite W in Enc,B,NZ.
 exact (AddProducer.value _ _ _ _ L E K Enc B NZ).
Qed.
Theorem readback :
 PipelineArithmetic.regular env s j -> AddProducer.encoding x -> request s j i x ->
 Arithmetic.value_ok env s j i.
Proof. intro C. exact (readback_clear (PipelineArithmetic.decode _ _ _ _ L N E C)). Qed.
Theorem result :
 PipelineArithmetic.regular env s j -> AddProducer.encoding x -> request s j i x ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros C O D n B. exact (Arithmetic.priority _ _ _ _ L E (PipelineArithmetic.normal _ _ _ _ L N E C) n B (fun _=>readback C O D)).
Qed.
End Step.
End PipelineImmediateAdd.
