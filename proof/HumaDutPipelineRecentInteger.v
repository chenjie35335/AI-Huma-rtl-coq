From Coq Require Import Logic.Decidable.
From Huma Require Import HumaDutArithmeticRoute.
From Huma Require Import HumaDutStqDataVersion.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutFrontRetired HumaDutFrontTranslation HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutIrqWinner.

From Huma Require Import HumaDutNormalBank HumaDutPipelineLoadReport HumaDutCsrPathExact.
From Huma Require Import HumaDutChecker HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineStoreReport HumaDutPipelineStorePorts
 HumaDutPipelineStoreWindow HumaDutPipelineSv32Store HumaDutPipelineFetchReport
 HumaDutStqProtocol HumaDutStqFastTypeStore HumaDutPipelineWidth HumaDutOrdinaryEntry
 HumaDutFrame HumaDutLoadCore HumaDutNpcFetch HumaDutEdgeRetire HumaDutLoadDecode HumaDutSequential
 HumaDutPipelinePassive HumaDutPipelineWalk HumaDutPipelineLoadHazard HumaDutPipelineLoadGuarded.
From Huma Require Import HumaDutPipelineStoreFault HumaDutPipelineDirect HumaDutFaultData
 HumaDutKnownMismatch HumaDutStqStaMode HumaDutPipelineStoreResidency.
From Huma Require Import HumaDutPipelineDualIssue HumaDutPipelineDualInteger
 HumaDutGprPositiveLookup HumaDutPipelineArithmetic HumaDutArithmetic
 HumaDutPipelinePageReport HumaDutPipelineIntegerReport HumaDutPipelineRetry.
From Huma Require Import HumaDutPipelineDualChecker HumaDutPipelineDualWitness
 HumaDutPipelineGprReverse HumaDutGprData HumaDutPipelineWalkContract
 HumaDutPipelineZicsrWalk HumaDutWalkNextMode HumaDutCsrIrq HumaDutLdEnable
 HumaDutPipelineStable HumaDutPipelineRetirement.
From Huma Require Import HumaDutGprCommit HumaDutGprPositive HumaDutGprPositiveAddress
 HumaDutStqFastTypeRetire HumaDutResultRd HumaDutUValue HumaDutExLoadReplay
 HumaDutCapture HumaDutCapture0 HumaDutPc HumaDutSlotsBank0.
Import Capture PhysicalPc.
From Huma Require Import HumaDutPipelineIntegerWalk HumaDutPipelineRegular
 HumaDutPipelineTrapEvent HumaDutPipelineIrqAdmits HumaDutIrqExact HumaDutStqFastTypeStore.
From Huma Require Import HumaDutPipelineIntegerBundle HumaDutPipelineFiltered HumaDutPipelineAluConstant
 HumaDutPipelineAluReplay HumaDutPipelineAluEffect HumaDutExAlu HumaDutPrf HumaDutPipelineSymmetry
 HumaDutPipelineRegisterReference HumaDutPipelineIntegerBefore HumaDutPipelineDualWitness.
From Huma Require Import HumaDutPipelineExtraReplay HumaDutPipelineOperands
 HumaDutPipelineImmediateEval HumaDutPipelineImmediateOp HumaDutCompareExecution HumaDutShiftExecution
 HumaDutExCompare HumaDutCompareReg HumaDutShiftLookup HumaDutShiftRef HumaDutStatusBits HumaDutSeqCompare.
From Huma Require Import HumaDutArbReplay HumaDutLogicProducer HumaDutLogicExecution HumaDutCompareImm
 HumaDutNpcNextIndirect HumaDutPipelineImmediateTrace HumaDutMoveRoute HumaDutArbBus.
From Huma Require Import HumaDutNpcDeepLdIqNetworks HumaDutPipelineIntegerConflict HumaDutPipelineDualInteger HumaDutPipelineDirect.
From Huma Require Import HumaDutWbRob HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutWbRobPacket
 HumaDutWbRobCommit HumaDutLoadCore HumaDutReadZero.
From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu
 HumaDutReadZero HumaDutPipelineDelivery HumaDutCsrPathRowIssue HumaDutGprIqLayout
 HumaDutRobDonePort.
From Huma Require Import HumaDutGprLastOp HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprIqGrant HumaDutGprIqHistory HumaDutWbRobOwned HumaDutWbRobOrigin
 HumaDutGprOrigin HumaDutStqWrite HumaDutBus HumaDutLdEnable.
From Huma Require Import HumaDutNpcDeepLdIqTicket HumaDutNpcDeepLdIqSplit
 HumaDutStqFastTypeQBHeldCover HumaDutArbExec.

From Huma Require Import HumaDutNpcDeepLdIqFeed HumaDutPipelineRecovery HumaDutGprIqDispatch.

From Huma Require Import HumaDutMoveRoute HumaDutPipelineImmediateDrive
 HumaDutPipelineImmediateTrace HumaDutPipelineImmediatePacket HumaDutPipelineImmediateLatch
 HumaDutPipelineImmediateSource HumaDutPipelineImmediateAlu HumaDutCsrPathIq
 HumaDutPipelineImmediateOrdinary.
From Huma Require Import HumaDutPipelineImmediateOp HumaDutPipelineImmediateEval.
From Huma Require Import HumaDutWbRobOrdinary HumaDutGprLastOp HumaDutStatusBits.
From Huma Require Import HumaDutNpcDeepLdIqFeed.
From Huma Require Import HumaDutWbRobTransition HumaDutPipelineFlexible HumaDutPipelineResult
 HumaDutUpperExecution HumaDutShiftProducer HumaDutAddProducer HumaDutStqDataVersion
 HumaDutPipelineDivide HumaDutExMulLookup HumaDutArithmeticRoute.
From Huma Require Import HumaDutRobDonePhysical HumaDutPipelineArithmetic HumaDutArithmetic.
From Huma Require Import HumaDutPipelineProductStall HumaDutPipelineProductReplay.
From Huma Require Import HumaDutWbRobExecution HumaDutStqFastTypeQBHeldOneIssue
 HumaDutNpcDeepLdIqLong HumaDutStqFastTypeQBHeldMaskPort HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutPipelineDualDecide HumaDutPipelineWakeFind
 HumaDutStqFastTypeQBHeldLong HumaDutStqFastTypeQBHeldSlow HumaDutWbRobEdge.
From Huma Require Import HumaDutNpcDeepLdIqNetworks HumaDutPipelineIntegerConflict HumaDutPipelineDualRead HumaDutPipelineStoreBoth HumaDutPipelineIqRead HumaDutPipelineOperandGrant HumaDutPipelineRegisterReference.
From Huma Require Import HumaMul HumaDiv HumaDivControl HumaDutPipelineDivideDrive HumaDutExDiv.
From Huma Require Import HumaDutPipelineIntegerBits HumaDutPipelineIntegerGrant HumaDutPipelineIntegerConstant.
From Huma Require Import HumaDutPipelineIntegerRaised HumaDutPipelineIntegerGrowth
 HumaDutPipelineIntegerCross HumaDutPipelineIntegerDelta.
From Huma Require Import HumaDutPipelineIntegerMonotone HumaDutPipelineIntegerHigh
 HumaDutPipelineIntegerSigned HumaDutPipelineIntegerUnsigned.
From Huma Require Import HumaDutPipelineIntegerMultiply HumaDutPipelineIntegerWbBits.
From Huma Require Import HumaDutPipelineImmSaturated HumaDutPipelineOperands HumaDutPipelineIntegerBundle
 HumaDutIrqExact HumaDutPipelineFetchReport HumaDutPipelineTrapEvent HumaDutPipelineDirect.
From Huma Require Import HumaDutPipelineRegSaturated HumaDutPipelineRecentCalc
 HumaDutPipelineRecentOperands HumaDutPipelineRecentValue HumaDutPipelineBranch HumaDutPipelineBranchDelta
 HumaDutPipelineStoreExtra HumaDutPipelineLoadExtra HumaDutStqFastTypeStore HumaDutLoadHistory
 HumaDutStqProtocol HumaDutNpcDeepVector.
Module PipelineRecentInteger.
Import PipelineRecentCalc PipelineRecentValue.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let ver b:=PipelineRegisterReference.version old j i x b.
Let src b:=StqDataVersion.fetch s (ver b).
Let alt b:=alternate s (ver b).
(* Equal physical sources sampled by the same grant cannot choose
   independently between the two writes. *)
Definition closed:=
 let y:=calc x (src false) (src true) in
 if x mod 128=?19 then calc x (alt false) (src true)=?y
 else (x mod 128=?51) &&
 (if PipelineRegSaturated.same env s j then calc x (alt false) (alt false)=?y
  else (calc x (alt false) (src true)=?y) && (calc x (src false) (alt true)=?y) &&
       (calc x (alt false) (alt true)=?y)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Hypothesis T:LdEnable.trap old=false.
Hypothesis A:CsrIrq.arbitration old st.
Lemma transfer a b:closed=true -> PipelineIntegerGrant.grant env s j a b ->
 (x mod 128=51 \/ x mod 128=19) -> GprPositiveLookup.encoding x ->
 calc x a b=calc x (src false) (src true).
Proof.
 intros C G Op H.
 destruct (PipelineRecentOperands.grant _ _ _ _ L E N H T A a b G Op) as [U V].
 change (a=src false \/ a=alt false) in U.
 unfold closed in C;cbv zeta in C.
 destruct (Z.eqb_spec (x mod 128) 19) as [O|O].
 - rewrite (immediate x a b (src true) O). apply Z.eqb_eq in C.
   destruct U as [U|U];rewrite U;auto.
 - rewrite andb_true_iff,Z.eqb_eq in C. destruct C as [R C].
   destruct (PipelineRegSaturated.same env s j) eqn:S0.
   + apply Z.eqb_eq in C.
     destruct (proj2 (proj2 (PipelineRegSaturated.read _ _ _ _ L E N H T A a b R G)) S0) as [Eq W].
     change (src false=src true) in W. rewrite <-Eq.
     destruct U as [U|U];rewrite U;[now rewrite W|exact C].
   + rewrite !andb_true_iff,!Z.eqb_eq in C.
     specialize (V R). change (b=src true \/ b=alt true) in V.
     destruct U as [U|U],V as [V|V];rewrite U,V;tauto.
Qed.
Theorem clear:closed=true -> PipelineImmRisk.consumers env s j.
Proof.
 intro C. assert (O:x mod 128=51 \/ x mod 128=19).
 { unfold closed in C. cbv zeta in C. destruct (Z.eqb_spec (x mod 128) 19);[auto|].
   left. exact (proj1 (Z.eqb_eq _ _) (proj1 (proj1 (andb_true_iff _ _) C))). }
 unfold PipelineImmRisk.consumers;cbv zeta;fold i x.
 split.
 - intros K _ _ _ a b G.
   destruct (PipelineIntegerRaised.grant _ _ _ _ L E N K T A a b G O) as [U V].
   exact (proj1 (PipelineIntegerMultiply.criteria x _ _ _ _ U V)
     (proj1 (PipelineIntegerMonotone.criteria x _ _ _ _ U V) (PipelineRecentCalc.same _ _ _ _ _ (transfer a b C G O K)))).
 - split;[intros [Z0 _];unfold NpcDeepVector.legal in Z0;lia|].
   split;intro K;[pose proof (StqFastTypeStore.store_opcode _ K)|pose proof (StqFastTypeStore.load_opcode _ K)];lia.
Qed.
Theorem exact:PipelineImmRisk.consumers env s j <->
 (closed=false -> PipelineImmRisk.consumers env s j).
Proof.
 split;[auto|]. intro H. destruct closed eqn:C;[exact (clear C)|exact (H eq_refl)].
Qed.
End Trace.
End PipelineRecentInteger.
