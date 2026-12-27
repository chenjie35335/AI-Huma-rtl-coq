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
Module PipelineIntegerMonotone.
Import PipelineIntegerBits PipelineIntegerRaised PipelineIntegerGrowth.
Definition unchanged x a b u v:=
 (forall c,ExAlu.encoding x c -> preserved c a b u v) /\
 (forall c,CompareReg.encoding x c -> ~crosses c a b u v) /\
 (forall c,ShiftRef.encoding x false c -> shift c a (bitSlice b 0 5) u (bitSlice v 0 5)) /\
 (forall c,ExMulLookup.encoding x c -> product c a b u v) /\
 (PipelineDivide.encoding x -> PipelineIntegerDelta.divide_at (bitSlice x 12 15) a b u v) /\
 (AddProducer.encoding x -> a=u) /\
 (forall c,LogicProducer.encoding x c -> preserved c a (NpcNextIndirect.immediate x) u (NpcNextIndirect.immediate x)) /\
 (forall c,CompareImm.encoding x c -> ~crosses c a (NpcNextIndirect.immediate x) u (NpcNextIndirect.immediate x)) /\
 (forall c,ShiftRef.encoding x true c -> shift c a (bitSlice x 20 25) u (bitSlice x 20 25)).
Lemma criteria x a b u v: up a u -> (x mod 128=51 -> up b v) ->
 (PipelineIntegerDelta.unchanged x a b u v <-> unchanged x a b u v).
Proof.
 intros A B.
 assert (I:up (NpcNextIndirect.immediate x) (NpcNextIndirect.immediate x)).
 { split;[apply Z.lor_diag|].
   assert (Bound:0<=NpcNextIndirect.immediate x<2^32) by exact (ArbBus.range _ _ 20 12 ltac:(lia) ltac:(lia)).
   lia. }
 assert (Add:none32 (a-u) <-> a=u).
 { destruct A as (_&U&L). unfold none32. rewrite Z.mod_small by lia. lia. }
 split;intros (L&C&S0&M&D&P&G&R&H);unfold unchanged,PipelineIntegerDelta.unchanged;
   repeat apply conj;try assumption.
 - intros c K. exact (proj1 (operation c _ _ _ _ A (B (proj1 K))) (L _ K)).
 - intros c K. exact (proj1 (compare_exact c _ _ _ _ A (B (proj1 K))) (C _ K)).
 - intro K. exact (proj1 Add (P K)).
 - intros c K. exact (proj1 (operation c _ _ _ _ A I) (G _ K)).
 - intros c K. exact (proj1 (compare_exact c _ _ _ _ A I) (R _ K)).
 - intros c K. exact (proj2 (operation c _ _ _ _ A (B (proj1 K))) (L _ K)).
 - intros c K. exact (proj2 (compare_exact c _ _ _ _ A (B (proj1 K))) (C _ K)).
 - intro K. exact (proj2 Add (P K)).
 - intros c K. exact (proj2 (operation c _ _ _ _ A I) (G _ K)).
 - intros c K. exact (proj2 (compare_exact c _ _ _ _ A I) (R _ K)).
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let src b:=StqDataVersion.fetch s (PipelineRegisterReference.version old j i x b).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis K:GprPositiveLookup.encoding x.
Hypothesis T:LdEnable.trap old=false.
Hypothesis A:CsrIrq.arbitration old st.
Definition transparent:=forall a b,PipelineIntegerGrant.grant env s j a b ->
 unchanged x a b (src false) (src true).
Definition check:=~PipelineIntegerConstant.fixed env s j -> PipelineIntegerCross.active env s j ->
 ~PipelineDirect.free s j i x -> transparent.
Theorem exact:PipelineIntegerCross.check env s j <-> check.
Proof.
 split;intros C NF Hit D a b G;specialize (C NF Hit D a b G);
   destruct (PipelineIntegerRaised.grant _ _ _ _ L E N0 K T A a b G (PipelineIntegerGrant.opcodes _ _ _ D)) as [U V].
 - exact (proj1 (criteria x _ _ _ _ U V) C).
 - exact (proj2 (criteria x _ _ _ _ U V) C).
Qed.
End Report.
End PipelineIntegerMonotone.
