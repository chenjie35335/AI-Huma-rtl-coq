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
Module PipelineIntegerDelta.
Import PipelineIntegerBefore PipelineIntegerBits.
Definition divide_at f:=divide (negb (StqWrite.cut f 0 1=?1)) (StqWrite.cut f 1 1=?1).
Definition unchanged x a b u v:=
 (forall c,ExAlu.encoding x c -> alu c a b u v) /\
 (forall c,CompareReg.encoding x c -> compare c a b u v) /\
 (forall c,ShiftRef.encoding x false c -> shift c a (bitSlice b 0 5) u (bitSlice v 0 5)) /\
 (forall c,ExMulLookup.encoding x c -> product c a b u v) /\
 (PipelineDivide.encoding x -> divide_at (bitSlice x 12 15) a b u v) /\
 (AddProducer.encoding x -> none32 (a-u)) /\
 (forall c,LogicProducer.encoding x c -> alu c a (NpcNextIndirect.immediate x) u (NpcNextIndirect.immediate x)) /\
 (forall c,CompareImm.encoding x c -> compare c a (NpcNextIndirect.immediate x) u (NpcNextIndirect.immediate x)) /\
 (forall c,ShiftRef.encoding x true c -> shift c a (bitSlice x 20 25) u (bitSlice x 20 25)).
Lemma addi_ok a u z: (a+z) mod 2^32=(u+z) mod 2^32 <-> none32 (a-u).
Proof. rewrite sub. replace (a+z-(u+z)) with (a-u) by ring. reflexivity. Qed.
Lemma div_ok f a b u v:
 ExDiv.DC.expected (PipelineDivideDrive.model f a b)=ExDiv.DC.expected (PipelineDivideDrive.model f u v)
 <-> divide_at f a b u v.
Proof. unfold divide_at. destruct (StqWrite.cut f 1 1=?1) eqn:R;
 unfold ExDiv.DC.expected,PipelineDivideDrive.model;cbn [ExDiv.DC.rem_op ExDiv.DC.signed ExDiv.DC.lhs ExDiv.DC.rhs];rewrite R;
 [exact (divide_ok _ true a b u v)|exact (divide_ok _ false a b u v)].
Qed.
Lemma all x a b u v:(forall r t,eval x a b r -> eval x u v t -> r=t) -> unchanged x a b u v.
Proof.
 intro H. unfold unchanged. repeat apply conj.
 - intros c K. apply alu_ok. exact (H _ _ (basic _ _ _ c K) (basic _ _ _ c K)).
 - intros c K. apply compare_ok. exact (H _ _ (PipelineIntegerBefore.compare _ _ _ c K) (PipelineIntegerBefore.compare _ _ _ c K)).
 - intros c K. apply shift_ok. exact (H _ _ (PipelineIntegerBefore.shift _ _ _ c K) (PipelineIntegerBefore.shift _ _ _ c K)).
 - intros c K. apply product_ok. exact (H _ _ (mul _ _ _ c K) (mul _ _ _ c K)).
 - intro K. apply div_ok. exact (H _ _ (divrem _ _ _ K) (divrem _ _ _ K)).
 - intro K. apply (addi_ok _ _ (NpcNextIndirect.immediate x)). exact (H _ _ (addi _ _ _ K) (addi _ _ _ K)).
 - intros c K. apply alu_ok. exact (H _ _ (logici _ _ _ c K) (logici _ _ _ c K)).
 - intros c K. apply compare_ok. exact (H _ _ (cmpi _ _ _ c K) (cmpi _ _ _ c K)).
 - intros c K. apply shift_ok. exact (H _ _ (shifti _ _ _ c K) (shifti _ _ _ c K)).
Qed.
Lemma transfer x a b u v r:unchanged x a b u v -> eval x a b r -> eval x u v r.
Proof.
 intros (A&C&S0&M&D&B&X&Y&Z) H. destruct H as [c K|c K|c K|c K|K|K|c K|c K|c K].
 - rewrite (proj2 (alu_ok _ _ _ _ _) (A _ K)). exact (basic _ _ _ c K).
 - rewrite (proj2 (compare_ok _ _ _ _ _) (C _ K)). exact (PipelineIntegerBefore.compare _ _ _ c K).
 - rewrite (proj2 (shift_ok _ _ _ _ _) (S0 _ K)). exact (PipelineIntegerBefore.shift _ _ _ c K).
 - rewrite (proj2 (product_ok _ _ _ _ _) (M _ K)). exact (mul _ _ _ c K).
 - rewrite (proj2 (div_ok _ _ _ _ _) (D K)). exact (divrem _ _ _ K).
 - rewrite (proj2 (addi_ok _ _ (NpcNextIndirect.immediate x)) (B K)). exact (addi _ _ _ K).
 - rewrite (proj2 (alu_ok _ _ _ _ _) (X _ K)). exact (logici _ _ _ c K).
 - rewrite (proj2 (compare_ok _ _ _ _ _) (Y _ K)). exact (cmpi _ _ _ c K).
 - rewrite (proj2 (shift_ok _ _ _ _ _) (Z _ K)). exact (shifti _ _ _ c K).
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
Let I:=proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A).
Let F:=PipelineIntegerBundle.quiet _ _ _ _ L E N0 K T.
Let Y:=proj1 (PipelineFetchReport.integer25 _ _ _ _ L E N F I K)
 (proj1 (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) A)).
Definition transparent:=forall a b,PipelineIntegerGrant.grant env s j a b ->
 unchanged x a b (src false) (src true).
Definition check:=~PipelineIntegerConstant.fixed env s j -> PipelineIntegerGrant.active env s j ->
 ~PipelineDirect.free s j i x -> transparent.
Theorem grant:~PipelineDirect.free s j i x ->
 (PipelineIntegerGrant.check env s j <-> transparent).
Proof.
 intro NF. split.
 - intros (c&d&z&G&R&V) a b H. apply all. intros r t B D.
   pose proof (PipelineIntegerGrant.actual _ _ _ _ L E N0 K T A NF _ _ _ G R) as X.
   pose proof (PipelineIntegerGrant.actual _ _ _ _ L E N0 K T A NF _ _ _ H B) as U.
   pose proof (PipelineIntegerBefore.reference _ _ _ _ L E N0 K F I Y _ V) as C.
   pose proof (PipelineIntegerBefore.reference _ _ _ _ L E N0 K F I Y _ D) as J.
   rewrite C in J. injection J as J. exact (eq_trans (eq_sym U) (eq_trans X J)).
 - intro G. destruct (PipelineIntegerGrant.exists_grant _ _ _ _ L E N0 K T A NF) as (a&b&H).
   destruct (total x a b K (PipelineIntegerGrant.opcodes _ _ _ NF)) as [r R].
   exists a,b,r. exact (conj H (conj R (transfer _ _ _ _ _ _ (G _ _ H) R))).
Qed.
Theorem exact:PipelineIntegerConstant.check env s j <-> check.
Proof.
 split;intros U Z C NF;[apply (proj1 (grant NF))|apply (proj2 (grant NF))];exact (U Z C NF).
Qed.
End Report.
End PipelineIntegerDelta.
