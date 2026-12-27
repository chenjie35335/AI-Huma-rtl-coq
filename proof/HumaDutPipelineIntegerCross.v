From Huma Require Import HumaDutPipelineIntegerWbCross.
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
From Huma Require Import HumaDutPipelineIntegerGrant HumaDutPipelineIntegerConstant HumaDutPipelineIntegerDelta
 HumaDutPipelineIntegerReplay HumaDutPipelineWakeEarly HumaDutNpcDeepLdIqVersion HumaDutPipelinePending
 HumaDutPipelineJoint HumaDutStqFastHistory HumaDutStqFastTypeQBHeldTime HumaDutCsrPathIqOperandMap
 HumaDutAddMove HumaDutStateNextLocal HumaDutRobDoneOrigin HumaDutStateNextProducer.
Module PipelineIntegerCross.
Import PipelineDualDecide PipelineWakeFind PipelineIntegerGrant.
Import Frame Bus WbRob WbRobRetained WbRobNonzero LoadLogic ReadZero StqFastTypeQBHeldSelectAlu
 WbRobTransition PipelineImmediateEval PipelineImmediateTrace.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let n:=RobPhysical.index old i.
Definition hit t q:=exists b h d z,
 (x mod 128=51 \/ x mod 128=19 /\ b=false) /\
 (let v:=PipelineRegisterReference.version old j i x b in 0<snd v<128 /\
 (h<q /\ z<18)%nat /\ pulse s t (snd v) h d z /\
 (17<=stamp h z)%nat /\ conflict (fst(s(stamp h z))) d /\
 PipelineIntegerWbCross.changed s (stamp h z) q (fst v) d (snd v)).
Definition active:=exists t m p u q,
 allocated_lane s j n t m /\ (S(S t)<=p<j)%nat /\ clears s p n /\
 (u<6)%nat /\ enabled (fst(s p)) (win u)=true /\ rob_idx (fst(s p)) (win u)=Z.of_nat n /\
 PipelineIntegerGrant.origin env s j p u q /\ GprIqGrant.route s t m q (GprIqLayout.arg u) /\ hit t q.
Definition check:=~PipelineIntegerConstant.fixed env s j -> active ->
 ~PipelineDirect.free s j i x -> PipelineIntegerDelta.transparent env s j.
Lemma original:active -> PipelineIntegerGrant.active env s j.
Proof.
 intros (t&m&p&u&q&B&P&Cl&U&En&Id&Q&G&b&h&d&z&O&V&Y&W&J&C&D).
 exists t,m,p,u,q. refine (conj B (conj P (conj Cl (conj U (conj En (conj Id (conj Q (conj G _)))))))).
 exists b,h,d,z. refine (conj O (conj V (conj Y (conj W (conj J (conj C _)))))).
 destruct D as [(r&a&_&_&_&_&_&_&_&_&_&_&_&_&R&X&M) _].
 fold old i x. unfold StqDataVersion.fetch.
 rewrite (proj2 (Z.eqb_neq (snd (PipelineRegisterReference.version old j i x b)) 0) ltac:(lia)),R,X. exact M.
Qed.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:=StqFastTypeQNoA.plain _ _ _ _ L N0.
Let I:=(proj1 (RobPhysical.event _ _ _ _ _ L E)).
Theorem narrow:PipelineIntegerGrant.active env s j -> active.
Proof.
 intros (t&m&p&u&q&B&P&Cl&U&En&Id&Q&G&b&h&d&z&O&V&Y&W&J&C&D).
 exists t,m,p,u,q. refine (conj B (conj P (conj Cl (conj U (conj En (conj Id (conj Q (conj G _)))))))).
 exists b,h,d,z. refine (conj O (conj V (conj Y (conj W (conj J (conj C _)))))).
 pose proof (PipelineIntegerGrant.age _ _ _ _ _ _ Q) as Age.
 assert (T:(S t<q)%nat) by (destruct G as (g&l&a&[R _]&_);lia).
 exact (PipelineIntegerWbCross.later _ _ _ _ L E N0 t m q b h d z B ltac:(lia) V Y W D).
Qed.
Theorem exact:PipelineIntegerDelta.check env s j <-> check.
Proof.
 split;intros U Z C NF;[exact (U Z (original C) NF)|exact (U Z (narrow C) NF)].
Qed.
End Report.
End PipelineIntegerCross.
