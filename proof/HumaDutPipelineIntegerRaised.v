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
From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutBus HumaDutPriority HumaDutEdge HumaDutGprOrigin
 HumaDutStqFastTypeQNoA HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.
Import Bus.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRob HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutWbRobCommit
 HumaDutLoadCore HumaDutReadZero.
From Huma Require Import HumaDutStqFastTypeQBHeldSelectAlu HumaDutReadZero HumaDutPipelineDelivery
 HumaDutGprIqLayout.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprIqGrant HumaDutGprOrigin HumaDutBus.

From Huma Require Import HumaDutPipelineRegisterReference HumaDutStqDataVersion.
From Huma Require Import HumaDutWbRobOrdinary HumaDutEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutCsrPathIqOperandAlu HumaDutPipelineRegisterVersion
 HumaDutNpcDeepLdIqReads HumaDutNpcDeepLdIqNetworks HumaDutNpcDeepLdIqPrf HumaDutWbRobTransition
 HumaDutPipelineWidth HumaDutSequential HumaDutArithmetic HumaDutStqFastTypeQNoA HumaDutSlots
 HumaDutGuard.

From Huma Require Import HumaDutLdEnable HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBHeldSeedOnce
 HumaDutStqFastTypeQBHeldWideTime HumaDutCsrPathIqOperandSent HumaDutCsrPathIqOperandMap
 HumaDutCsrPathIqOperandMask HumaDutCsrPathIqSrcRead HumaDutCsrPathIqOperandIssue
 HumaDutNpcDeepLdIqWakeRead HumaDutNpcDeepLdIqWakeAccount HumaDutAddMove HumaDutNpcDeepLdIqFetch.

From Huma Require Import HumaDutPipelineOperandGrant HumaDutPipelineOperandReference
 HumaDutGprPositiveLookup.
From Huma Require Import HumaDutNpcDeepLdIqFeed.
From Huma Require Import HumaDutNpcDeepLdIqLsuStable.
From Huma Require Import HumaDutPipelineAluEffect HumaDutPipelineAluReplay
 HumaDutStqFastTypeQBHeldRelay HumaDutExAlu.
From Huma Require Import HumaDutPipelineIntegerGrant HumaDutPipelineIntegerWbBits HumaDutPipelineIntegerWbCross
 HumaDutCsrPathIqOperandImmediate HumaDutStqFastTypeQBDVersion HumaDutCsrPathIqOperandMap HumaDutPipelineBranchDelta
 HumaDutNpcDeepLdIqPrf HumaDutNpcDeepLdIqReads HumaDutPc.
Module PipelineIntegerRaised.
Import Bus ReadZero Frame LoadLogic.
Import PipelineDualDecide PipelineWakeFind WbRobRetained WbRobNonzero PipelineIntegerGrant.
Definition up a u:=Z.lor a u=a /\ 0<=u<=a /\ a<2^32.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let n:=RobPhysical.index old i.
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
Hypothesis NF:~PipelineDirect.free s j i x.
Let NZ:bitSlice x 7 12<>0:=fun Z=>NF (or_introl Z).
Let D:PipelineArithmetic.decoded env s j:=conj (PipelineFetchReport.integer_clear _ _ _ _ L E N F I K Y) K.
Let Normal:=PipelineArithmetic.normal_clear _ _ _ _ L N E D.
Lemma grows t m u q b:
 allocated_lane s j n t m -> (u<6 /\ S q<j)%nat -> GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 (x mod 128=51 \/ x mod 128=19 /\ b=false) ->
 let v:=PipelineRegisterReference.version old j i x b in 0<snd v<128 ->
 let a:=NpcDeepLdIqNetworks.read (fst(s q)) (snd v) in Z.lor a (StqDataVersion.fetch s v)=a.
Proof.
 intros B U G O v V a.
 destruct (Z.eq_dec (Z.lor a (StqDataVersion.fetch s v)) a) as [Eq|Diff];[exact Eq|].
 assert (Ne:a<>StqDataVersion.fetch s v) by (intros Eq;rewrite <-Eq,Z.lor_diag in Diff;contradiction).
 exfalso. apply Ne.
 refine (PipelineDualRead.read _ _ _ _ _ t m u q b L E N (proj1 Normal) O
    (StqFastTypeQNoA.plain _ _ _ _ L N0) B U G V _).
 intros h d z P W. apply (PipelineStoreBoth.resolve _ _ _ _ L N0).
 - unfold stamp. destruct (z<?4)%nat;lia.
 - intro J. right. intros r R X Z H C. apply Diff.
   assert (Time:(S t<q)%nat) by (destruct G as (g&l&f&[I0 _]&_);lia).
   pose proof (PipelineIntegerWbCross.later _ _ _ _ L E N0 t m q b h d z B ltac:(lia) V P W Ne) as Ch.
   pose proof (PipelineIntegerWbBits.grows s (stamp h z) q d v ltac:(lia) Ch) as Or.
   destruct Ch as (_&_&w&f&_&_&_&Read&_). fold old i x v in Read. unfold a. rewrite Read. exact Or.
Qed.
Lemma source t m u q b:
 allocated_lane s j n t m -> (u<6 /\ S q<j)%nat -> GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 (x mod 128=51 \/ x mod 128=19 /\ b=false) ->
 up (NpcDeepLdIqPrf.source (fst(s q)) b u) (src b).
Proof.
 intros B [U J] G O.
 pose proof (DutEdge.previous _ _ _ _ L) as K0.
 pose proof (prefix _ _ _ _ q K0 ltac:(lia)) as Qq.
 pose proof (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E N B))) as Win.
 assert (Run:forall v,(S t<=v<q)%nat -> flag (fst(s v)) PhysicalGuard.running=true).
 { intros v V. exact (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ v K0 ltac:(lia)) (proj1 (Win v ltac:(lia)))). }
 destruct (PipelineOperandGrant.packet _ _ _ _ _ _ _ L E B (proj1 Normal) ltac:(change (x mod 128<>0);destruct O as [Y0|[Y0 _]];lia)) as [X F0].
 pose (v:=PipelineRegisterReference.version old j i x b).
 assert (Bounds:0<=NpcDeepLdIqPrf.source (fst(s q)) b u<2^32).
 { destruct (Frame.at_edge _ _ _ _ Qq) as [d H].
   destruct (NpcDeepLdIqFeed.cert _ U) as (_&_&_&_&Left&Right&_).
   destruct (NpcDeepLdIqReads.pair _ _ _ _ _ Qq U) as [L0 R0].
   destruct b.
   - rewrite <-R0. exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ Right)).
   - rewrite <-L0. exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ Left)). }
 assert (Z0:NpcDeepLdIqPrf.tag (fst(s q)) b u=snd v /\
   NpcDeepLdIqPrf.source (fst(s q)) b u=(if snd v=?0 then 0 else NpcDeepLdIqNetworks.read (fst(s q)) (snd v))).
 { destruct O as [Op|[O ->]].
   - assert (Y0:GprOriginMatch.insn (WbRobOrdinary.packet s t m) mod 128=51) by (rewrite <-X;exact Op).
     destruct (CsrPathIqOperandAlu.issued _ _ _ _ _ _ _ Qq U (proj1 (proj2 B)) Run G Y0 F0) as (r&h&W&All).
     specialize (All b). cbv zeta in All. rewrite <-X in All. fold x in All.
     rewrite (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ x b L E N B W) in All. exact All.
   - assert (Op:GprOriginMatch.insn (WbRobOrdinary.packet s t m) mod 128=19 \/
       GprOriginMatch.insn (WbRobOrdinary.packet s t m) mod 128=23 \/
       GprOriginMatch.insn (WbRobOrdinary.packet s t m) mod 128=55) by (rewrite <-X;now left).
     destruct (CsrPathIqOperandImmediate.issued _ _ _ _ _ _ _ Qq U (proj1 (proj2 B)) Run G Op F0)
       as (r&h&W&Tag&Y0&All).
     rewrite <-X in Tag,All. fold x in Tag,All.
     unfold CsrPathIqOperandImmediate.register in Tag,All. rewrite O in Tag,All.
     pose proof (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ x false L E N B W) as Name.
     unfold v. fold old in Name. rewrite <-Name. exact (conj Tag All). }
 destruct Z0 as [Tag Value].
 assert (Range:0<=snd v<128).
 { rewrite <-Tag. unfold NpcDeepLdIqPrf.tag,NpcDeepLdIqPrf.part,pick,ReadZero.t.
   destruct b;[exact (bitSlice_bounds 144 151 _)|exact (bitSlice_bounds 151 158 _)]. }
 assert (Or:Z.lor (NpcDeepLdIqPrf.source (fst(s q)) b u) (src b)=NpcDeepLdIqPrf.source (fst(s q)) b u).
 { rewrite Value. destruct (Z.eqb_spec (snd v) 0) as [Z|Z].
   - unfold src,StqDataVersion.fetch. fold v. rewrite Z. reflexivity.
   - exact (grows t m u q b B (conj U J) G O ltac:(fold v;lia)). }
 refine (conj Or (conj _ (proj2 Bounds))).
 destruct (Z.eq_dec (NpcDeepLdIqPrf.source (fst(s q)) b u) (src b)) as [Eq|Ne];[lia|].
 pose proof (PipelineBranchDelta.increasing _ _ Bounds Ne Or). lia.
Qed.
Lemma grant a b:PipelineIntegerGrant.grant env s j a b ->
 (x mod 128=51 \/ x mod 128=19) -> up a (src false) /\ (x mod 128=51 -> up b (src true)).
Proof.
 intros (t&m&p&u&q&B&P&Cl&U&En&Id&Q&G&->&->) O.
 pose proof (PipelineIntegerGrant.age _ _ _ _ _ _ Q) as Age.
 destruct (NpcDeepLdIqReads.pair _ _ _ q _ (prefix _ _ _ _ q L ltac:(lia)) U) as [X Z].
 rewrite X,Z. split.
 - apply (source t m u q false B ltac:(lia) G). tauto.
 - intro Op. exact (source t m u q true B ltac:(lia) G (or_introl Op)).
Qed.
End Report.
End PipelineIntegerRaised.
