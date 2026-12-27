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
Module PipelineImmSaturated.
Import PipelineIntegerBits PipelineIntegerRaised PipelineIntegerGrowth.

(* The read seen by the ALU is an OR extension of the architectural value.
   These tests only inspect the original value and the instruction. *)
Definition safe x u :=
 let m:=NpcNextIndirect.immediate x in
 let n:=bitSlice x 20 25 in
 let f:=bitSlice x 12 15 in
 if f=?7 then Z.land u m=?m else
 if f=?6 then Z.lor u m=?2^32-1 else
 if f=?3 then m<=?u else
 if f=?2 then (2^31<=?u) && (m<=?u) else
 if f=?1 then u mod 2^(32-n)=?2^(32-n)-1 else
 if f=?5 then 2^32-2^n<=?u else u=?2^32-1.
Lemma left a u n:up a u -> 0<=n<32 -> u mod 2^(32-n)=2^(32-n)-1 ->
 shift ShiftRef.SLL a n u n.
Proof.
 intros [O _] N S0 p P. cbn [PipelineIntegerBits.source].
 destruct (Z_lt_dec (p-n) 0) as [M|M];[now rewrite !Z.testbit_neg_r by lia|].
 pose proof (proj1 (PipelineIntegerWbBits.low a u (32-n) ltac:(lia) O)) as B.
 pose proof (Z.mod_pos_bound a (2^(32-n)) (Z.pow_pos_nonneg 2 (32-n) ltac:(lia) ltac:(lia))).
 assert (R:a mod 2^(32-n)=u mod 2^(32-n)) by lia.
 rewrite <-(Z.mod_pow2_bits_low a (32-n) (p-n)) by lia.
 rewrite R,Z.mod_pow2_bits_low by lia. reflexivity.
Qed.
Lemma right a u n c:up a u -> 0<=n<32 -> 2^32-2^n<=u ->
 (c=ShiftRef.SRL \/ c=ShiftRef.SRA) -> shift c a n u n.
Proof.
 intros (_&U&A) N S0 C.
 assert (P:2^n<=2^31) by (apply Z.pow_le_mono_r;lia).
 assert (Q:2^(32-n)*2^n=2^32) by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
 assert (Pos:0<2^n) by (apply Z.pow_pos_nonneg;lia).
 assert (Unsigned:forall x,u<=x<=a -> Z.shiftr x n=2^(32-n)-1).
 { intros x X. rewrite Z.shiftr_div_pow2 by lia. symmetry.
   apply Z.div_unique with (r:=x-2^32+2^n);[left;lia|nia]. }
 assert (Signed:forall x,u<=x<=a -> Z.shiftr (SeqCompare.signed x) n= -1).
 { intros x X. rewrite Z.shiftr_div_pow2,signed by lia.
   rewrite (proj2 (Z.ltb_ge x (2^31)) ltac:(lia)). symmetry.
   apply Z.div_unique with (r:=x-2^32+2^n);[left;lia|lia]. }
 apply shift_ok. destruct C as [->| ->];unfold ShiftRef.result;
 [rewrite (Unsigned a ltac:(lia)),(Unsigned u ltac:(lia))|rewrite (Signed a ltac:(lia)),(Signed u ltac:(lia))];reflexivity.
Qed.
Lemma criteria x a b u v:x mod 128=19 -> up a u -> safe x u=true ->
 PipelineIntegerMultiply.unchanged x a b u v.
Proof.
 intros O G S0. pose proof G as [Or [U A]].
 assert (M:0<=NpcNextIndirect.immediate x<2^32) by
    exact (ArbBus.range _ _ 20 12 ltac:(lia) ltac:(lia)).
 assert (N:0<=bitSlice x 20 25<32) by exact (bitSlice_bounds 20 25 x).
 unfold safe in S0;cbv zeta in S0.
 unfold PipelineIntegerMultiply.unchanged. repeat apply conj.
 - intros c [W _];congruence.
 - intros c [W _];congruence.
 - intros c [W _];discriminate || congruence.
 - intros c [W _];congruence.
 - intros [W _];congruence.
 - intros [_ F]. rewrite F in S0. change ((u=?2^32-1)=true) in S0. apply Z.eqb_eq in S0;lia.
 - intros c [_ [F L]]. rewrite F in S0. destruct c;try discriminate.
   + change ((Z.land u (NpcNextIndirect.immediate x)=?NpcNextIndirect.immediate x)=true) in S0.
     apply Z.eqb_eq in S0. intros p P.
     pose proof (f_equal (fun z=>Z.testbit z p) S0) as B. cbn beta in B. rewrite Z.land_spec in B.
     intros [[[_ D] Y]|[[D Y] _]];[rewrite D,Y in B;discriminate B|rewrite D in Y;discriminate Y].
   + change ((Z.lor u (NpcNextIndirect.immediate x)=?2^32-1)=true) in S0.
     apply Z.eqb_eq in S0. intros p P.
     pose proof (f_equal (fun z=>Z.testbit z p) S0) as B. cbn beta in B.
     change (2^32-1) with (Z.ones 32) in B. rewrite Z.lor_spec,Z.ones_spec_low in B by lia.
     intros [[[_ D] Y]|[[D Y] _]];[rewrite D,Y in B;discriminate B|rewrite D in Y;discriminate Y].
   + change ((u=?2^32-1)=true) in S0. apply Z.eqb_eq in S0;cbn [preserved];lia.
 - intros c [_ F]. rewrite F in S0.
   assert (P:up (NpcNextIndirect.immediate x) (NpcNextIndirect.immediate x)) by (split;[apply Z.lor_diag|lia]).
   apply (proj1 (compare_exact c a (NpcNextIndirect.immediate x) u (NpcNextIndirect.immediate x) G P)).
   destruct c;unfold PipelineIntegerBits.compare,PipelineIntegerBits.num;cbv beta iota.
   + change (((2^31<=?u) && (NpcNextIndirect.immediate x<=?u))=true) in S0.
     rewrite andb_true_iff,!Z.leb_le in S0.
     rewrite !signed by lia. repeat match goal with |- context [?r <? ?w] => destruct (Z.ltb_spec r w) end;lia.
   + change ((NpcNextIndirect.immediate x<=?u)=true) in S0. apply Z.leb_le in S0;lia.
 - intros c [_ [F _]]. rewrite F in S0. destruct c.
   + apply left;try assumption. apply Z.eqb_eq. exact S0.
   + apply right;auto. apply Z.leb_le. exact S0.
   + apply right;auto. apply Z.leb_le. exact S0.
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let src b:=StqDataVersion.fetch s (PipelineRegisterReference.version old j i x b).
Definition closed:=(x mod 128=?19) && safe x (src false).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Hypothesis K:GprPositiveLookup.encoding x.
Hypothesis T:LdEnable.trap old=false.
Hypothesis A:CsrIrq.arbitration old st.
Lemma clear:closed=true -> PipelineIntegerMultiply.check env s j.
Proof.
 unfold closed. rewrite andb_true_iff,Z.eqb_eq.
 intros [O S0] _ _ _ a b G.
 exact (criteria x a b (src false) (src true) O
   (proj1 (PipelineIntegerRaised.grant _ _ _ _ L E N K T A a b G (or_intror O))) S0).
Qed.
Theorem exact:PipelineIntegerMultiply.check env s j <->
 (closed=false -> PipelineIntegerMultiply.check env s j).
Proof.
 split;[auto|]. intro H. destruct closed eqn:C;[exact (clear C)|exact (H eq_refl)].
Qed.
End Trace.
End PipelineImmSaturated.
From Huma Require Import HumaDutPipelineBranch HumaDutPipelineBranchDelta HumaDutPipelineStoreExtra
 HumaDutPipelineLoadExtra HumaDutStqFastTypeStore HumaDutLoadHistory HumaDutStqProtocol HumaDutNpcDeepVector.
Module PipelineImmRisk.
Definition consumers (env:nat->State) (s:nat->IFF) (j:nat):=
 let x:=GprOriginMatch.insn (GprOrigin.source s j (Slots.slot (env(S j)))) in
 (GprPositiveLookup.encoding x -> PipelineIntegerMultiply.check env s j) /\
 (PipelineBranch.supported x -> PipelineBranchDelta.check env s j) /\
 (StqProtocol.stores (LoadHistory.key x)=true -> PipelineStoreExtra.address_ok env s j /\ PipelineStoreExtra.data_ok env s j) /\
 (LoadHistory.loads (LoadHistory.key x)=true ->
  ~PipelineLoadExtra.harmful env s j).
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Hypothesis T:LdEnable.trap old=false.
Hypothesis A:CsrIrq.arbitration old st.
Theorem closed:PipelineImmSaturated.closed env s j=true -> consumers env s j.
Proof.
 intro H. pose proof (proj1 (andb_true_iff _ _) H) as [O _]. apply Z.eqb_eq in O.
 unfold consumers;cbv zeta;fold i x. fold i x in O.
 split;[intro K;exact (PipelineImmSaturated.clear _ _ _ _ L E N K T A H)|].
 split;[intros [Z0 _];unfold NpcDeepVector.legal in Z0;lia|].
 split;intro K;[pose proof (StqFastTypeStore.store_opcode _ K)|pose proof (StqFastTypeStore.load_opcode _ K)];lia.
Qed.
Theorem exact:consumers env s j <->
 (PipelineImmSaturated.closed env s j=false -> consumers env s j).
Proof.
 split;[auto|]. intro H. destruct (PipelineImmSaturated.closed env s j) eqn:C;[exact (closed C)|exact (H eq_refl)].
Qed.
End Trace.
End PipelineImmRisk.
