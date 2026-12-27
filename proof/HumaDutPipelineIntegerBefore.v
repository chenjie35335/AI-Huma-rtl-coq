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
From Huma Require Import HumaDutPipelineOperandReference HumaDutPipelineRegisterReference
 HumaDutPipelineIntegerReport HumaDutPipelineDivide HumaDutPipelineDivideDrive HumaDutExDiv HumaDutExDivGpr
 HumaDutExAlu HumaDutExMulLookup HumaMul HumaDutCompareReg HumaDutExCompare
 HumaDutShiftRef HumaDutShiftLookup HumaDutShiftProducer HumaDutAddImmediate HumaDutAddProducer
 HumaDutLogicProducer HumaDutCompareImm HumaDutNpcNextIndirect HumaDutNpcNextStep
 HumaDutSeqCompare HumaDutSeqFetch HumaDutRdLookup HumaDutReadZero HumaDutLoadDecode HumaDutPipelineStoreMasks
 HumaDutStqDataVersion HumaDutPipelineIntegerWalk HumaDutPipelineWidth HumaDutLoadFetch.
Module PipelineIntegerBefore.
Inductive eval (x a b:Z):Z -> Prop :=
| basic c:ExAlu.encoding x c -> eval x a b (ExAlu.result c a b)
| compare c:CompareReg.encoding x c -> eval x a b (ExCompare.answer c a b)
| shift c:ShiftRef.encoding x false c -> eval x a b (ShiftRef.result c a (bitSlice b 0 5))
| mul c:ExMulLookup.encoding x c -> eval x a b (HumaMul.expected c a b)
| divrem:PipelineDivide.encoding x ->
 eval x a b (ExDiv.DC.expected (PipelineDivideDrive.model (bitSlice x 12 15) a b))
| addi:AddProducer.encoding x -> eval x a b ((a+NpcNextIndirect.immediate x) mod 2^32)
| logici c:LogicProducer.encoding x c -> eval x a b (ExAlu.result c a (NpcNextIndirect.immediate x))
| cmpi c:CompareImm.encoding x c -> eval x a b (ExCompare.answer c a (NpcNextIndirect.immediate x))
| shifti c:ShiftRef.encoding x true c -> eval x a b (ShiftRef.result c a (bitSlice x 20 25)).
Lemma total x a b:GprPositiveLookup.encoding x -> (x mod 128=51 \/ x mod 128=19) ->
 exists y,eval x a b y.
Proof.
 intros K [O|O].
 - destruct (Z.eq_dec (bitSlice x 25 32) 1) as [M|M].
   + destruct (PipelineIntegerReport.extended x O M) as [[c C]|D].
     * eexists;exact (mul _ _ _ c C).
     * eexists;exact (divrem _ _ _ D).
   + destruct (PipelineIntegerReport.registers x O K M) as [[_ [[c C]|[c C]]]|[c C]].
     * eexists;exact (compare _ _ _ c (conj O C)).
     * eexists;exact (shift _ _ _ c (conj O C)).
     * eexists;exact (basic _ _ _ c C).
 - destruct K as [H|[H|[[H _]|[_ V]]]];try lia.
   assert (B:0<=bitSlice x 12 15<8) by exact (bitSlice_bounds 12 15 x).
   assert (D:bitSlice x 12 15=0 \/ bitSlice x 12 15=1 \/ bitSlice x 12 15=2 \/
    bitSlice x 12 15=3 \/ bitSlice x 12 15=4 \/ bitSlice x 12 15=5 \/ bitSlice x 12 15=6 \/ bitSlice x 12 15=7) by lia.
   destruct D as [D|[D|[D|[D|[D|[D|[D|D]]]]]]].
   + eexists;exact (addi _ _ _ (conj O D)).
   + eexists;apply (shifti _ _ _ ShiftRef.SLL). unfold ShiftRef.encoding;cbn;lia.
   + eexists;exact (cmpi _ _ _ true (conj O D)).
   + eexists;exact (cmpi _ _ _ false (conj O D)).
   + eexists;exact (logici _ _ _ ExAlu.XOR (conj O (conj D eq_refl))).
   + destruct V as [V|[V|[V _]]];[lia|eexists;exact (shifti _ _ _ ShiftRef.SRL (conj O (conj D V)))|
     eexists;exact (shifti _ _ _ ShiftRef.SRA (conj O (conj D V)))].
   + eexists;exact (logici _ _ _ ExAlu.OR (conj O (conj D eq_refl))).
   + eexists;exact (logici _ _ _ ExAlu.AND (conj O (conj D eq_refl))).
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis K:GprPositiveLookup.encoding x.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis A:PipelineFetchReport.accepts old i=true.
Let Act:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Let src b:=StqDataVersion.fetch s (PipelineRegisterReference.version old j i x b).
Let pc0:=Capture.prior old i pc pc_in.
Lemma accepted:LoadDecode.accepted st=true.
Proof.
 pose proof (PipelineFetchReport.integer_clear _ _ _ _ L E N F I K A) as C.
 pose proof (Arithmetic.common _ _ _ _ L E (PipelineArithmetic.normal_clear _ _ _ _ L N E
   (conj C K))) as D.
 exact (proj1 (proj2 (NormalBank.details _ _ _ D))).
Qed.
Lemma instr:word st 209152=x.
Proof.
 pose proof (LoadFetch.fetch _ _ _ _ L Act) as Y. fold st i in Y.
 rewrite accepted in Y. exact (eq_trans Y (PipelineStoreMasks.raw _ _ _ _ L E N)).
Qed.
Lemma inputs:x mod 128=51 -> word st 215200=src false /\ word st 215215=src true.
Proof.
 intro O. destruct (PipelineWidth.instruction _ _ _ _ L N E) as [M W]. fold i x in W.
 pose proof (PipelineOperandReference.regpair _ _ _ _ L E accepted M) as R.
 fold i old st in R. rewrite <-W in R. split;[exact (R K O false)|exact (R K O true)].
Qed.
Lemma first_operand:x mod 128=19 -> word st 215200=src false.
Proof.
 intro O. destruct (PipelineWidth.instruction _ _ _ _ L N E) as [M W]. fold i x in W.
 pose proof (PipelineOperandReference.immediate _ _ _ _ L E accepted M) as R.
 fold i old st in R. rewrite <-W in R. exact (R K O).
Qed.
Lemma imm:(AddImmediate.supported (LoadHistory.key x) \/ exists c,ShiftRef.encoding x true c) ->
 word st 21386=NpcNextIndirect.immediate x.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (AddImmediate.all_immediates d st H Act accepted) as Y. rewrite instr in Y. exact Y.
Qed.
Lemma reference y:eval x (src false) (src true) y -> UValue.write st x pc0=Some y.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 intros V. destruct V as [c C|c C|c C|c C|C|C|c C|c C|c C].
 - destruct (inputs (proj1 C)) as [P Q]. rewrite (ExAlu.write d st x c _ H C),P,Q. reflexivity.
 - destruct (inputs (proj1 C)) as [P Q]. rewrite (CompareReg.write d st x c _ H C),P,Q. reflexivity.
 - destruct (inputs (proj1 C)) as [P Q]. rewrite (ShiftLookup.write d st x false c _ H C).
   rewrite <-P,<-Q. reflexivity.
 - destruct (inputs (proj1 C)) as [P Q]. rewrite (ExMulLookup.write d st x c _ H C),P,Q. reflexivity.
 - destruct (inputs (proj1 C)) as [P Q]. rewrite <-P,<-Q.
   exact (ExDivGpr.write _ _ _ _ _ _ _ L (PipelineDivide.shape x _ _ C) (conj eq_refl eq_refl)).
 - destruct C as [O B].
   assert (Y:word st 21386=NpcNextIndirect.immediate x).
   { apply imm. left;left. unfold LoadHistory.key,LoadHistory.funct3. rewrite B.
     rewrite <- SeqFetch.key_low,NormalBank.low,O. reflexivity. }
   unfold UValue.write,RdLookup.source. rewrite O,(AddProducer.lookup st x _ (conj O B) AddProducer.found).
   lazymatch goal with |- ?lhs = _ => change lhs with (Some (word st 212477)) end. rewrite (NpcNextStep.add_reg d st H),Y. unfold SeqCompare.a. rewrite (first_operand O). reflexivity.
 - destruct C as [O [B T]].
   assert (Y:word st 21386=NpcNextIndirect.immediate x).
   { apply imm. left. unfold LoadHistory.key,LoadHistory.funct3. rewrite B.
     rewrite <- SeqFetch.key_low,NormalBank.low,O.
     unfold AddImmediate.supported. destruct c;try discriminate;cbn;auto 8. }
   unfold UValue.write,RdLookup.source.
   rewrite O,(LogicProducer.lookup c st x _ (conj O (conj B T)) (LogicProducer.found c T)).
   lazymatch goal with |- ?lhs = _ => change lhs with (Some (word st (ReadZero.id (LogicProducer.port c)))) end.
   rewrite (LogicProducer.reference d st c H T),Y,(first_operand O). reflexivity.
 - destruct C as [O B].
   assert (Y:word st 21386=NpcNextIndirect.immediate x).
   { apply imm. left. unfold LoadHistory.key,LoadHistory.funct3. rewrite B.
     rewrite <- SeqFetch.key_low,NormalBank.low,O.
     unfold AddImmediate.supported. destruct c;cbn;auto 8. }
   unfold UValue.write,RdLookup.source. rewrite O,(CompareImm.lookup c st x _ (conj O B) (CompareImm.found c)).
   lazymatch goal with |- ?lhs = _ => change lhs with (Some (word st (CompareImm.port c))) end.
   rewrite (CompareImm.reference d st c H),Y. unfold SeqCompare.a. rewrite (first_operand O). reflexivity.
 - rewrite (ShiftLookup.write d st x true c _ H C).
   lazymatch goal with |- ?lhs = _ => change lhs with (Some (ShiftRef.result c (word st 215200) (bitSlice (word st 21386) 0 5))) end.
   rewrite (imm (or_intror (ex_intro _ c C))),ShiftProducer.low,(first_operand (proj1 C)). reflexivity.
Qed.
Definition writeback:=eval x (src false) (src true) (ExLoadReplay.read s j i).
Theorem exact:~PipelineDirect.free s j i x ->
 (PipelineIntegerWalk.writeback env s j <-> writeback).
Proof.
 intro NF. assert (NZ:bitSlice x 7 12<>0) by (intro Z;apply NF;now left).
 assert (O:x mod 128=51 \/ x mod 128=19).
 { destruct (Z.eq_dec (x mod 128) 51);[now left|].
   destruct (Z.eq_dec (x mod 128) 19);[now right|].
   exfalso. apply NF. right. split;intro U;contradiction. }
 split.
 - intro W. destruct (total x (src false) (src true) K O) as [y V].
   pose proof (reference _ V) as R.
   assert (D:UValue.write st x pc0=Some (ExLoadReplay.read s j i)) by exact (W NZ).
   rewrite D in R. injection R as R. unfold writeback. now rewrite R.
 - intros W _. exact (reference _ W).
Qed.
End Report.
End PipelineIntegerBefore.
