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
From Huma Require Import HumaDutPipelineIntegerConflict HumaDutPipelineDualInteger HumaDutPipelineDirect.
From Huma Require Import HumaDutPipelineIntegerGrant.
Module PipelineIntegerConstant.
Lemma saturated a: ExAlu.result ExAlu.OR a (2^32-1)=2^32-1.
Proof.
 change (Z.lor a (Z.ones 32) mod 2^32=Z.ones 32).
 rewrite <-Z.land_ones by lia. apply Z.bits_inj. intro n.
 rewrite Z.land_spec,Z.lor_spec. destruct (Z.testbit (Z.ones 32) n);now destruct (Z.testbit a n).
Qed.
Import PipelineImmediateEval.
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
Hypothesis T:LdEnable.trap old=false.
Let leftsrc:=PipelineRegisterReference.version old j i x false.
Let rightsrc:=PipelineRegisterReference.version old j i x true.
Definition extra:=match ArithmeticRoute.select x with
 | ArithmeticRoute.Cmp false c => (c=false /\ snd rightsrc=0) \/ snd leftsrc=snd rightsrc /\
     StqDataVersion.fetch s leftsrc=StqDataVersion.fetch s rightsrc
 | ArithmeticRoute.Shift false _ => snd leftsrc=0
 | _=>False end.
Lemma extra_dec:extra \/ ~extra.
Proof.
 unfold extra. destruct (ArithmeticRoute.select x) as [| |a|b c|b c|a| |];try destruct b;try tauto.
 - destruct (Bool.bool_dec c false),(Z.eq_dec (snd rightsrc) 0),
     (Z.eq_dec (snd leftsrc) (snd rightsrc)),
     (Z.eq_dec (StqDataVersion.fetch s leftsrc) (StqDataVersion.fetch s rightsrc));tauto.
 - destruct (Z.eq_dec (snd leftsrc) 0);tauto.
Qed.
Definition basic:=exists c,ExAlu.encoding x c /\ PipelineAluConstant.zeros s old j i x c.
Definition imm_fixed:=x mod 128=19 /\
 ((bitSlice x 12 15=7 /\ NpcNextIndirect.immediate x=0) \/
  (bitSlice x 12 15=6 /\ NpcNextIndirect.immediate x=2^32-1) \/
  (bitSlice x 12 15=3 /\ NpcNextIndirect.immediate x=0)).
Lemma imm_dec:imm_fixed \/ ~imm_fixed.
Proof.
 unfold imm_fixed. repeat first [apply Decidable.dec_or | apply Decidable.dec_and | apply Z.eq_decidable].
Qed.
Definition fixed_short:=imm_fixed \/ extra \/ basic.
Definition fixed:=fixed_short \/ PipelineIntegerGrant.constant_m env s j.
Definition check:=~fixed -> PipelineIntegerGrant.active env s j ->
 ~PipelineDirect.free s j i x -> PipelineIntegerGrant.check env s j.
Lemma basic_dec:basic \/ ~basic.
Proof.
 set (v:=PipelineRegisterReference.version old j i x false).
 set (w:=PipelineRegisterReference.version old j i x true).
 assert (One:forall c,(ExAlu.encoding x c /\ PipelineAluConstant.zeros s old j i x c) \/
     ~(ExAlu.encoding x c /\ PipelineAluConstant.zeros s old j i x c)).
 { intro c. unfold ExAlu.encoding, PipelineAluConstant.zeros. fold v w.
   destruct (Z.eq_dec (x mod 128) 51) as [O|O];[|right;tauto].
   destruct (Z.eq_dec (bitSlice x 12 15) (ExAlu.code c)) as [F|F];[|right;tauto].
   destruct (Z.eq_dec (bitSlice x 25 32) (ExAlu.funct7 c)) as [G|G];[|right;tauto].
   assert (B:PipelineAluConstant.cancels s c v w \/ ~PipelineAluConstant.cancels s c v w).
   { destruct c;cbn [PipelineAluConstant.cancels];
     try (destruct (Z.eq_dec (snd v) (snd w)),
       (Z.eq_dec (StqDataVersion.fetch s v) (StqDataVersion.fetch s w));tauto);
     destruct (Z.eq_dec (snd v) 0),(Z.eq_dec (snd w) 0);tauto. }
   tauto. }
 destruct (One ExAlu.ADD) as [H|A];[left;now exists ExAlu.ADD|].
 destruct (One ExAlu.SUB) as [H|B];[left;now exists ExAlu.SUB|].
 destruct (One ExAlu.AND) as [H|C];[left;now exists ExAlu.AND|].
 destruct (One ExAlu.OR) as [H|D];[left;now exists ExAlu.OR|].
 destruct (One ExAlu.XOR) as [H|G];[left;now exists ExAlu.XOR|].
 right. intros [[] H];[exact (A H)|exact (B H)|exact (C H)|exact (D H)|exact (G H)].
Qed.
Lemma decide:fixed_short \/ ~fixed_short.
Proof. unfold fixed_short. destruct imm_dec,extra_dec,basic_dec;tauto. Qed.
Hypothesis A:CsrIrq.arbitration old st.
Let I:=proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A).
Let F:=PipelineIntegerBundle.quiet _ _ _ _ L E N0 K T.
Let Y:=proj1 (PipelineFetchReport.integer25 _ _ _ _ L E N F I K)
 (proj1 (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) A)).
Theorem writeback:fixed_short -> PipelineIntegerWalk.writeback env s j.
Proof.
 intros Cases NZ.
 pose proof (PipelineFetchReport.integer_clear _ _ _ _ L E N F I K Y) as Clear.
 assert (D:PipelineArithmetic.decoded env s j) by exact (conj Clear K).
 pose proof (PipelineArithmetic.normal_clear _ _ _ _ L N E D) as Normal.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
 destruct Cases as [[Op Shapes]|Cases].
 { assert (No:MoveRoute.marker s j i<>1).
   { intro M. pose proof (proj2 (proj2 (MoveRoute.shape _ _ _ _ L E Normal ltac:(fold i;now rewrite <-W) M))) as Z.
     fold i in Z. rewrite <-W in Z. destruct Shapes as [[B _]|[[B _]|[B _]]];lia. }
   pose proof (PipelineArithmetic.allocated_clear _ _ _ _ L N E D ltac:(fold i;rewrite <-W;exact NZ) (fun _=>No)) as Tag.
   assert (Immediate:PipelineImmediateTrace.imm x=NpcNextIndirect.immediate x).
   { unfold PipelineImmediateTrace.imm. rewrite Op. apply Z.mod_small. exact (ArbBus.range _ _ 20 12 ltac:(lia) ltac:(lia)). }
   apply (PipelineIntegerBefore.reference _ _ _ _ L E N0 K F I Y).
   rewrite <-(ExLoadReplay.on_trace _ _ _ _ _ (DutEdge.previous _ _ _ _ L)).
   fold i x old.
   destruct Shapes as [[Fn V]|[[Fn V]|[Fn V]]].
   - assert (Ans:ArbReplay.read s j i=0).
     { refine (PipelineExtraReplay.constant_imm _ _ _ _ _ Conj _ L E N T Op eq_refl Fn Logic.I NZ Tag No _).
       intros d v a z H R B X. fold x in X. rewrite Immediate,V in X.
       rewrite (LogicExecution.result _ _ ExAlu.AND _ _ _ H R eq_refl X). unfold ExAlu.result. cbn [ExAlu.operation]. rewrite Z.land_0_r. reflexivity. }
     rewrite Ans.
     refine (eq_ind _ (fun r=>PipelineIntegerBefore.eval x _ _ r) (PipelineIntegerBefore.logici _ _ _ ExAlu.AND (conj Op (conj Fn eq_refl))) _ _).
     rewrite V. unfold ExAlu.result. cbn [ExAlu.operation]. rewrite Z.land_0_r. reflexivity.
   - assert (Ans:ArbReplay.read s j i=(2^32-1)).
     { refine (PipelineExtraReplay.constant_imm _ _ _ _ _ Disj _ L E N T Op eq_refl Fn Logic.I NZ Tag No _).
       intros d v a z H R B X. fold x in X. rewrite Immediate,V in X.
       rewrite (LogicExecution.result _ _ ExAlu.OR _ _ _ H R eq_refl X). apply saturated. }
     rewrite Ans.
     refine (eq_ind _ (fun r=>PipelineIntegerBefore.eval x _ _ r) (PipelineIntegerBefore.logici _ _ _ ExAlu.OR (conj Op (conj Fn eq_refl))) _ _).
     rewrite V. apply saturated.
   - assert (Ans:ArbReplay.read s j i=0).
     { refine (PipelineExtraReplay.constant_imm _ _ _ _ _ Unsigned _ L E N T Op eq_refl Fn Logic.I NZ Tag No _).
       intros d v a z H R B X. fold x in X. rewrite Immediate,V in X.
       rewrite (CompareExecution.result _ _ false _ _ _ H R X). unfold ExCompare.answer. rewrite (proj2 (Z.ltb_ge _ 0) (proj1 B)). reflexivity. }
     rewrite Ans.
     refine (eq_ind _ (fun r=>PipelineIntegerBefore.eval x _ _ r) (PipelineIntegerBefore.cmpi _ _ _ false (conj Op Fn)) _ _).
     pose proof (PipelineIntegerBefore.first_operand _ _ _ _ L E N0 K F I Y Op) as Src.
     destruct (Frame.at_edge _ _ _ _ L) as [d H].
     pose proof (proj1 (PhysicalPc.get _ _ H 215200 32 826 228 ltac:(vm_compute;auto))) as B.
     fold i x old in Src. rewrite <-Src.
     rewrite V. unfold ExCompare.answer. rewrite (proj2 (Z.ltb_ge _ 0) (proj1 B)). reflexivity.
 }
 destruct Cases as [Extra|(c&O&Fixed)].
 2: {
 assert (Tag:Prf.preg old i<>0).
 { apply (PipelineArithmetic.allocated_clear _ _ _ _ L N E D);fold i;rewrite <-W;
    [exact NZ|unfold x,i;rewrite (PipelineArithmetic.selected _ _ _ c O);discriminate]. }
 pose proof (PipelineAluConstant.issued _ _ _ _ c L E N Normal (proj1 O) Fixed) as Iss.
 pose proof (PipelineAluReplay.from_issue _ _ _ _ _ c L E N T O NZ Tag Iss) as R.
 fold old st i x.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold st,x,i. rewrite (ExAlu.write _ _ _ _ _ H O),
    <-(ExLoadReplay.on_trace _ _ _ _ _ (DutEdge.previous _ _ _ _ L)).
 exact (f_equal (@Some Z) (eq_sym R)).
 }
 pose proof (ArithmeticRoute.total _ K) as Enc.
 assert (Tag:Prf.preg old i<>0).
 { apply (PipelineArithmetic.allocated_clear _ _ _ _ L N E D);fold i;rewrite <-W;[exact NZ|].
   intro Z. unfold extra in Extra. rewrite Z in Extra. contradiction. }
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold extra in Extra.
 destruct (ArithmeticRoute.select x) as [| |a|b c|b c|a| |];try contradiction;destruct b;try contradiction.
 - change (CompareReg.encoding x c) in Enc. destruct Enc as [Op [Fn Hi]].
   assert (G:PipelineOperands.grants (fun a b=>a=b \/ (c=false /\ b=0)) s j i).
   { refine (PipelineOperands.operands _ _ _ _ _ L E N Normal Op _).
     intros read Zero Same. destruct Extra as [[C V]|[P Q]].
     - right. exact (conj C (Zero _ V)).
     - left. exact (Same _ _ P Q). }
   pose proof (PipelineExtraReplay.replay _ _ _ _ _ (RegCmp c) _ (ExCompare.answer c)
    L E N T Op ltac:(change (bitSlice x 25 32<>1);lia) eq_refl Fn Hi NZ Tag (PipelineOperands.bounded _ _ _ _ _ _ L G)
    (fun d v a b z H I X=>CompareExecution.result d v c a b z H I X)
    ltac:(intros a b [B [->|[-> ->]]];unfold ExCompare.answer;
      [destruct c;rewrite Z.ltb_irrefl;reflexivity|
       rewrite (proj2 (Z.ltb_ge a 0) (proj1 B));reflexivity])) as R.
   unfold st,x,i. rewrite (CompareReg.write _ _ _ c _ H (conj Op (conj Fn Hi))),
      <-(ExLoadReplay.on_trace _ _ _ _ _ (DutEdge.previous _ _ _ _ L)).
   exact (f_equal (@Some Z) (eq_sym R)).
 - change (ShiftRef.encoding x false c) in Enc. destruct Enc as [Op [Fn Hi]].
   assert (G:PipelineOperands.grants (fun a _=>a=0) s j i).
   { refine (PipelineOperands.operands _ _ _ _ _ L E N Normal Op _).
     intros read Zero _. exact (Zero _ Extra). }
   assert (Alt:bitSlice x 25 32<>1) by (rewrite Hi;destruct c;discriminate).
   pose proof (PipelineExtraReplay.replay _ _ _ _ _ (RegShift c) _ (fun a b=>ShiftRef.result c a (StatusBits.field b 0 5))
    L E N T Op Alt eq_refl Fn Hi NZ Tag G
    (fun d v a b z H I X=>ShiftExecution.result d v c a _ z H I X)
    ltac:(intros a b ->;unfold ShiftRef.result;destruct c;
      change (SeqCompare.signed 0) with 0 || idtac;
      rewrite ?Z.shiftl_0_l,?Z.shiftr_0_l;reflexivity)) as R.
   unfold st,x,i. rewrite (ShiftLookup.write _ _ _ false c _ H (conj Op (conj Fn Hi))),
      <-(ExLoadReplay.on_trace _ _ _ _ _ (DutEdge.previous _ _ _ _ L)).
   exact (f_equal (@Some Z) (eq_sym R)).
Qed.
Lemma restrict:PipelineFiltered.alu env s j -> check.
Proof.
 intros U _ B NF. exact (proj1 (PipelineIntegerGrant.exact _ _ _ _ L E N0 K T A NF)
    (U (PipelineIntegerConflict.original _ _ _ (PipelineIntegerGrant.broad _ _ _ B)) NF)).
Qed.
Lemma matched:~PipelineIntegerConflict.collision s j i -> PipelineIntegerWalk.writeback env s j.
Proof.
 intro B. pose proof (PipelineFetchReport.integer_clear _ _ _ _ L E N F I K Y) as Clear.
 pose proof (PipelineDualInteger.value_clear _ _ _ _ L N0 E
    (or_intror (PipelineIntegerConflict.consistent _ _ _ B)) (conj Clear K)) as V.
 unfold Arithmetic.value_ok in V. unfold PipelineIntegerWalk.writeback.
 rewrite (proj2 (PipelineWidth.instruction _ _ _ _ L N E)). exact V.
Qed.
Lemma exact:PipelineFiltered.alu env s j <-> check.
Proof.
 split;[apply restrict|]. intros U C NF.
 apply (proj1 (PipelineIntegerBefore.exact _ _ _ _ L E N0 K F I Y NF)).
 destruct decide as [B|B];[exact (writeback B)|].
 destruct (PipelineIntegerGrant.constant_dec env s j) as [M|M].
 { exact (proj2 (PipelineIntegerBefore.exact _ _ _ _ L E N0 K F I Y NF) (proj2 (PipelineIntegerGrant.exact _ _ _ _ L E N0 K T A NF) (PipelineIntegerGrant.long_fixed _ _ _ _ L E N0 K T A NF M))). }
 assert (NotFixed:~fixed) by (unfold fixed;tauto).
 destruct (PipelineIntegerGrant.narrow _ _ _ _ L E N0 K T A NF) as [D|D].
 - exact (proj2 (PipelineIntegerBefore.exact _ _ _ _ L E N0 K F I Y NF) (proj2 (PipelineIntegerGrant.exact _ _ _ _ L E N0 K T A NF) (U NotFixed D NF))).
 - exact (proj2 (PipelineIntegerBefore.exact _ _ _ _ L E N0 K F I Y NF) (proj2 (PipelineIntegerGrant.exact _ _ _ _ L E N0 K T A NF) D)).
Qed.
End Report.
End PipelineIntegerConstant.
