From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs declsVModuleDecl.

From Huma Require Import HumaDutPriority HumaDutSlots.
From Huma Require Import HumaDutArithmetic.

From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutCsrEvent HumaDutPipelineWidth.
From Huma Require Import HumaDutMoveRoute.

From Huma Require Import HumaDutPipelineArithmetic HumaDutAddProducer.
From Huma Require Import HumaDutPipelineImmediateFinal HumaDutCheckerOnly HumaDutChecker
 HumaDutCsrPathExact HumaDutGprPositiveLookup HumaDutPipelineRegisterReference HumaDutAddMove
 HumaDutFrontTranslation HumaDutFetchValid HumaDutIrqWinner HumaDutBus.
From Huma Require Import HumaDutPipelineImmediateUpper HumaDutUpper HumaDutExAlu.
From Huma Require Import HumaDutOrdinaryEntry.
From Huma Require Import HumaDutPipelineImmediateAdd.
From Huma Require Import HumaDutPipelineImmediateLogic HumaDutPipelineImmediateWake HumaDutShiftRef.
From Huma Require Import HumaDutPipelineRegisterExtra HumaDutStqDataVersion.
From Huma Require Import HumaDutPipelineProduct HumaDutPipelineDivide HumaDutPipelineProductStall.
From Huma Require HumaMul.
From Huma Require Import HumaDutPipelineLsuRead HumaDutStqFastTypeQBHeldRelay HumaDutNpcDeepLdIqReplay.
From Huma Require Import HumaDutPipelineSymmetry.
From Huma Require Import HumaDutPipelineIntegerReport HumaDutPipelineDualIssue
 HumaDutPipelineImmediateReplay HumaDutPipelineImmediateWindow HumaDutPipelineImmediateTrace
 HumaDutPipelineImmediateEval HumaDutPipelineImmediateOp HumaDutLogicProducer
 HumaDutCompareImm HumaDutShiftProducer HumaDutCompareReg HumaDutArbBus
 HumaDutNpcNextIndirect HumaDutPrf HumaDutArithmeticRoute HumaDutPipelineProductReplay
 HumaDutPipelineDivideReplay HumaDutExMulLookup HumaDutExDivGpr HumaDutExLoadReplay
 HumaDutFrame HumaDutEdge HumaDutPipelineStoreWindow HumaDutPipelineLoadHazard
 HumaDutPipelineLoadGuarded.
Module PipelineDualInteger.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env (S j)).
Let old:=fst (s j).
Let st:=fst (s (S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis Safe:PipelineDualIssue.usable s j i.
Lemma addi :
 PipelineArithmetic.decoded env s j -> AddProducer.encoding x ->
 Arithmetic.value_ok env s j i.
Proof.
 intros C Enc. destruct (Z.eq_dec (MoveRoute.marker s j i) 1) as [M|No];[exact (PipelineImmediateAdd.move_clear _ _ _ _ L N E C Enc M)|].
 pose proof (PipelineArithmetic.normal_clear _ _ _ _ L N E C) as K.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
 intro NZ. fold i in NZ. rewrite <-W in NZ.
 pose proof (PipelineArithmetic.allocated_clear _ _ _ _ L N E C ltac:(fold i;rewrite <- W;exact NZ) (fun _=>No)) as Tag.
 pose proof (PipelineDualIssue.immediate _ _ _ _ L E N0 K Safe (proj1 Enc)) as Issued.
 assert (O:PipelineImmediateTrace.encoding x) by (split;[left;exact (proj1 Enc)|intros;exact (proj2 Enc)]).
 assert (Src:PipelineImmediateWindow.source s j i x=Bus.word st 215200)
   by (unfold PipelineImmediateWindow.source;rewrite (proj1 Enc);reflexivity).
 fold st i x in Issued. rewrite <-Src in Issued.
 pose proof (PipelineImmediateReplay.from_issue _ _ _ _ _ _ L E N (proj1 K) O (fun _=>No) NZ Tag Issued) as V.
 pose proof (PipelineImmediateWindow.add _ _ _ _ Enc V) as B. rewrite W in Enc,B,NZ.
 exact (AddProducer.value _ _ _ _ L E K Enc B NZ).
Qed.
Lemma logic_imm :
 PipelineArithmetic.decoded env s j -> PipelineImmediateLogic.encoding x -> Arithmetic.value_ok env s j i.
Proof.
 intros C [Op Fn].
 pose proof (PipelineArithmetic.normal_clear _ _ _ _ L N E C) as K.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
 intro NZ. fold i in NZ. rewrite <-W in NZ.
 assert (No:MoveRoute.marker s j i<>1).
 { intro M. pose proof (proj2 (proj2 (MoveRoute.shape _ _ _ _ L E K ltac:(fold i;now rewrite <-W) M))) as F.
   fold i in F. rewrite <- W in F. destruct Fn as [Fn|[c [Fn _]]];[unfold PipelineImmediateLogic.kind in Fn;lia|destruct c;cbn [ShiftRef.code] in Fn;lia]. }
 pose proof (PipelineArithmetic.allocated_clear _ _ _ _ L N E C ltac:(fold i;rewrite <- W;exact NZ) (fun _=>No)) as Tag.
 pose proof (PipelineDualIssue.immediate _ _ _ _ L E N0 K Safe Op) as Issued.
 assert (V:forall m,PipelineImmediateEval.immediate m=true -> bitSlice x 12 15=PipelineImmediateEval.func m -> PipelineImmediateEval.top m (bitSlice x 25 32) ->
   PipelineImmediateReplay.data m s j i false (Bus.word st 215200) (NpcNextIndirect.immediate x)).
 { intros m Mode F Top.
   assert (Match:PipelineImmediateOp.matches m x) by (unfold PipelineImmediateOp.matches,PipelineImmediateTrace.fn;rewrite Op;exact F).
   pose proof (PipelineImmediateReplay.execute _ _ _ _ _ _ m L E N (proj1 K) (or_introl Op) Mode Match Top (fun _=>No) NZ Tag Issued) as B.
   fold i x in B. unfold PipelineImmediateTrace.pc,PipelineImmediateTrace.imm in B. rewrite Op in B.
   assert (I:0<=NpcNextIndirect.immediate x<2^32) by exact (ArbBus.range _ _ 20 12 ltac:(lia) ltac:(lia)).
   change (PipelineImmediateReplay.data m s j i false (Bus.word st 215200) (NpcNextIndirect.immediate x mod 2^32)) in B.
   rewrite (Z.mod_small _ _ I) in B. exact B. }
 rewrite W in Op,Fn,V,NZ.
 destruct Fn as [[F|[F|[F|[F|F]]]]|[c [F G]]].
 6:{ exact (ShiftProducer.value _ _ _ _ true c L E K (conj Op (conj F G))
     (PipelineImmediateLogic.shift _ _ _ _ _ (V (PipelineImmediateEval.Shift c) eq_refl F G)) NZ). }
 - exact (CompareImm.value _ _ _ _ true L E K (conj Op F) (V PipelineImmediateEval.Signed eq_refl F I) NZ).
 - exact (CompareImm.value _ _ _ _ false L E K (conj Op F) (V PipelineImmediateEval.Unsigned eq_refl F I) NZ).
 - exact (LogicProducer.value _ _ _ _ ExAlu.XOR L E K (conj Op (conj F eq_refl)) (conj eq_refl (V PipelineImmediateEval.Xor eq_refl F I)) NZ).
 - exact (LogicProducer.value _ _ _ _ ExAlu.OR L E K (conj Op (conj F eq_refl)) (conj eq_refl (V PipelineImmediateEval.Disj eq_refl F I)) NZ).
 - exact (LogicProducer.value _ _ _ _ ExAlu.AND L E K (conj Op (conj F eq_refl)) (conj eq_refl (V PipelineImmediateEval.Conj eq_refl F I)) NZ).
Qed.
Lemma extra :
 PipelineArithmetic.decoded env s j -> PipelineRegisterExtra.encoding x -> Arithmetic.value_ok env s j i.
Proof.
 intros C [Op Fn].
 pose proof (PipelineArithmetic.normal_clear _ _ _ _ L N E C) as K.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
 intro NZ. fold i in NZ. rewrite <-W in NZ.
 assert (Tag:Prf.preg old i<>0).
 { apply (PipelineArithmetic.allocated_clear _ _ _ _ L N E C);fold i;rewrite <-W;[exact NZ|].
   intro H. pose proof (ArithmeticRoute.total _ (PipelineRegisterExtra.legal x (conj Op Fn))) as F. rewrite H in F.
   change (AddProducer.encoding x) in F. destruct F as [F _]. lia. }
 pose proof (PipelineDualIssue.registers _ _ _ _ L E N0 K Safe StqFastTypeQBHeldRelay.prior (fun _ _ _ _ _ X=>proj1 X) Op) as Issued.
 assert (Alt:bitSlice x 25 32<>1).
 { destruct Fn as [[c [_ G]]|[c [_ G]]];rewrite G;[discriminate|destruct c;discriminate]. }
 assert (V:forall m,PipelineImmediateEval.immediate m=false -> bitSlice x 12 15=PipelineImmediateEval.func m ->
   PipelineImmediateEval.top m (bitSlice x 25 32) ->
   PipelineImmediateReplay.data m s j i false (Bus.word st 215200) (Bus.word st 215215)).
 { intros m Mode F Top.
   assert (Match:PipelineImmediateOp.matches m x) by (unfold PipelineImmediateOp.matches,PipelineImmediateTrace.fn;rewrite Op;exact F).
   assert (Choice:PipelineImmediateTrace.imm_bit x=PipelineImmediateEval.immediate m)
    by (unfold PipelineImmediateTrace.imm_bit;now rewrite Op,Mode).
   assert (Pc:PipelineImmediateTrace.pc x=false) by (unfold PipelineImmediateTrace.pc;now rewrite Op).
   rewrite <-Pc.
   refine (PipelineImmediateReplay.run _ _ _ _ _ _ m _ L E N (proj1 K) (or_intror (conj Op Alt)) Choice Match Top
    ltac:(intro T;change (x mod 128=19) in T;lia) NZ Tag _ _).
   - intros t b A p P Cl u U En Y q Q G. fold i x. rewrite Pc. exact (proj1 (Issued t b A p P Cl u U En Y q Q G)).
   - intros t b A p P Cl u U En Y q Q G. rewrite Mode. exact (proj2 (Issued t b A p P Cl u U En Y q Q G)). }
 rewrite W in Op,Fn,V,NZ.
 destruct Fn as [[c [F G]]|[c [F G]]].
 - exact (CompareReg.value _ _ _ _ c L E K (conj Op (conj F G)) (V (PipelineImmediateEval.RegCmp c) eq_refl F G) NZ).
 - exact (ShiftProducer.value _ _ _ _ false c L E K (conj Op (conj F G)) (V (PipelineImmediateEval.RegShift c) eq_refl F G) NZ).
Qed.
Lemma multiply :
 PipelineArithmetic.decoded env s j -> PipelineProduct.encoding x -> Arithmetic.value_ok env s j i.
Proof.
 intros C [c O].
 pose proof (PipelineArithmetic.normal_clear _ _ _ _ L N E C) as K.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
 intro NZ. fold i in NZ. rewrite <-W in NZ.
 assert (Tag:Prf.preg old i<>0).
 { apply (PipelineArithmetic.allocated_clear _ _ _ _ L N E C);fold i;rewrite <-W;[exact NZ|].
   intro H. unfold ArithmeticRoute.select in H. destruct O as [Y [F G]]. rewrite Y,F,G in H. destruct c;discriminate. }
 pose proof (PipelineDualIssue.registers _ _ _ _ L E N0 K Safe PipelineProductStall.prior PipelineProduct.age (proj1 O)) as Issued.
 pose proof (PipelineProductReplay.run _ _ _ _ _ _ L E N (proj1 K) O NZ Tag Issued) as V.
 fold i. rewrite <- W. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite (ExMulLookup.write _ _ _ _ _ H O).
 rewrite <- (ExLoadReplay.on_trace _ _ _ _ i (DutEdge.previous _ _ _ _ L)).
 exact (f_equal (@Some Z) (eq_sym (PipelineProductReplay.result_at _ _ _ _ _ _ L E
    (proj1 (proj1 (orb_false_iff _ _) (proj1 K))) V))).
Qed.
Lemma divide :
 PipelineArithmetic.decoded env s j -> PipelineDivide.encoding x -> Arithmetic.value_ok env s j i.
Proof.
 intros C O.
 pose proof (PipelineArithmetic.normal_clear _ _ _ _ L N E C) as K.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
 intro NZ. fold i in NZ. rewrite <-W in NZ.
 assert (Tag:Prf.preg old i<>0).
 { apply (PipelineArithmetic.allocated_clear _ _ _ _ L N E C);fold i;rewrite <-W;[exact NZ|].
   intro H. unfold ArithmeticRoute.select,ArithmeticRoute.decode in H. destruct O as [Y [G T]]. rewrite Y,G in H. destruct (bitSlice x 12 15 <? 4); discriminate. }
 pose proof (PipelineDualIssue.registers _ _ _ _ L E N0 K Safe PipelineProductStall.prior PipelineProduct.age (proj1 O)) as Issued.
 pose proof (PipelineDivideReplay.run _ _ _ _ _ L E N (proj1 K) O NZ Tag Issued) as V.
 fold i. rewrite <- W. rewrite (ExDivGpr.write _ _ _ _ _ _ _ L (PipelineDivide.shape x (Bus.word st 215200) (Bus.word st 215215) O) (conj eq_refl eq_refl)).
 rewrite <- (ExLoadReplay.on_trace _ _ _ _ i (DutEdge.previous _ _ _ _ L)).
 exact (f_equal (@Some Z) (eq_sym (PipelineProductReplay.result_at _ _ _ _ _ _ L E
    (proj1 (proj1 (orb_false_iff _ _) (proj1 K))) V))).
Qed.
Theorem value_clear : PipelineArithmetic.decoded env s j -> Arithmetic.value_ok env s j i.
Proof.
 intro C. pose proof (proj2 C) as D. change (GprPositiveLookup.encoding x) in D.
 pose proof D as Legal. destruct D as [O|[O|[[O _]|[O _]]]].
 - exact (PipelineImmediateUpper.upper_clear _ _ _ _ L N E C (or_introl O)).
 - exact (PipelineImmediateUpper.upper_clear _ _ _ _ L N E C (or_intror O)).
 - destruct (Z.eq_dec (bitSlice x 25 32) 1) as [M|M].
   + destruct (PipelineIntegerReport.extended x O M) as [Mul|Div];[exact (multiply C Mul)|exact (divide C Div)].
   + destruct (PipelineIntegerReport.registers x O Legal M) as [Extra|[c Enc]];[exact (extra C Extra)|].
     refine (PipelineArithmetic.readback_clear _ _ _ _ L N E C _).
     pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
     fold i. rewrite <-W. exists c. split;[exact Enc|]. intros NZ. left. intro Tag.
     pose proof (PipelineArithmetic.normal_clear _ _ _ _ L N E C) as K.
     refine (NpcDeepLdIqReplay.from_issue _ _ _ _ _ _ L E N (proj1 K) Enc NZ Tag _).
     exact (PipelineDualIssue.registers _ _ _ _ L E N0 K Safe StqFastTypeQBHeldRelay.prior (fun _ _ _ _ _ X=>proj1 X) O).
 - destruct (Z.eq_dec (bitSlice x 12 15) 0) as [F|F];[exact (addi C (conj O F))|].
   apply (logic_imm C). split;[exact O|].
     unfold GprPositiveLookup.encoding,GprPositiveLookup.legal in Legal.
     destruct Legal as [H|[H|[[H _]|[_ V]]]];try lia.
     destruct (Z.eq_dec (bitSlice x 12 15) 1) as [H1|H1].
     * right. exists ShiftRef.SLL. cbn [ShiftRef.code ShiftRef.top]. lia.
     * destruct (Z.eq_dec (bitSlice x 12 15) 5) as [R|R].
       -- right. destruct V as [H|[H|[H _]]];[lia|exists ShiftRef.SRL|exists ShiftRef.SRA];split;assumption.
       -- left. unfold PipelineImmediateLogic.kind.
          pose proof (bitSlice_bounds 12 15 x) as B. change (0<=bitSlice x 12 15<8) in B. lia.
Qed.
Theorem priority_clear : PipelineArithmetic.decoded env s j ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros C n B. exact (Arithmetic.priority _ _ _ _ L E (PipelineArithmetic.normal_clear _ _ _ _ L N E C) n B (fun _=>value_clear C)).
Qed.
Theorem priority : PipelineArithmetic.regular env s j ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof. intro C. exact (priority_clear (PipelineArithmetic.decode _ _ _ _ L N E C)). Qed.
Theorem checker : PipelineArithmetic.regular env s j -> CsrPathExact.required env s j i -> PhysicalChecker.checked st.
Proof.
 intros C CSR. pose proof (value_clear (PipelineArithmetic.decode _ _ _ _ L N E C)) as V0.
 apply (CheckerOnly.check _ _ _ _ L).
 intros q Eq Warm. injection Eq as Eq. subst q.
 intros Ev Progress. right. right. left. right.
 destruct C as (F&A&M&V&K).
 refine (conj F (conj A (conj N (conj M (conj CSR _))))).
 right. refine (conj K (conj V _)). right. right. left. exact V0.
Qed.
End Step.
End PipelineDualInteger.
