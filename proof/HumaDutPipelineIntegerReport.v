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
Module PipelineIntegerReport.
Definition control (env:nat->State) (s:nat->IFF) (j:nat) :=
 let i:=Slots.slot (env (S j)) in let old:=fst (s j) in
 Bus.word old 89879=0 /\ IrqWinner.admits old /\ FrontTranslation.memory env s j /\ FetchValid.fault old i=false.
Definition independent x := Upper.upper x \/ (AddProducer.encoding x /\ bitSlice x 15 20=0).
Definition request s j i x :=
 independent x \/
 (AddProducer.encoding x /\ PipelineImmediateAdd.request s j i x) \/
 PipelineImmediateLogic.request s j i x \/
 PipelineRegisterExtra.request s j i x \/
 PipelineImmediateFinal.request s j i x \/
 (GprPositiveLookup.encoding x /\ bitSlice x 7 12=0) \/
 PipelineProduct.request s j i x \/ PipelineDivide.request s j i x \/
 exists c, ExAlu.encoding x c /\
 (bitSlice x 7 12<>0 -> PipelineLsuRead.inputs s j i x).
Lemma encoding s j i x : request s j i x -> GprPositiveLookup.encoding x.
Proof.
 unfold GprPositiveLookup.encoding,GprPositiveLookup.legal.
 intros [U|[[[O F] D]|[Logic|[Extra|[[[[O|[O|O]] F] D]|[[K Z]|[Mul|[Div|(c&[O [F G]]&D)]]]]]]]].
 - destruct U as [[O|O]|[[O F] Z]];[now left|right;now left|].
   right;right;right. split;[exact O|]. left. lia.
 - right;right;right. split;[exact O|]. left. lia.
 - exact (PipelineImmediateLogic.legal _ (proj1 Logic)).
 - exact (PipelineRegisterExtra.legal _ (proj1 Extra)).
 - right;right;right. split;[exact O|]. left. specialize (F O). lia.
 - now left.
 - right;now left.
 - exact K.
 - exact (PipelineProduct.legal x (proj1 Mul)).
 - exact (PipelineDivide.legal x (proj1 Div)).
 - right;right;left. split;[exact O|].
   destruct c;cbn [ExAlu.code ExAlu.funct7] in *;intuition congruence.
Qed.
Lemma zero_input s j i x : bitSlice x 15 20=0 -> PipelineImmediateWake.inputs s j i x.
Proof.
 intros Z t m A p P Cl u U En Y q Q G v V.
 unfold v,AddMove.version in V. rewrite Z in V. cbn in V;lia.
Qed.
Lemma immediate s j i x : x mod 128=19 ->
 GprPositiveLookup.encoding x ->
 (bitSlice x 7 12<>0 -> bitSlice x 15 20<>0 ->
   (bitSlice x 12 15=0 -> MoveRoute.marker s j i<>1) -> PipelineImmediateWake.inputs s j i x) ->
 request s j i x.
Proof.
 intros O Legal D. destruct (Z.eq_dec (bitSlice x 12 15) 0) as [F|F].
 - right;left. split;[exact (conj O F)|]. intros NZ No.
   destruct (Z.eq_dec (bitSlice x 15 20) 0) as [Z|Z];[now apply zero_input|exact (D NZ Z (fun _=>No))].
 - right;right;left. split.
   + split;[exact O|].
     unfold GprPositiveLookup.encoding,GprPositiveLookup.legal in Legal.
     destruct Legal as [H|[H|[[H _]|[_ V]]]];try lia.
     destruct (Z.eq_dec (bitSlice x 12 15) 1) as [L|L].
     * right. exists ShiftRef.SLL. cbn [ShiftRef.code ShiftRef.top]. lia.
     * destruct (Z.eq_dec (bitSlice x 12 15) 5) as [R|R].
       -- right. destruct V as [H|[H|[H _]]];[lia|exists ShiftRef.SRL|exists ShiftRef.SRA];split;assumption.
       -- left. unfold PipelineImmediateLogic.kind.
          pose proof (bitSlice_bounds 12 15 x) as B. change (0<=bitSlice x 12 15<8) in B. lia.
   + intros NZ. destruct (Z.eq_dec (bitSlice x 15 20) 0) as [Z|Z];[now apply zero_input|].
     apply (D NZ Z). contradiction.
Qed.
Lemma registers x : x mod 128=51 -> GprPositiveLookup.encoding x -> bitSlice x 25 32<>1 ->
 PipelineRegisterExtra.encoding x \/ exists c,ExAlu.encoding x c.
Proof.
 intros O K M. unfold GprPositiveLookup.encoding,GprPositiveLookup.legal in K.
 destruct K as [H|[H|[[_ G]|[H _]]]];try lia.
 pose proof (bitSlice_bounds 12 15 x) as B. change (0<=bitSlice x 12 15<8) in B.
 destruct G as [G|[G|[G [F|F]]]];try contradiction.
 - assert (D:bitSlice x 12 15=0 \/ bitSlice x 12 15=1 \/ bitSlice x 12 15=2 \/
    bitSlice x 12 15=3 \/ bitSlice x 12 15=4 \/ bitSlice x 12 15=5 \/
    bitSlice x 12 15=6 \/ bitSlice x 12 15=7) by lia.
   destruct D as [F|[F|[F|[F|[F|[F|[F|F]]]]]]].
   + right. exists ExAlu.ADD. exact (conj O (conj F G)).
   + left. split;[exact O|right]. exists ShiftRef.SLL. now split.
   + left. split;[exact O|left]. exists true. now split.
   + left. split;[exact O|left]. exists false. now split.
   + right. exists ExAlu.XOR. exact (conj O (conj F G)).
   + left. split;[exact O|right]. exists ShiftRef.SRL. now split.
   + right. exists ExAlu.OR. exact (conj O (conj F G)).
   + right. exists ExAlu.AND. exact (conj O (conj F G)).
 - right. exists ExAlu.SUB. exact (conj O (conj F G)).
 - left. split;[exact O|right]. exists ShiftRef.SRA. now split.
Qed.
Lemma extended x : x mod 128=51 -> bitSlice x 25 32=1 ->
 PipelineProduct.encoding x \/ PipelineDivide.encoding x.
Proof.
 intros O G.
 pose proof (bitSlice_bounds 12 15 x) as B. change (0<=bitSlice x 12 15<8) in B.
 destruct (Z_lt_ge_dec (bitSlice x 12 15) 4) as [F|F].
 - left. assert (E:bitSlice x 12 15=0 \/ bitSlice x 12 15=1 \/ bitSlice x 12 15=2 \/ bitSlice x 12 15=3) by lia.
   destruct E as [E|[E|[E|E]]];[exists HumaMul.MUL|exists HumaMul.MULH|exists HumaMul.MULHSU|exists HumaMul.MULHU];exact (conj O (conj E G)).
 - right. refine (conj O (conj G _));lia.
Qed.
Definition op_inputs s j i x :=
 if bitSlice x 25 32=?1 then PipelineLsuRead.requested PipelineProductStall.prior s j i x
 else PipelineLsuRead.inputs s j i x.
Definition sources s j i x :=
 bitSlice x 7 12<>0 ->
 (x mod 128=19 -> bitSlice x 15 20<>0 ->
   (bitSlice x 12 15=0 -> MoveRoute.marker s j i<>1) -> PipelineImmediateWake.inputs s j i x) /\
 (x mod 128=51 -> bitSlice x 15 20<>0 \/ bitSlice x 20 25<>0 -> op_inputs s j i x).
Definition distinct_sources s j i x :=
 bitSlice x 7 12<>0 ->
 (x mod 128=19 -> bitSlice x 15 20<>0 ->
   (bitSlice x 12 15=0 -> MoveRoute.marker s j i<>1) -> PipelineImmediateWake.inputs s j i x) /\
 (x mod 128=51 -> bitSlice x 15 20<>0 \/ bitSlice x 20 25<>0 -> PipelineSymmetry.distinct (if bitSlice x 25 32=?1 then PipelineProductStall.prior else StqFastTypeQBHeldRelay.prior) s j i x).
Lemma share s j i x : distinct_sources s j i x -> sources s j i x.
Proof.
 intros D NZ. destruct (D NZ) as [Imm Reg]. split;[exact Imm|].
 intros O Live. specialize (Reg O Live). unfold op_inputs.
 destruct (bitSlice x 25 32=?1);exact (PipelineSymmetry.expand _ _ _ _ _ O Reg).
Qed.
Lemma base s j i x : GprPositiveLookup.encoding x -> sources s j i x -> request s j i x.
Proof.
 intros K S. destruct (Z.eq_dec (bitSlice x 7 12) 0) as [Z|NZ].
 - do 5 right. left. exact (conj K Z).
 - destruct (S NZ) as [A R]. pose proof K as Cases.
   destruct Cases as [U|[U|[[O _]|[O _]]]].
   + left. left. now left.
   + left. left. now right.
   + pose proof (R O) as D.
     assert (X:op_inputs s j i x).
     { destruct (Z.eq_dec (bitSlice x 15 20) 0) as [Z|Z];[|apply D;auto].
       destruct (Z.eq_dec (bitSlice x 20 25) 0) as [Y|Y];[|apply D;auto].
       unfold op_inputs. destruct (bitSlice x 25 32=?1); intros t m B p P Cl u U En Id q Q G b v V.
       all: unfold v,PipelineRegisterReference.version,AddMove.version,StqDataVersion.rs2 in V.
       all: destruct b;[rewrite Y in V|rewrite Z in V];cbn in V;lia. }
     unfold op_inputs in X. destruct (bitSlice x 25 32=?1) eqn:M.
     { apply Z.eqb_eq in M. do 6 right. destruct (extended x O M) as [Mul|Div].
       - left. exact (conj Mul (fun _=>X)).
       - right;left. exact (conj Div (fun _=>X)). }
     apply Z.eqb_neq in M. destruct (registers x O K M) as [E|[c E]].
     * do 3 right. left. exact (conj E (fun _=>X)).
     * do 8 right. exists c. exact (conj E (fun _=>X)).
   + exact (immediate _ _ _ _ O K (fun _=>A O)).
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env (S j)).
Let old:=fst (s j).
Let st:=fst (s (S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis C:control env s j.
Hypothesis D:request s j i x.
Theorem value_clear : OrdinaryEntry.clear old st -> Arithmetic.value_ok env s j i.
Proof.
 intro Clear. assert (R:PipelineArithmetic.decoded env s j) by exact (conj Clear (encoding _ _ _ _ D)).
 destruct D as [B|[[A D0]|[Logic|[Extra|[U|[[K Z]|[Mul|[Div|(c&O&U)]]]]]]]].
 - destruct B as [O|[O Z]].
   + exact (PipelineImmediateUpper.upper_clear _ _ _ _ L N E R O).
   + exact (PipelineImmediateUpper.add_zero_clear _ _ _ _ L N E R O Z).
 - exact (PipelineImmediateAdd.readback_clear _ _ _ _ L N E R A D0).
 - exact (PipelineImmediateLogic.readback_clear _ _ _ _ L N E R Logic).
 - exact (PipelineRegisterExtra.readback_clear _ _ _ _ L N E R Extra).
 - exact (PipelineImmediateFinal.readback_clear _ _ _ _ L N E R U).
 - intro NZ. pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W.
   fold i x in W. rewrite W in Z. exact (False_rect _ (NZ Z)).
 - exact (PipelineProduct.readback_clear _ _ _ _ L N E R Mul).
 - exact (PipelineDivide.readback_clear _ _ _ _ L N E R Div).
 - refine (PipelineArithmetic.readback_clear _ _ _ _ L N E R _).
   pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
   fold i. rewrite <-W. exists c. split;[exact O|]. intros NZ. left. intro Tag.
   pose proof (PipelineArithmetic.normal_clear _ _ _ _ L N E R) as Normal.
   refine (NpcDeepLdIqReplay.from_issue _ _ _ _ _ _ L E N (proj1 Normal) O NZ Tag _).
   exact (PipelineSymmetry.alu _ _ _ _ L E N Normal (proj1 O) (U NZ)).
Qed.
Theorem priority_clear : OrdinaryEntry.clear old st ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros Clear n B.
 refine (Arithmetic.priority _ _ _ _ L E (PipelineArithmetic.normal_clear _ _ _ _ L N E _) n B _).
 - exact (conj Clear (encoding _ _ _ _ D)).
 - intros _. exact (value_clear Clear).
Qed.
Lemma regular : PipelineArithmetic.regular env s j.
Proof.
 destruct C as (F&A&M&V).
 exact (conj F (conj A (conj M (conj V (encoding _ _ _ _ D))))).
Qed.
Theorem value : Arithmetic.value_ok env s j i.
Proof. exact (value_clear (proj1 (PipelineArithmetic.decode _ _ _ _ L N E regular))). Qed.
Theorem priority : forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros n B. exact (Arithmetic.priority _ _ _ _ L E (PipelineArithmetic.normal _ _ _ _ L N E regular) n B (fun _=>value)).
Qed.
Theorem checker : CsrPathExact.required env s j i -> PhysicalChecker.checked st.
Proof.
 intros CSR. apply (CheckerOnly.check _ _ _ _ L).
 intros q Eq Warm. injection Eq as Eq. subst q.
 intros Ev Progress. right. right. left. right.
 destruct regular as (F&A&M&V&K).
 refine (conj F (conj A (conj N (conj M (conj CSR _))))).
 right. refine (conj K (conj V _)). right. right. left. exact value.
Qed.
Theorem controls : OrdinaryEntry.clear old st -> GprPositiveLookup.encoding x ->
 forall n,(17<=n<=24 \/ 62<=n<=68)%nat -> PhysicalEvent.passes st n.
Proof.
 intros Clear K n B. refine (Arithmetic.priority _ _ _ _ L E
   (PipelineArithmetic.normal_clear _ _ _ _ L N E (conj Clear K)) n ltac:(lia) _).
 intros R. lia.
Qed.
End Step.
End PipelineIntegerReport.
