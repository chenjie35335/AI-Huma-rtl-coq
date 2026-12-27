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
From Huma Require Import HumaDutArithmeticRoute HumaDutArithmetic.
From Huma Require Import HumaDutGprPositiveLookup.
From Huma Require Import HumaDutBus.

From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineWidth.
From Huma Require Import HumaDutPrf.

From Huma Require Import HumaDutPipelineImmediateTrace HumaDutPipelineArithmetic HumaDutAddProducer.
From Huma Require Import HumaDutPipelineImmediateReplay.
From Huma Require Import HumaDutPipelineImmediateEval HumaDutPipelineImmediateOp
 HumaDutShiftProducer HumaDutShiftRef.
From Huma Require Import HumaDutPipelineRegisterWide HumaDutCompareReg HumaDutArithmeticRoute
 HumaDutAddProducer.
From Huma Require Import HumaDutPipelineLsuRead.
From Huma Require Import HumaDutPipelineSymmetry.
Module PipelineRegisterExtra.
Definition encoding x := x mod 128=51 /\
 ((exists c, bitSlice x 12 15=CompareReg.code c /\ bitSlice x 25 32=0) \/
  exists c,bitSlice x 12 15=ShiftRef.code c /\ bitSlice x 25 32=ShiftRef.top c).
Definition request s j i x := encoding x /\
 (bitSlice x 7 12<>0 -> PipelineLsuRead.inputs s j i x).
Lemma legal x: encoding x -> GprPositiveLookup.encoding x.
Proof.
 intros [O F]. unfold GprPositiveLookup.encoding,GprPositiveLookup.legal. right;right;left.
 split;[exact O|]. destruct F as [[c [_ G]]|[c [F G]]];[now left|].
 destruct c;cbn [ShiftRef.top ShiftRef.code] in F,G;lia.
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Let i:=Slots.slot (env (S j)).
Let old:=fst (s j).
Let st:=fst (s (S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis E:Priority.event (env j) (env (S j)) old i.

Theorem readback_clear :
 PipelineArithmetic.decoded env s j -> request s j i x -> Arithmetic.value_ok env s j i.
Proof.
 intros C [[Op Fn] D].
 pose proof (PipelineArithmetic.normal_clear _ _ _ _ L N E C) as K.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
 intro NZ. fold i in NZ. rewrite <-W in NZ.
 assert (Tag:Prf.preg old i<>0).
 { apply (PipelineArithmetic.allocated_clear _ _ _ _ L N E C);fold i;rewrite <-W;[exact NZ|].
   intro H. pose proof (ArithmeticRoute.total _ (legal x (conj Op Fn))) as F. rewrite H in F.
   change (AddProducer.encoding x) in F. destruct F as [F _]. lia. }
 pose proof (PipelineSymmetry.alu _ _ _ _ L E N K Op (D NZ)) as Issued.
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
Theorem readback :
 PipelineArithmetic.regular env s j -> request s j i x -> Arithmetic.value_ok env s j i.
Proof. intro C. exact (readback_clear (PipelineArithmetic.decode _ _ _ _ L N E C)). Qed.
End Step.
End PipelineRegisterExtra.
