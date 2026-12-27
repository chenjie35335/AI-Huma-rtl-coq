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

From Huma Require Import HumaDutFrame HumaDutPriority HumaDutSlots HumaDutEdge.
From Huma Require Import HumaDutArithmeticRoute HumaDutArithmetic.
From Huma Require Import HumaDutGprPositiveLookup.

From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineWidth.
From Huma Require Import HumaDutPrf.

From Huma Require Import HumaDutExLoadReplay.

From Huma Require Import HumaDutArithmeticRoute HumaDutPipelineArithmetic HumaDutPipelineProductRead
 HumaDutPipelineProductStall HumaDutPipelineProductReplay HumaDutExMulLookup.
From Huma Require Import HumaDutPipelineLsuRead.
From Huma Require Import HumaDutPipelineSymmetry.
Module PipelineProduct.
Import PipelineProductStall.
Definition encoding x:=exists c,ExMulLookup.encoding x c.
Definition request s j i x := encoding x /\
 (bitSlice x 7 12<>0 -> PipelineLsuRead.requested prior s j i x).
Lemma legal x: encoding x -> GprPositiveLookup.encoding x.
Proof.
 intros [c [O [_ F]]]. unfold GprPositiveLookup.encoding,GprPositiveLookup.legal. right;right;left.
 exact (conj O (or_intror (or_introl F))).
Qed.
Lemma age:forall s p n u q,prior s p n u q -> (0<q<p)%nat.
Proof. intros s p n u q Q. exact (proj1 (proj1 Q)). Qed.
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
 intros C [[c O] D].
 pose proof (PipelineArithmetic.normal_clear _ _ _ _ L N E C) as K.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
 intro NZ. fold i in NZ. rewrite <-W in NZ.
 assert (Tag:Prf.preg old i<>0).
 { apply (PipelineArithmetic.allocated_clear _ _ _ _ L N E C);fold i;rewrite <-W;[exact NZ|].
   intro H. unfold ArithmeticRoute.select in H. destruct O as [Y [F G]]. rewrite Y,F,G in H. destruct c;discriminate. }
 pose proof (PipelineSymmetry.issued prior age _ _ _ _ L E N K (proj1 O) (D NZ)) as Issued.
 pose proof (PipelineProductReplay.run _ _ _ _ _ _ L E N (proj1 K) O NZ Tag Issued) as V.
 fold i. rewrite <- W. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite (ExMulLookup.write _ _ _ _ _ H O).
 rewrite <- (ExLoadReplay.on_trace _ _ _ _ i (DutEdge.previous _ _ _ _ L)).
 exact (f_equal (@Some Z) (eq_sym (PipelineProductReplay.result_at _ _ _ _ _ _ L E
    (proj1 (proj1 (orb_false_iff _ _) (proj1 K))) V))).
Qed.
Theorem readback :
 PipelineArithmetic.regular env s j -> request s j i x -> Arithmetic.value_ok env s j i.
Proof. intro C. exact (readback_clear (PipelineArithmetic.decode _ _ _ _ L N E C)). Qed.
End Step.
End PipelineProduct.
