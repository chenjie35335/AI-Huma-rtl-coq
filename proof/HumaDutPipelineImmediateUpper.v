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

From Huma Require Import HumaDutPipelineArithmetic HumaDutAddProducer HumaDutUpper.
From Huma Require Import HumaDutPipelineImmediatePc HumaDutPipelineImmediateFinal
 HumaDutPipelineSourceValue HumaDutPipelineRegisterReference HumaDutAddMove.
Module PipelineImmediateUpper.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Let i:=Slots.slot (env (S j)).
Let old:=fst (s j).
Let st:=fst (s (S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis E:Priority.event (env j) (env (S j)) old i.

Theorem upper_clear : PipelineArithmetic.decoded env s j -> Upper.upper x -> Arithmetic.value_ok env s j i.
Proof.
 intros C O. refine (PipelineImmediateFinal.readback_clear _ _ _ _ L N E C _). fold i x. split.
 - split;[right;exact O|intros;destruct O;lia].
 - intros NZ. split;[intros;destruct O;lia|].
   intros t m A p P Cl u U En Y q Q G. split;[intros;destruct O;lia|].
   intro Op. pose proof (proj1 Q) as J.
   refine (PipelineImmediatePc.same _ _ _ _ t m q u L E N _ A ltac:(lia) U G).
   intro D. unfold x in Op. fold i in D. rewrite D in Op. discriminate.
Qed.
Theorem upper : PipelineArithmetic.regular env s j -> Upper.upper x -> Arithmetic.value_ok env s j i.
Proof. intro C. exact (upper_clear (PipelineArithmetic.decode _ _ _ _ L N E C)). Qed.
Theorem add_zero_clear : PipelineArithmetic.decoded env s j -> AddProducer.encoding x ->
 bitSlice x 15 20=0 -> Arithmetic.value_ok env s j i.
Proof.
 intros C [O F] Z. refine (PipelineImmediateFinal.readback_clear _ _ _ _ L N E C _). fold i x. split.
 - split;[left;exact O|intros;exact F].
 - intros NZ. split.
   + intros _ M.
     pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
     rewrite W in O,Z.
     exact (proj1 (MoveRoute.shape _ _ _ _ L E (PipelineArithmetic.normal_clear _ _ _ _ L N E C) O M) Z).
   + intros t m A p P Cl u U En Y q Q G. split;[|intros;lia].
     intros _. unfold PipelineSourceValue.ready. cbn [PipelineRegisterReference.version]. unfold AddMove.version.
     rewrite Z. intros B. change (0<0<128) in B. lia.
Qed.
Theorem add_zero : PipelineArithmetic.regular env s j -> AddProducer.encoding x ->
 bitSlice x 15 20=0 -> Arithmetic.value_ok env s j i.
Proof. intro C. exact (add_zero_clear (PipelineArithmetic.decode _ _ _ _ L N E C)). Qed.
Theorem result : PipelineArithmetic.regular env s j ->
 (Upper.upper x \/ (AddProducer.encoding x /\ bitSlice x 15 20=0)) ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros C D n B. refine (Arithmetic.priority _ _ _ _ L E (PipelineArithmetic.normal _ _ _ _ L N E C) n B _).
 intros _. destruct D as [U|[O Z]];[exact (upper C U)|exact (add_zero C O Z)].
Qed.
End Step.
End PipelineImmediateUpper.
