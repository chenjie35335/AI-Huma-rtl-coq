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

From Huma Require Import HumaDutPriority HumaDutSlots HumaDutEdge.
From Huma Require Import HumaDutArithmeticRoute HumaDutArithmetic.

From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutCsrEvent HumaDutPipelineWidth.
From Huma Require Import HumaDutMoveRoute HumaDutPrf.

From Huma Require Import HumaDutUpperExecution.
From Huma Require Import HumaDutExLoadReplay.

From Huma Require Import HumaDutPipelineImmediateTrace HumaDutPipelineImmediateWindow
 HumaDutPipelineArithmetic HumaDutUValue HumaDutAddProducer.
Module PipelineImmediateFinal.
Import PipelineImmediateWindow.
Definition request s j i x :=
 PipelineImmediateTrace.encoding x /\
 (bitSlice x 7 12<>0 -> (x mod 128=19 -> MoveRoute.marker s j i<>1) /\ inputs s j i x).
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
 intros C [Enc D] NZ.
 pose proof (PipelineArithmetic.normal_clear _ _ _ _ L N E C) as K.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
 fold i in NZ. rewrite <- W in NZ. destruct (D NZ) as [No Source].
 assert (Tag:Prf.preg old i<>0).
 { apply (PipelineArithmetic.allocated_clear _ _ _ _ L N E C);fold i;rewrite <- W;[exact NZ|].
   unfold ArithmeticRoute.select. destruct Enc as [[O|[O|O]] _];rewrite O;[exact (fun _=>No O)|discriminate|discriminate]. }
 pose proof (replay _ _ _ _ L E N K Enc No NZ Tag Source) as V. fold i x in V.
 destruct Enc as [[O|O] F].
 - assert (A:AddProducer.encoding x) by exact (conj O (F O)).
   pose proof (add _ _ _ _ A V) as B. rewrite W in A,B.
   exact (AddProducer.value _ _ _ _ L E K A B ltac:(fold i;now rewrite <- W)).
 - pose proof (upper _ _ _ _ O V) as B.
   fold i. rewrite <-W. unfold UValue.write.
   assert (Y:(x mod 128 =? 23) || (x mod 128 =? 55)=true).
   { rewrite orb_true_iff,!Z.eqb_eq. exact O. }
   rewrite Y. f_equal.
   rewrite <- (ExLoadReplay.on_trace _ _ _ _ i (DutEdge.previous _ _ _ _ L)).
   symmetry. exact (UpperExecution.upper_at _ _ _ _ _ _ _ L E (proj1 (proj1 (orb_false_iff _ _) (proj1 K))) B).
Qed.
Theorem readback :
 PipelineArithmetic.regular env s j -> request s j i x -> Arithmetic.value_ok env s j i.
Proof. intro C. exact (readback_clear (PipelineArithmetic.decode _ _ _ _ L N E C)). Qed.
Theorem result :
 PipelineArithmetic.regular env s j -> request s j i x ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros C D n B. exact (Arithmetic.priority _ _ _ _ L E (PipelineArithmetic.normal _ _ _ _ L N E C) n B (fun _=>readback C D)).
Qed.
Theorem lui :
 PipelineArithmetic.regular env s j -> x mod 128=55 ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros C O. apply (result C). split.
 - split;[right;right;exact O|intros;lia].
 - intros NZ. split;[intros;lia|].
   intros t m A p P Cl u U En Y q Q G. split;intros;lia.
Qed.
End Step.
End PipelineImmediateFinal.
