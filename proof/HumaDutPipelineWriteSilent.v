From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutPipelineWriteCache.
Import PipelineWriteCache.

From Huma Require Import HumaDutPipelineWriteBits.
Import PipelineWriteBits.
From Huma Require Import HumaDutPipelineWriteValid.
Import PipelineWriteValid StqFastTypeQBHeldFeedback.
From Huma Require Import HumaDutPipelineWriteAgain.

Module PipelineWriteSilent.
Import PipelineWriteAgain.
Definition stop (i:nat):=L (184886+66*(Z.of_nat i-14)+(if Nat.eqb i 17 then 2 else 0)) 106 (237+(i-14))%nat.
Lemma cert i:(14<=i<18)%nat -> let p:=wires i in
 drives (stop i) 1 (la (tap_expr 1 (line7 retryV i)) (op (retry p))) /\
 drives (last p) 1 (VExprUniOp VUniNot (op (stop i))) /\
 drives (free p) 1 (VExprUniOp VUniNot (tap_expr 1 (line7 oldV i))).
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate.
Qed.
Lemma rejected d st i:
 observed d st -> (14<=i<18)%nat -> flag st (id (retry (wires i)))=true ->
 waiting st i=false /\ flag st (id (hit i))=false.
Proof.
 intros H I X. destruct (cert _ I) as (D&E&F).
 destruct (PipelineWriteAgain.verify _ I) as (_&B&C&G&_&_&_&A&U&T&_&J&_).
 pose proof (tap7 _ _ _ _ H I U) as N. unfold waiting.
 pose proof (proj2 (high _ _ H _ _ _ B (width_of _ _ _ G) C X)) as V.
 assert (Q:PhysicalGuard.read d st (id (free (wires i))) (negb (nthBit st (id oldV) i))).
 { apply (compute _ _ H _ _ _ _ _ _ F). unfold ev,RV.resize,RV.cast in *.
   cbn [evalExpr] in *. rewrite N. destruct (nthBit st (id oldV) i);reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ Q),negb_true_iff in V. split;[exact V|].
 pose proof (tap7 _ _ _ _ H I A) as M.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ B)) as R.
 pose proof (proj2 (replay _ _ _ H I X)) as Y. unfold rewind in Y. rewrite Y in M. rewrite X in R.
 pose proof (logical _ _ H _ _ _ true true D M R) as W.
 assert (Z:PhysicalGuard.read d st (id (last (wires i))) false).
 { apply (compute _ _ H _ _ _ _ _ _ E). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold rd in W. rewrite W. reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ false T
    (tap_bit _ _ H _ _ _ (width_of _ _ _ J)) Z)). apply andb_false_r.
Qed.
End PipelineWriteSilent.
