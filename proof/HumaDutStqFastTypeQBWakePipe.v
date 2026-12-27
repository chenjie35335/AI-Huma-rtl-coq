From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutReadRoute.
Import PrfEdge.

From Huma Require Import HumaDutStatusBits.
From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExMulDispatch HumaDutExMulIssue
 HumaDutExMulMask.
From Huma Require Import HumaDutCapture HumaDutStqWrite HumaDutCsrIrq.
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutStqFastTypeQBHeldRegister.
Module StqFastTypeQBWakePipe.
Import ExMulMask ExMulDispatch StatusBits StqFastTypeQBHeldRegister.
Lemma sampled st after p t f q b k :
 PrfEdge.timing st after -> ExMulDispatch.checked p ->
 ExMulIssue.chosen (pack p) q f t ->
 subfield f 109 1 b 126 -> ExAluIssue.sample p k 109 1 -> flag st (id q)=true ->
 word after (id k)=StqWrite.cut (word st b) 126 1.
Proof.
 intros P C S0 I F Y.
 destruct P as (d & a & H & _ & R & J & U).
 pose proof (ExMulIssue.select _ _ _ _ _ _ H S0 Y) as Z.
 destruct C as (T&L&M&_). destruct S0 as (_&_&A&_).
 destruct (ExMulMask.payload _ _ H _ T) as [O V].
 assert (S:rd d st (id (load p)) = value 257 (cleared (word st (id (pack p))) (word st (id (mask p))))).
 { exact (masked_value _ _ H _ 257 _ true _ M ltac:(lia) O R V). }
 rewrite (proj1 (typed _ _ H _ _ _ _ L)) in S.
 assert (D0:word st (id (load p)) = cleared (word st (id (pack p))) (word st (id (mask p)))).
 { unfold word at 1. rewrite S. reflexivity. }
 pose proof (Capture.capture _ _ _ J U _ _ _ F) as X.
 change (word after (id k)=field (word st (id (load p))) 109 1) in X.
 rewrite X,D0,high,Z by lia. exact (proj2 (proj2 (proj2 (project _ _ _ _ _ _ A I)))).
Qed.
Import StqFastTypeQBHeldFeedback ExAluEnable.
Lemma alive st after p :
 PrfEdge.timing st after -> wired p -> flag st (id (fire p))=true ->
 word after (id (valid p))=1.
Proof.
 intros T (_&_&W&V&_&M&_&B&C&D&F&_) Q.
 apply (proj1 (Z.eqb_eq _ _)).
 change (flag after (id (valid p))=true).
 rewrite (captured _ _ _ _ T F).
 destruct T as (d&a&H&_&R&_).
 rewrite (validity _ _ H _ _ M (width_of _ _ _ C) D R).
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _ C
    (tap_bit _ _ H _ _ _ W) (tap_bit _ _ H _ _ _ (width_of _ _ _ B)))),Q,orb_true_r. reflexivity.
Qed.
End StqFastTypeQBWakePipe.
