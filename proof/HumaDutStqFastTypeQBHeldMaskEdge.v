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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge.
Import PrfEdge.

From Huma Require Import HumaDutStatusBits.
From Huma Require Import HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask.
From Huma Require Import HumaDutExMulWinner HumaDutExMulCapture HumaDutCapture HumaDutStqWrite.
From Huma Require Import HumaDutStqFastTypeQBHeldSlice.

From Huma Require Import HumaDutStqFastTypeQBHeldRegister HumaDutStqFastTypeQBClear HumaDutNpcDeepLdIqTagBits.
Module StqFastTypeQBHeldMaskEdge.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits StqFastTypeQBHeldSlice.
Definition connected p f t k b :=
 found t 26 32 (id k) /\ StqFastTypeQBHeldRegister.subfield f 26 32 b 38 /\
 Capture.ff 32 (direct k 32) (ReadZero.t (load p) 257 26) /\
 drives (mask p) 32 (NpcDeepLdIqTagBits.gate (ReadZero.t (pack p) 257 26)).
Lemma latched st after p t f q :
 PrfEdge.timing st after -> ExMulDispatch.checked p ->
 ExMulIssue.chosen (pack p) q f t ->
 forall k b h,connected p f t k b -> 0<=h<32 ->
 Z.testbit (word after (id k)) h=
 ((if flag st (id q) then Z.testbit (StqWrite.cut (word st b) 38 32) h else Z.testbit (word st (id k)) h)
 && negb (StqFastTypeQBClear.cleared st h)).
Proof.
 intros (d & a & H & _ & R & J & U) (T & L & M & _) (X&Y&A&B&C&D&E).
 pose proof (ExMulMask.payload _ _ H _ A) as P. rewrite X in P.
 pose proof (ExMulMask.payload _ _ H _ B) as Q. rewrite Y in Q.
 pose proof (tap_bit _ _ H _ _ _ D) as G.
 pose proof (ExMulWinner.read_word _ _ H _ _ _ C
    (LoadLogic.mux _ _ H _ _ _ 257 _ _ _ _ _ _ E ltac:(lia) G P Q)) as Z.
 change (word st (id (pack p))=if flag st (id q) then data st f else data st t) in Z.
 destruct (ExMulMask.payload _ _ H _ T) as [O V].
 assert (S:rd d st (id (load p)) = value 257 (cleared (word st (id (pack p))) (word st (id (mask p))))).
 { exact (masked_value _ _ H _ 257 _ true _ M ltac:(lia) O R V). }
 rewrite (proj1 (typed _ _ H _ _ _ _ L)) in S.
 assert (D0:word st (id (load p)) = cleared (word st (id (pack p))) (word st (id (mask p)))).
 { unfold word at 1. rewrite S. reflexivity. }

 intros k b h (B0&I0&K&G0) Range.
 pose proof (Capture.capture _ _ _ J U _ _ _ K) as K0.
 change (word after (id k)=StqWrite.cut (word st (id (load p))) 26 32) in K0.
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ G0))) as Bound.
 rewrite K0,D0. unfold cleared. change field with StqWrite.cut.
 rewrite !StqWrite.cut_split by lia. rewrite (proj2 (Z.ltb_lt 26 58) ltac:(lia)),Z.ltb_irrefl. replace (26-26) with 0 by lia.
 rewrite (StqWrite.cut_zero (word st (id (mask p))) 32) by lia. rewrite (Z.mod_small _ _ Bound).
 assert (Proper:proper 32 (ReadZero.t (pack p) 257 26)).
 { split;[exact C|]. change (0<=26 /\ 26+32<=257 /\ 257<2^32);lia. }
 rewrite (NpcDeepLdIqTagBits.masked _ _ H _ _ h Proper G0 Range).
 change (pick st 32 (ReadZero.t (pack p) 257 26)) with (StqWrite.cut (word st (id (pack p))) 26 32).
 rewrite Z. destruct (flag st (id q)).
 - rewrite (proj2 (proj2 (proj2 (StqFastTypeQBHeldRegister.project _ _ _ _ _ _ A I0)))). reflexivity.
 - rewrite (proj2 (proj2 (proj2 (StqFastTypeQBHeldSlice.project _ _ _ _ _ _ H B B0)))). reflexivity.
Qed.
End StqFastTypeQBHeldMaskEdge.
