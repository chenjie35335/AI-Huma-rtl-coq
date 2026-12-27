From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge.
Import PrfEdge.

From Huma Require Import HumaDutExAluEnable.
From Huma Require Import HumaDutExDiv.

From Huma Require Import HumaDutStqFastTypeQBHeldUnit1 HumaDutStqFastTypeQBHeldUnit3
 HumaDutPipelineWakeForward HumaDutExDivSign.
From Huma Require Import HumaDutPipelineWakeInput HumaDutNpcDeepLdIqDivMask HumaDutNpcDeepLdIqDeny
 HumaDutNpcDeepLifeWait HumaDutStqFastTypeQBHeldBefore HumaDutPipelineWakeBits
 HumaDutPipelineWakeExclude.
From Huma Require Import HumaDutPipelineWakeSocket HumaDutPipelineWakeHold HumaDutNpcDeepLdIqDivide
 HumaDutPipelineWakeForward.
Module PipelineWakeActive.
Import PipelineWakeInput ExDiv NpcDeepLdIqDeny NpcDeepLdIqDivMask.
Definition aligned st b := flag st (id (ExAluEnable.valid (socket b)))=true /\
 forall h,0<=h<32 -> Z.testbit (bits st b) h=Z.testbit (initial_mask st b) h.
Lemma back init env s j b :
 DutTrace.legal init env s (S j) -> flag (fst(s(S j))) (id (busy (lane b)))=true ->
 flag (fst(s j)) (id (ExAluEnable.fire (socket b)))=false /\ aligned (fst(s(S j))) b.
Proof.
 induction j as [j IH] using lt_wf_ind. intros L B.
 destruct (NpcDeepLdIqDivide.accepted _ _ _ (checked b) (PipelineWakeForward.valid b) _ _ _ _ L B)
   as [J [R G]].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (PrfEdge.running _ _ _ _ L (NpcDeepLifeWait.power _ _ _ _ P
   (StqFastTypeQBHeldBefore.power _ _ _ _ P R))) as T.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 assert (A:flag (fst(s j)) (id (en (lane b)))=true /\
  (flag (fst(s j)) (id (accept (lane b)))=false -> aligned (fst(s j)) b)).
 { destruct G as [(C&E&_)|(C&X&_)].
   - split;[exact E|]. unfold ExDivSign.sel in C. congruence.
   - pose proof (proj2 (alive _ _ _ _ _ L (checked b) C B)) as K.
     destruct (clear _ _ H _ X K) as [F Y].
     assert (M:aligned (fst(s j)) b) by (destruct j;[lia|exact (proj2 (IH j ltac:(lia) P X))]).
     split;[|exact (fun _=>M)].
     refine (PipelineWakeSocket.nominal _ _ b H (proj1 M) F _).
     rewrite <-(PipelineWakeHold.agrees _ _ _ _ H (proj2 M)). exact Y. }
 destruct A as [E Al].
 pose proof (PipelineWakeHold.kept _ _ _ _ b L R E B) as Kept.
 assert (No:flag (fst(s j)) (id (ExAluEnable.fire (socket b)))=false)
    by (destruct b;[exact (PipelineWakeExclude.block3 _ _ H Kept)|exact (PipelineWakeExclude.block1 _ _ H Kept)]).
 split;[exact No|]. split.
 - refine (PipelineWakeSocket.valid_next _ _ _ T _ Kept).
   destruct b;[exact (proj1 StqFastTypeQBHeldUnit3.wired)|exact (proj1 StqFastTypeQBHeldUnit1.wired)].
 - intros h V. rewrite (PipelineWakeBits.step _ _ _ _ b h L V R),(PipelineWakeBits.slot _ _ b h T V),No.
   destruct (flag (fst(s j)) (id (accept (lane b)))) eqn:C;[reflexivity|].
   now rewrite (proj2 (Al eq_refl) h V).
Qed.
Theorem available init env s j b :
 DutTrace.legal init env s (S j) -> flag (fst(s j)) (id (ExAluEnable.fire (socket b)))=true ->
 flag (fst(s(S j))) (id (busy (lane b)))=false.
Proof.
 intros L F. destruct (flag _ (id (busy _))) eqn:B;[|reflexivity].
 rewrite (proj1 (back _ _ _ _ _ L B)) in F. discriminate.
Qed.
End PipelineWakeActive.
