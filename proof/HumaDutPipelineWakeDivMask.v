From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathRowIssue.
From Huma Require Import HumaDutNpcDeepLifeWait.

From Huma Require Import HumaDutNpcDeepMaskBase HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited.

From Huma Require Import HumaDutStqFastTypeQBClear.

From Huma Require Import HumaDutStqFastTypeQBHeldMaskRead.
From Huma Require Import HumaDutPipelineWakeDivAge HumaDutPipelineWakeDivEdge HumaDutPipelineWakeDivIssue.
Module PipelineWakeDivMask.
Import CsrPathRowIssue WbRobRetained PipelineWakeDivAge PipelineWakeDivIssue.
Lemma retained env s j b k u q h :
 history env s b j k u -> (k<q<=j)%nat -> 0<=h<32 ->
 Z.testbit (bits (fst(s k)) u) h=true ->
 (forall v,(k<=v<q)%nat -> StqFastTypeQBClear.cleared (fst(s v)) h=false) ->
 Z.testbit (PipelineWakeDivEdge.mask (fst(s q)) b) h=true.
Proof.
 intros (_&_&G) Q H A C. induction q as [|q IH];[lia|].
 rewrite (proj2 (proj2 (proj2 (G q ltac:(lia)))) h H),C by lia.
 destruct (Nat.eqb_spec q k).
 - rewrite A. reflexivity.
 - rewrite (IH ltac:(lia) ltac:(intros;apply C;lia)). reflexivity.
Qed.
Theorem survives init env s j n u k q b :
 DutTrace.legal init env s j -> (n<128)%nat -> history env s b j k u ->
 tag (fst(s k)) u=Z.of_nat n -> fresh s k u ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 (k<q<j)%nat -> unallocated s k q n -> NpcDeepLifeWait.survives (fst(s q)) n.
Proof.
 intros L N T Z Fr B P Q Un.
 pose proof T as (K&[A [E W]]&Steps). assert (U:(u<6)%nat) by lia.
 destruct (Steps q ltac:(lia)) as [Pow [_ [Gate _]]].
 pose proof (prefix _ _ _ _ q L ltac:(lia)) as Lq.
 destruct (Frame.at_edge _ _ _ _ Lq) as [d H].
 pose proof (NpcDeepLifeWait.power _ _ _ _ Lq Pow) as Reset.
 apply (NpcDeepMaskBase.retain d (fst(s q)) n (PipelineWakeDivEdge.mask (fst(s q)) b) H).
 - intros V y G. destruct (StqFastTypeQBHeldMaskRead.receive init env s k q n u (word (fst(s q)) 236989)
    (prefix _ _ _ _ (S q) L ltac:(lia)) ltac:(lia) N U E Z Fr Un
    ltac:(intros r i h;apply B;lia) ltac:(intros r h;apply P;lia)
    Reset V eq_refl y G) as [I J].
   pose proof (proj1 (PhysicalPc.get d (fst(s q)) H 236989 5 849 1017 ltac:(vm_compute;auto))) as Bound.
   exact (retained env s j b k u q _ T ltac:(lia) Bound I J).
 - rewrite (proj2 (Nat.eqb_neq q k) ltac:(lia)) in Gate. exact Gate.
Qed.
End PipelineWakeDivMask.
