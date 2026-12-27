From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutLdOwnerRead.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutStqFastTypeQPlain HumaDutWbRobRetained.
Import NpcDeepLdKeep.
From Huma Require Import HumaDutPipelineWritePower HumaDutPipelineWriteHistory
 HumaDutPipelineWriteWindow HumaDutPipelineWriteTrigger HumaDutNpcDeepLdIqRpTarget
 HumaDutNpcDeepLdIqRpUnique HumaDutPipelineDcw HumaDutPipelineWriteDcl HumaDutNpcDeepLdIqLsuPairs
 HumaDutPipelineWriteWinner.
Import PipelineWriteHistory PipelineWriteWindow PipelineWriteTrigger.
Module PipelineWriteEvent.
Section Origin.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Hypotheses (L:DutTrace.legal init env s j) (N:StqFastTypeQPlain.no_atomic s j).
Lemma live k i q:
 (14<=i<18)%nat -> PipelineWriteDcl.returned (fst(s j)) q i -> trail s i q k j ->
 state (fst(s k)) q=2 /\ PipelineWriteWinner.code (fst(s k)) i=4 /\ ~NpcDeepLdIqLsuPairs.duplicate (fst(s k)) i.
Proof.
 intros I A T. destruct k as [|k];[destruct T;lia|].
 pose proof (PipelineWritePower.powered _ _ _ _ _ _ _ L I A T) as M.
 destruct T as [K [[F [V X]] _]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia)) as P.
 assert (U:StqFastTypeQPlain.no_atomic s (S k)) by (intros a b D;apply N;lia).
 split.
 - rewrite <-X. exact (NpcDeepLdIqRpTarget.pipe _ _ _ _ _ P U ltac:(lia) I V M).
 - split;[exact (PipelineDcw.fired _ _ _ _ _ P I F)|].
   exact (NpcDeepLdIqRpUnique.direct _ _ _ _ _ P U ltac:(lia) I V).
Qed.
Lemma event k p i l q:
 0<=q<64 -> (14<=i<18 /\ 14<=l<18 /\ i<>l /\ k<p)%nat ->
 PipelineWriteDcl.returned (fst(s j)) q i -> PipelineWriteDcl.returned (fst(s j)) q l ->
 trail s i q k j -> trail s l q p j ->
 epoch (fst(s k)) i=word (fst(s k)) (LdOwnerRead.ff q 3) ->
 exists t,(k<=t<p)%nat /\ interrupt (fst(s t)) q.
Proof.
 intros Q [I [U [D T]]] A B K P E.
 destruct (live _ _ _ I A K) as [X [F Z]]. pose proof (proj1 (live _ _ _ U B P)) as Y.
 destruct K as [J [[_ [V O]] _]],P as [R _].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia))) as [d H].
 exact (crossing _ _ _ _ L N k p q ltac:(lia) Q X (match_request _ _ _ _ H Q I V O Z E F X) Y).
Qed.
End Origin.
End PipelineWriteEvent.
