From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.

From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuValid.
Import NpcDeepLdIqLsuStage NpcDeepLdIqLsuValid.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.
From Huma Require Import HumaDutTrace HumaDutEdge HumaDutExLoadMux HumaDutMatchDecodeBus
 HumaDutPipelineWriteFeedback HumaDutNpcDeepLdIqLsuPairs HumaDutNpcDeepLifeWait HumaDutRetire.
Import HumaNative.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutNpcDeepLdIqS2Switch.
Module NpcDeepLdIqS2Grant.
Import NpcDeepLdIqS2Record NpcDeepLdIqS2Switch.
Definition req:=ArbBus.Cat (ArbBus.Zero 21) (ArbBus.Cat (ArbBus.Wire 4 (ExLoadMux.direct (extra (row 17)) 4))
  (ArbBus.Wire 6 (entry (line1 17)))).
Definition side:=L 177400 809 222.
Lemma direct d st q:observed d st -> word st (id (fresh owner))<>0 ->
 flag st (id (fresh previous))=true -> bitSlice (word st (id (fresh key))) 0 6=q ->
 flag st 177400=true /\ flag st (id (send (row 17)))=true /\
 flag st (id (enabled (line 17)))=true /\ NpcDeepLdIqLsuPairs.index st 17=q.
Proof.
 intros H N E T. apply Z.eqb_neq in N.
 assert (W:drives pick_lsu 1 (VExprUniOp VUniOr (op (fresh owner))) /\
   drives side 1 (VExprUniOp VUniOr (op (fresh owner))) /\
   drives (fresh previous) 1 (VExprCond (op pick_lsu) (op (send (row 17))) (op (old previous))) /\
   drives (fresh key) 31 (VExprCond (op pick_lsu) (ArbBus.expr req) (op (old key))) /\ ArbBus.valid req)
   by (vm_compute;repeat constructor;discriminate).
 destruct W as (A&B&C&D&V). destruct check as (G&J&Y).
 destruct (PipelineWriteReq.checked 17 ltac:(lia)) as (_&_&_&_&_&_&_&_&_&M&P&R&_).
 assert (U:flag st (id pick_lsu)=true) by (rewrite (reduce _ _ _ _ H (proj1 (proj2 G)) A),N;reflexivity).
 split;[rewrite (reduce _ _ _ _ H (proj1 (proj2 G)) B : flag st 177400=_),N;reflexivity|].
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ A)) as X.
 unfold flag in E. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) C X
    (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ M)) (PhysicalPc.get _ _ H _ _ _ _ (proj1 Y))),U in E.
 split;[exact E|]. split;[exact (proj1 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ M P R E))|].
 rewrite (ExLoadResponse.conditional _ _ H _ 31 _ _ _ _ _ _ ltac:(lia) D X
    (ArbBus.evaluate _ _ _ H V) (PhysicalPc.get _ _ H _ _ _ _ (proj1 J))),U in T.
 rewrite <-T. exact (eq_sym (ArbBus.slice d st req 0 6 (Some (entry (line1 17))) H V
   ltac:(lia) ltac:(lia) ltac:(change (6<=31);lia) eq_refl)).
Qed.
Theorem recovered init env s j q:DutTrace.legal init env s (S j) ->
 saved (fst(s(S j))) q ->
 (0<j)%nat /\ flag (fst(s j)) 177400=true /\ PipelineWriteFeedback.launch (fst(s j)) (fst(s(S j))) 17 q.
Proof.
 intros L [A [B C]].
 destruct check as (G&J&Y).
 change (word (fst(s(S j))) (id (old owner))<>0) in A.
 change (word (fst(s(S j))) (id (old previous))=?1=true) in B.
 change (bitSlice (word (fst(s(S j))) (id (old key))) 0 6=q) in C.
 rewrite (transfer _ _ _ _ _ 2 L ltac:(lia) G) in A.
 rewrite (transfer _ _ _ _ _ 1 L ltac:(lia) Y) in B.
 rewrite (transfer _ _ _ _ _ 31 L ltac:(lia) J) in C.
 destruct (MatchDecodeBus.powered (env j)) eqn:F;[|contradiction].
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 destruct (direct d _ _ H A B C) as (E&T&P&U).
 split.
 - destruct j as [|j];[|lia]. pose proof (NpcDeepLifeWait.power _ _ _ _ K F) as X.
   destruct L as (a1&a2&a3&a4&_&_&_&_&_&Z&_). discriminate (Retire.unique _ _ _ _ _ X Z).
 - split;[exact E|]. split;[exact T|]. unfold NpcDeepLdIqLsuPairs.valid,NpcDeepLdIqLsuPairs.address.
   destruct (registers _ _ _ _ 17 L ltac:(lia)) as [Z [_ W]]. rewrite W,Z. exact (conj P U).
Qed.
End NpcDeepLdIqS2Grant.
