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
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutStq.

From Huma Require Import HumaDutStqFastTypeQBStdTree HumaDutStqFastTypeQBStdBus.
Import StqFastTypeQBStdTree.
Module B165 := StqFastTypeQBStdBus.
From Huma Require Import HumaDutStqFastTypeQBStdSlots.

From Huma Require Import HumaDutEdge HumaDutNpcDeepLdIqStdRow HumaDutStqFastTypeQBDGate
 HumaDutStqWrite HumaDutGprPermit.

From Huma Require Import HumaDutNpcDeepLdIqStdLatch HumaDutNpcDeepLdIqStdWrite
 HumaDutStqFastTypeQBStdNormal HumaDutStqFastTypeQBStdIssue HumaDutStqFastTypeQBStdEdge
 HumaDutStqDataIssue HumaDutStqDataStage HumaDutStqDataSelect HumaDutMatchDecodeBus HumaDutReclaim
 HumaDutStqFastTypeQBStdTree.
Module NpcDeepLdIqStdIdle.
Import StqFastTypeQBStdSlots NpcDeepLdIqStdLatch.
Theorem idle init env s j i :
 DutTrace.legal init env s (S j) -> (i<16)%nat ->
 ~ data (fst(s(S j))) (current i) 126.
Proof.
 induction j as [|j IH];intros L I X;apply (NpcDeepLdIqStdRow.edge _ _ _ _ _ L I) in X as [P F].
 - rewrite (GprPermit.reset0 _ _ _ _ L) in P. discriminate.
 - pose proof (DutEdge.previous _ _ _ _ L) as K.
   destruct (StqFastTypeQBStdEdge.update _ _).
   + exact (NpcDeepLdIqStdWrite.writing _ _ _ _ _ K I F).
   + exact (IH K I F).
Qed.
Lemma issued init env s j p :
 DutTrace.legal init env s (S j) -> StqDataIssue.supported p ->
 StqWrite.cut (word (fst(s(S j))) (Stq.id (StqDataStage.uop (StqDataSelect.lane p)))) 126 1=0.
Proof.
 intros L P. destruct (StqFastTypeQBStdNormal.wires _ P) as [I E].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite <-E. unfold StqWrite.cut.
 assert (D:~ Z.testbit (word (fst(s(S j))) (id (root (StqFastTypeQBStdIssue.ports (StqFastTypeQBStdNormal.index p))))) 126=true).
 { intros M. destruct (proj1 (StqFastTypeQBDGate.issue _ _ H _ 126 I ltac:(lia)) M) as (r&R&_&V).
   exact (idle _ _ _ _ _ L R V). }
 rewrite <-Reclaim.extract in D by lia.
 pose proof (bitSlice_bounds 126 (126+1) (word (fst(s(S j))) (id (root (StqFastTypeQBStdIssue.ports (StqFastTypeQBStdNormal.index p)))))) as B.
 apply not_true_iff_false in D. apply Z.eqb_neq in D. replace (2 ^ Z.max 0 (126+1-126)) with 2 in B by reflexivity. lia.
Qed.
Theorem clean init env s j p :
 DutTrace.legal init env s (S j) -> StqDataIssue.supported p ->
 word (fst(s(S j))) (Stq.id (dest (StqDataSelect.lane p)))=0.
Proof.
 induction j as [|j IH];intros L P;rewrite (step _ _ _ _ _ L P);unfold next_value.
 - change (LoadLogic.flag (env O) 2) with (MatchDecodeBus.powered (env O)). rewrite (GprPermit.reset0 _ _ _ _ L). reflexivity.
 - pose proof (DutEdge.previous _ _ _ _ L) as K.
   destruct (LoadLogic.flag _ 2);[|reflexivity]. destruct (StqWrite.flag_of _ _).
   + exact (issued _ _ _ _ _ K P).
   + rewrite (IH K P). reflexivity.
Qed.
End NpcDeepLdIqStdIdle.
