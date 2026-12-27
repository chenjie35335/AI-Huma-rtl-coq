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

From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots.
From Huma Require Import HumaDutStqFastTypeAmoCause HumaDutStqFastTypeAmoSlots
 HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutEdge HumaDutNpcDeepLdIqStaRow HumaDutStqFastTypeQBWidthGate
 HumaDutStqWrite HumaDutGprPermit HumaDutStqFastTypeAmoCause.

From Huma Require Import HumaDutNpcDeepLdIqStaLatch HumaDutNpcDeepLdIqStaWrite HumaDutStqStaStage
 HumaDutMatchDecodeBus HumaDutReclaim HumaDutStqFastTypeAmoEdge HumaDutStqFastTypeAmoIssue
 HumaDutStqFastTypeAmoTree.
Module NpcDeepLdIqStaIdle.
Import StqFastTypeAmoSlots NpcDeepLdIqStaLatch.
Theorem idle init env s j i :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> (i<64)%nat ->
 ~ data (fst(s(S j))) (current i) 126.
Proof.
 induction j as [|j IH];intros L N I X;apply (NpcDeepLdIqStaRow.edge _ _ _ _ _ L I) in X as [P F].
 - rewrite (GprPermit.reset0 _ _ _ _ L) in P. discriminate.
 - pose proof (DutEdge.previous _ _ _ _ L) as K.
   destruct (StqFastTypeAmoEdge.update _ _).
   + exact (NpcDeepLdIqStaWrite.writing _ _ _ _ _ K I N F).
   + exact (IH K ltac:(intros a m Z;apply N;lia) I F).
Qed.
Lemma issued init env s j p :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> StqStaStage.member_port p ->
 StqWrite.cut (word (fst(s(S j))) (Stq.id (StqStaStage.uop p))) 126 1=0.
Proof.
 intros L N P. destruct (StqFastTypeAmoCause.index _ P) as [I E].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite <-E. unfold StqWrite.cut.
 assert (D:~ Z.testbit (word (fst(s(S j))) (id (root (StqFastTypeAmoIssue.ports (StqFastTypeAmoCause.port p))))) 126=true).
 { intros M. destruct (proj1 (StqFastTypeQBWidthGate.issue _ _ H _ 126 I ltac:(lia)) M) as (r&R&_&V).
   exact (idle _ _ _ _ _ L N R V). }
 rewrite <-Reclaim.extract in D by lia.
 pose proof (bitSlice_bounds 126 (126+1) (word (fst(s(S j))) (id (root (StqFastTypeAmoIssue.ports (StqFastTypeAmoCause.port p)))))) as B.
 apply not_true_iff_false in D. apply Z.eqb_neq in D. replace (2 ^ Z.max 0 (126+1-126)) with 2 in B by reflexivity. lia.
Qed.
Theorem clean init env s j p :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> StqStaStage.member_port p ->
 word (fst(s(S j))) (Stq.id (dest p))=0.
Proof.
 induction j as [|j IH];intros L N P;rewrite (step _ _ _ _ _ L P);unfold next_value.
 - change (LoadLogic.flag (env O) 2) with (MatchDecodeBus.powered (env O)). rewrite (GprPermit.reset0 _ _ _ _ L). reflexivity.
 - pose proof (DutEdge.previous _ _ _ _ L) as K.
   destruct (LoadLogic.flag _ 2);[|reflexivity]. destruct (StqWrite.flag_of _ _).
   + exact (issued _ _ _ _ _ K ltac:(intros a m Z;apply N;lia) P).
   + rewrite (IH K ltac:(intros a m Z;apply N;lia) P). reflexivity.
Qed.
End NpcDeepLdIqStaIdle.
