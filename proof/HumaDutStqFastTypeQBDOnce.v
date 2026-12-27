From Huma Require Import HumaDutPipelineCell.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutWbBase.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained HumaDutRobDoneCursor.

From Huma Require Import HumaDutMatchDecodeBus HumaDutStqWrite.

From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutStqFastTypeQBDReady HumaDutStqFastTypeQBDFf
 HumaDutStqFastTypeQBDRead HumaDutRobDoneHead.

From Huma Require Import HumaDutStqFastTypeQBDEmit HumaDutStqFastTypeQBDKill.
From Huma Require Import HumaDutIssueHistory.
From Huma Require Import HumaDutStqFastTypeQBStdWire HumaDutStqFastTypeQBStdCond
 HumaDutStqFastTypeQBStdEdge HumaDutStqFastTypeQBStdIssue HumaDutStqFastTypeQBStdTree
 HumaDutStqDataStage HumaDutStqDataSelect HumaDutStqDataIssue HumaDutStqFastTypeQBStdNormal
 HumaDutStqFastTypeQBDHistory.
From Huma Require Import HumaDutStqDataIssue HumaDutStqDataStage HumaDutStqDataSelect
 HumaDutStqFastTypeQBStdNormal.
From Huma Require Import HumaDutStqFastTypeQBDHistory.
Module StqFastTypeQBDOnce.
Import StqFastTypeQBDHistory.

Import StqFastTypeQBDFf StqFastTypeQBDReady MatchDecodeBus.
Lemma previous init env s j i : DutTrace.legal init env s (S j) -> (i<16)%nat ->
 live (fst (s (S j))) i=true ->
 StqFastTypeQBStdEdge.update (fst(s j)) i=false -> live (fst(s j)) i=true /\ flag (fst(s j)) (id (StqFastTypeQBDKill.held i))=true.
Proof.
 intros L I V A.
 destruct (PipelineCell.retained init env s j _ _ _ _ _ _ _ _ _
   L (proj1 (StqFastTypeQBStdWire.wires _ I)) (ports _ I) V A) as [X [K Y]].
 exact (conj X K).
Qed.
Theorem once init env s t k p i q b m :
 DutTrace.legal init env s k -> (i<16)%nat -> wrote env s k i t m ->
 StqDataIssue.supported p ->
 StqFastTypeQBStdTree.route (fst(s k)) (StqFastTypeQBStdIssue.ports (StqFastTypeQBStdNormal.index p)) i ->
 (S(S t)<=q<k)%nat -> StqDataIssue.supported b -> StqWrite.flag_of (fst(s q)) (StqDataStage.advance (StqDataSelect.lane b))=true ->
 StqFastTypeQBStdTree.route (fst(s q)) (StqFastTypeQBStdIssue.ports (StqFastTypeQBStdNormal.index b)) i -> False.
Proof.
 intros L I [[_ [_ [_ B]]] _] P R Q C E A.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (StqFastTypeQBDRead.current _ _ _ _ H (proj1 (StqFastTypeQBStdNormal.wires _ P)) I R) as V.
 pose proof (IssueHistory.retained (DutTrace.legal init env s) (fun j=>live (fst(s j)) i)
   (fun j=>StqFastTypeQBStdEdge.update (fst(s j)) i) (DutEdge.previous init env s)
   (fun j=>flag (fst(s j)) (id (StqFastTypeQBDKill.held i))=true)
   (fun j H=>previous _ _ _ j i H I) (S(S t)) k L (fun j J=>proj2 (B j J)) V q Q) as X.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L ltac:(lia))) as [e G].
 pose proof (StqFastTypeQBDKill.blocked _ _ _ G I (StqFastTypeQBDEmit.fired _ _ G b i C E I A)) as Y.
 congruence.
Qed.
End StqFastTypeQBDOnce.
