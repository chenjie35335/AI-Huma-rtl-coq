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
From Huma Require Import HumaDutReadZero HumaDutEdge.
Import Bus ReadZero.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutMatchPath HumaDutStq.
From Huma Require Import HumaDutReclaim.

Import Stq StqWrite.

From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutStqFastTypeQBBirth .
From Huma Require Import HumaDutStqFastTypeQBTrace .
From Huma Require Import HumaDutStqFastTypeQBOrder .
From Huma Require Import HumaDutStqFastTypeQBSequence .

From Huma Require Import HumaDutStqFastTypeQBKeep .

From Huma Require Import HumaDutStqFastTypeQBGrantAt .

From Huma Require Import HumaDutStqFastTypeQBCpStable .

From Huma Require Import HumaDutStqFastTypeQBPaidPending .
From Huma Require Import HumaDutStqFastTypeQBPaidDeferred .

From Huma Require Import HumaDutStqFastTypeQBRestoreOwner .

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqDataSelect HumaDutStqDataSource
 HumaDutStqDataIssue HumaDutStqDataStage.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes .

From Huma Require Import HumaDutStqFastTypeQBPayloadStd HumaDutStqFastTypeQBStdEdge
 HumaDutStqFastTypeQBStdIssue HumaDutStqFastTypeQBStdTree HumaDutStqFastTypeQBStdExpose
 HumaDutReclaim.
Module StqFastTypeQBStdNormal.

Import StqFastTypeQBPayloadStd StqFastTypeQBPayloadAge StqDataIssue.
Definition index p := Z.to_nat ((Stq.id (StqDataStage.advance (StqDataSelect.lane p)) - 53090) / 21).
Lemma wires p : supported p -> (index p<3)%nat /\
 ReadZero.id (StqFastTypeQBStdTree.root (StqFastTypeQBStdIssue.ports (index p)))=
   Stq.id (StqDataStage.uop (StqDataSelect.lane p)).
Proof. intros [<-|[<-|[<-|[]]]];vm_compute;repeat constructor. Qed.
Theorem clear start env s k p :
 DutTrace.legal start env s k -> StqFastTypeQPlain.no_atomic s k -> (0<k)%nat -> supported p ->
 atom s k p=0.
Proof.
 intros L N K P. destruct (wires _ P) as [I E]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold atom,issued_word,cut. rewrite <- E.
 pose proof (bitSlice_bounds 127 (127+1)
   (word (fst (s k)) (ReadZero.id (StqFastTypeQBStdTree.root (StqFastTypeQBStdIssue.ports (index p)))))) as X.
 change (Z.max 0 (127+1-127)) with 1 in X.
 destruct (Z.eq_dec (bitSlice (word (fst (s k)) (ReadZero.id (StqFastTypeQBStdTree.root
    (StqFastTypeQBStdIssue.ports (index p))))) 127 (127+1)) 1) as [A|A];[|lia].
 apply Z.eqb_eq in A. rewrite Reclaim.extract in A by lia.
 destruct (StqFastTypeQBStdIssue.turn _ _ _ H I A) as (i&B&_&T).
 destruct k;[lia|]. exact (False_rect _ (StqFastTypeQBStdEdge.clear _ _ _ _ i L B N
    (StqFastTypeQBStdExpose.row_value _ _ H i B T))).
Qed.
Theorem matched_issue start env s j i a b k p :
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j ->
 StqFastTypeQBPayload.span env s j i a b -> last (std s j i) a j k p ->
 supported p /\ send_at env s k p /\ tags s j i k p /\ identity s j i k p /\
 flag_of (fst (s (S k))) (StqDataSource.rmw (StqDataStage.tag (StqDataSelect.lane p)))=false.
Proof.
 intros L N B [X [W _]].
 destruct (data_hit _ _ _ _ _ _ _ _ _ L B X W) as (P&T&Z).
 pose proof (MatchPath.earlier _ _ _ _ (S k) L ltac:(lia)) as J.
 destruct (issued _ _ _ _ _ _ _ J P T Z) as [Q F].
 pose proof (proj1 (proj2 B)).
 exact (conj P (conj T (conj Z (conj Q (proj2 F (clear _ _ _ _ _
   (DutEdge.previous _ _ _ _ J) ltac:(intros r l Y;apply N;lia) ltac:(lia) P)))))).
Qed.
End StqFastTypeQBStdNormal.
