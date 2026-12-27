From Huma Require Import HumaDutPipelineCell.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus HumaDutWbBase.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutRobDoneCursor.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStqFastTypeQBDReady HumaDutStqFastTypeQBDFf HumaDutRobDoneHead.

From Huma Require Import HumaDutIssueHistory.
From Huma Require Import HumaDutStqFastTypeQBStdWire HumaDutStqFastTypeQBStdCond
 HumaDutStqFastTypeQBStdEdge HumaDutStqFastTypeQBDHistory.
From Huma Require Import HumaDutStqFastTypeQBDMask.

From Huma Require Import HumaDutStqFastTypeQBDHistory.
Module StqFastTypeQBDAccept.
Import StqFastTypeQBDHistory.

Import StqFastTypeQBDFf StqFastTypeQBDReady MatchDecodeBus.
Lemma previous init env s j i : DutTrace.legal init env s (S j) -> (i<16)%nat ->
 live (fst (s (S j))) i=true ->
 StqFastTypeQBStdEdge.update (fst(s j)) i=false -> live (fst(s j)) i=true /\ flag (fst(s j)) (id (StqFastTypeQBDMask.accept i))=true.
Proof.
 intros L I V A.
 destruct (PipelineCell.retained init env s j _ _ _ _ _ _ _ _ _
   L (proj1 (StqFastTypeQBStdWire.wires _ I)) (ports _ I) V A) as [X [K Y]].
 exact (conj X Y).
Qed.
Theorem history init env s t k i :
 DutTrace.legal init env s k -> (i<16)%nat -> StqFastTypeQBDHistory.retained env s t k i ->
 live (fst(s k)) i=true ->
 forall q,(S(S t)<=q<k)%nat -> flag (fst(s q)) (id (StqFastTypeQBDMask.accept i))=true.
Proof.
 intros L I [_ [_ [_ B]]] V.
 exact (IssueHistory.retained (DutTrace.legal init env s) (fun j=>live (fst(s j)) i)
   (fun j=>StqFastTypeQBStdEdge.update (fst(s j)) i) (DutEdge.previous init env s)
   (fun j=>flag (fst(s j)) (id (StqFastTypeQBDMask.accept i))=true)
   (fun j H=>previous _ _ _ j i H I) (S(S t)) k L (fun j J=>proj2 (B j J)) V).
Qed.
End StqFastTypeQBDAccept.
