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
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStqFastTypeQBDReady HumaDutStqFastTypeQBDFf HumaDutRobDoneHead.
From Huma Require Import HumaDutNpcDeepLifeWindow HumaDutRobDoneGrant.
From Huma Require Import HumaDutStqFastTypeQBStdWire HumaDutStqFastTypeQBStdCond HumaDutStqFastTypeQBStdEdge.

From Huma Require Import HumaDutStqFastTypeQBDHistory.
Module StqFastTypeQBDLife.
Import NpcDeepLifeWindow.
Import StqFastTypeQBDFf StqFastTypeQBDReady MatchDecodeBus.
Lemma previous init env s j i : DutTrace.legal init env s (S j) -> (i<16)%nat ->
 live (fst (s (S j))) i=true ->
 running env s j /\ (StqFastTypeQBStdEdge.update (fst(s j)) i=true \/ live (fst(s j)) i=true).
Proof.
 intros L I V.
 destruct (PipelineCell.previous init env s j _ _ _ _ _ _ _ _ _
   L (proj1 (StqFastTypeQBStdWire.wires _ I)) (ports _ I) V) as [[R [F _]] A].
 exact (conj (conj R F) A).
Qed.
Theorem duration init env s t k i :
 DutTrace.legal init env s k -> (i<16)%nat -> StqFastTypeQBDHistory.retained env s t k i ->
 live (fst(s k)) i=true ->
 forall q,(S t<=q<k)%nat -> running env s q.
Proof.
 induction k as [|k IH]; intros L I [T [A [U B]]] V q Q;[lia|].
 destruct (previous _ _ _ _ i L I V) as [P Y].
 destruct (Nat.eq_dec q k) as [->|E];[exact P|].
 destruct Y as [Y|Y];[rewrite (proj2 (B k ltac:(lia))) in Y;discriminate|].
 refine (IH (DutEdge.previous _ _ _ _ L) I _ Y q ltac:(lia)).
 split;[lia|]. split;[exact A|]. split;[exact U|]. intros;apply B;lia.
Qed.
End StqFastTypeQBDLife.
