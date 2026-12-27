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

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutMatchPath.
From Huma Require Import HumaDutSqNextControl.

Import StqWrite.

From Huma Require Import HumaDutStqFastTypeQExact.

From Huma Require Import HumaDutStqFastTypeQPendingTools.

From Huma Require Import HumaDutStqFastTypeQExact.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqStaFields.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge.

From Huma Require Import HumaDutStqFastTypeQBPayloadControl.

From Huma Require Import HumaDutStqStaTrRows.

From Huma Require Import HumaDutStqFastTypeQBTarget.
From Huma Require Import HumaDutStqFastTypeQBChoice.
From Huma Require Import HumaDutStqFastTypeQExact HumaDutMatchPath HumaDutSqNextControl
 HumaDutStqFastTypeQBPort HumaDutStqStaTrMux HumaDutStqFastTypeQBSource
 HumaDutStqFastTypeQBSingleControl HumaDutStqFastTypeQBPayloadControl
 HumaDutStqFastTypeQBSingleReply HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge
 HumaDutStqFastTypeQPendingTools HumaDutStqStaFields.
Module StqFastTypeQBSingleEarly.
Import StqFastTypeQBTarget StqFastTypeQBChoice StqFastTypeQBPort.
Theorem received start env s j q :
 DutTrace.legal start env s j -> 0<=q<64 ->
 StqStaTrMux.pick (fst(s j)) q<>None -> source (fst (s j)) q.
Proof.
 intros L Q V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (D:forall b,(b=t0 \/ b=t1 \/ b=t2) -> flag_of (fst (s j)) (hit (final b) (StqStaTrRows.gates q))=true ->
   source (fst (s j)) q).
 { intros b B E. assert (P:final b=p0 \/ final b=p1 \/ final b=p2)
     by (destruct B as [-> | [-> | -> ]];[left|right;left|right;right];reflexivity).
   destruct (decode _ _ _ _ H Q P E) as [M R]. rewrite <- R. exact (chosen _ _ _ _ _ L B M). }
 unfold StqStaTrMux.pick in V.
 destruct (flag_of _ (StqStaTrRows.h2 _)) eqn:T2;[exact (D t2 (or_intror (or_intror eq_refl)) T2)|].
 destruct (flag_of _ (StqStaTrRows.h1 _)) eqn:T1;[exact (D t1 (or_intror (or_introl eq_refl)) T1)|].
 destruct (flag_of _ (StqStaTrRows.h0 _)) eqn:T0;[exact (D t0 (or_introl eq_refl) T0)|contradiction].
Qed.

Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQPendingTools.
Local Opaque StqStaReplay.winner.
Theorem before start env s j i a b k :
 DutTrace.legal start env s j -> span env s j i a b -> (a<k<j)%nat ->
 pending (fst(s k)) (qid s j i)=true ->
 StqFastTypeQBPayloadControl.present (sta env s j i) a j.
Proof.
 intros L B K P. set (q:=qid s j i) in *. pose proof (proj1 (held _ _ _ _ _ _ _ L B)) as Q.
 change (0<=q<64) in Q.
 assert (R:SqNextControl.fresh (fst(s a)) q=true).
 { destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ a L ltac:(lia))) as [d M].
   apply (proj2 (StqFastTypeQExact.every _ _ M q Q)). exists b.
   pose proof (proj1 (proj2 (proj2 B))) as W.
   split;[exact W|]. intros t T. exact (StqFastTypeQExact.unique _ _ _ _ W T). }
 destruct (StqFastTypeQBSingleReply.earlier _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ k L ltac:(lia))
   Q (proj1 K) R (or_introl P)) as (r&X&E).
 pose proof (MatchPath.earlier _ _ _ _ r L ltac:(lia)) as O.
 destruct (received _ _ _ _ _ O Q E) as [A|(l&I&S0&T)].
 - destruct (proj1 (StqFastTypeQBSingleControl.reached _ _ _ _ _ _ _ r L B ltac:(lia)) A) as (u&p&U&V).
   exists u,p. split;[lia|exact V].
 - pose proof (StqFastTypeQBSource.immediate _ _ _ _ _ _ O I S0 T) as W.
   change (sta env s j i r<>None) in W.
   destruct (sta env s j i r) as [p|] eqn:V;[exists r,p;split;[lia|exact V]|contradiction].
Qed.
End StqFastTypeQBSingleEarly.
