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

From Huma Require Import HumaDutMatchPath HumaDutStq.

From Huma Require Import HumaDutStqUpdate.
Import Stq.

From Huma Require Import HumaStore.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqStaFields HumaDutStqStaHistory.
From Huma Require Import HumaDutStqStaResult.

From Huma Require Import HumaDutStqFastTypeQBPayloadValid.

From Huma Require Import HumaDutStqFastTypeQBDelivered.

From Huma Require Import HumaDutStqFastTypeQBChoice HumaDutStqStaMux HumaDutStqStaHistory.

From Huma Require Import HumaDutStqFastTypeQBDirect HumaDutStqFastTypeQBPort.
Module StqFastTypeQBSource.

Import StqStaMux StqFastTypeQBChoice StqFastTypeQBDirect StqFastTypeQBPayloadValid
 StqFastTypeQBPayload StqFastTypeQBDelivered.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner.
Lemma immediate start env s j i q :
 DutTrace.legal start env s j -> 0<=i<3 -> selected (fst (s j)) i=true ->
 word (fst (s j)) (id (tag i))=q -> StqStaReplay.winner env s j q<>None.
Proof.
 intros L I S T. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (StqFastTypeQBDirect.active _ _ H _ I S) as (p&Q&A).
 assert (E:q=p).
 { pose proof A as Y. unfold hit,HumaStore.sd_hit in Y. rewrite !andb_true_iff in Y.
   pose proof (proj1 (Z.eqb_eq _ _) (proj2 (proj1 (proj1 Y)))) as V.
   rewrite <- T. assert (i=0 \/ i=1 \/ i=2) as D by lia.
   destruct D as [-> | [-> | -> ]];exact V. }
 subst p. intro W. pose proof (StqStaHistory.route _ _ _ _ q L) as R.
 rewrite W in R. unfold winner in R.
 assert (i=0 \/ i=1 \/ i=2) as D by lia.
 destruct D as [-> | [-> | -> ]];cbn [lane] in A;rewrite A in R;
   repeat match type of R with context [if ?c then _ else _] => destruct c end;discriminate.
Qed.
Theorem response start env s t q v :
 DutTrace.legal start env s t -> 0<=q<64 -> StqStaResult.returned env s t q=Some v ->
 available (fst (s t)) q 21=true \/ StqStaReplay.winner env s t q<>None.
Proof.
 intros L Q R. destruct (StqFastTypeQBPort.received _ _ _ _ _ _ L Q R) as [A|(i&I&S&T)].
 - left. exact A.
 - right. exact (immediate _ _ _ _ _ _ L I S T).
Qed.
Theorem covered start env s j i a b :
 DutTrace.legal start env s j -> span env s j i a b -> sourced env s j i a.
Proof.
 intros L B m v [M [R U]].
 exact (response _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ (S m) L ltac:(lia))
    (proj1 (held _ _ _ _ _ _ _ L B)) R).
Qed.
End StqFastTypeQBSource.
