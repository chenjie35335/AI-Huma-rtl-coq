From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutMatchPath.
From Huma Require Import HumaDutSqNextControl.
From Huma Require Import HumaDutStqUpdate.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqStaFields HumaDutStqDataIssue.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes.

From Huma Require Import HumaDutStqFastTypeQBPayloadFault HumaDutStqFastTypeQBPayloadValid
 HumaDutStqFastTypeQBPayloadReady.

Module StqFastTypeQBDelivered.

Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBPayloadRoutes
 StqFastTypeQBPayloadFault StqFastTypeQBPayloadValid StqFastTypeQBPayloadReady.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Definition intact env s j i a :=
 forall m v,last (response env s j i) a j m v ->
 forall t,(S m<t<j)%nat -> sta env s j i t=None.
Definition sourced env s j i a :=
 forall m v,last (response env s j i) a j m v ->
 available (fst (s (S m))) (qid s j i) 21=true \/ sta env s j i (S m)<>None.
Lemma kept start env s j i a b m v :
 DutTrace.legal start env s j -> span env s j i a b -> last (response env s j i) a j m v ->
 intact env s j i a ->
 let q:=qid s j i in
 physical (fst (s j)) q=true /\
 (available (fst (s j)) q 21=true <->
  available (fst (s (S m))) q 21=true \/ sta env s j i (S m)<>None).
Proof.
 intros L B Last K q. specialize (K m v Last). destruct Last as [M [R H]].
 pose proof (proj1 (held _ _ _ _ _ _ _ L B)) as Q. change (0<=q<64) in Q.
 assert (A:forall t,(S m<t<=j)%nat -> physical (fst (s t)) q=true /\
 (available (fst (s t)) q 21=true <->
  available (fst (s (S m))) q 21=true \/ sta env s j i (S m)<>None)).
 { intros t. induction t as [|t IH];intros X;[lia|].
   pose proof (MatchPath.earlier _ _ _ _ (S t) L (proj2 X)) as U.
   pose proof (DutEdge.previous _ _ _ _ U) as O.
   rewrite (proj2 (StqFastTypeQBPayloadFault.step _ _ _ _ _ U Q)),
      (proj1 (StqFastTypeQBPayloadValid.step _ _ _ _ _ U Q)).
   unfold done,more.
   assert (F:SqNextControl.fresh (fst (s t)) q=false) by exact (unchanged _ _ _ _ _ _ B t ltac:(lia)).
   rewrite F,(receipt _ _ _ _ _ O Q),(sta_route _ _ _ _ _ O Q).
   change (present (response env s j i t) || (negb (present (sta env s j i t)) && physical (fst (s t)) q)=true /\
     (available (fst (s t)) q 21 || present (sta env s j i t)=true <->
     available (fst (s (S m))) q 21=true \/ sta env s j i (S m)<>None)).
   destruct (Nat.eq_dec t (S m)) as [->|Z].
   - rewrite R. split;[reflexivity|]. rewrite orb_true_iff. destruct (sta env s j i (S m));cbn [present];intuition congruence.
   - rewrite (K t ltac:(lia)),(H t ltac:(lia)),orb_false_r. exact (IH ltac:(lia)). }
 exact (A j ltac:(lia)).
Qed.
Lemma guarded start env s j i a b :
 DutTrace.legal start env s j -> span env s j i a b ->
 physical (fst (s j)) (qid s j i)=true -> intact env s j i a.
Proof.
 intros L B P m v [M [R D]] t T.
 destruct (sta env s j i t) as [p|] eqn:E;[|reflexivity].
 destruct (history (sta env s j i) a j ltac:(exists t,p;split;[lia|exact E])) as (k&z&Z).
 destruct (latest_response _ _ _ _ _ _ _ _ _ L B Z P) as (r&w&X&A&_).
 destruct Z as [U [_ V]].
 assert (t<=S k)%nat by (destruct (le_lt_dec t (S k));[lia|rewrite V in E by lia;discriminate]).
 rewrite D in A by lia;discriminate.
Qed.
End StqFastTypeQBDelivered.
