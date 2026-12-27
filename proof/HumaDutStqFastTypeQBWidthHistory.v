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
From Huma Require Import HumaDutEdge.
Import Bus.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutMatchPipeEdge HumaDutStq.

From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeAmoWrite
 HumaDutStqFastTypeAmoCause.

From Huma Require Import HumaDutStqFastTypeAmoEdge HumaDutStqFastTypeAmoCompact
 HumaDutStqFastTypeAmoIssue.

From Huma Require Import HumaDutStqFastTypeQBWidthGate.

From Huma Require Import HumaDutStqFastTypeQBWidthRow HumaDutStqStaStage HumaDutStq.
Module StqFastTypeQBWidthHistory.
Import StqFastTypeAmoSlots StqFastTypeAmoCause StqFastTypeAmoEdge StqFastTypeQBWidthRow.
Local Opaque current compact StqFastTypeAmoIssue.ports StqFastTypeAmoWrite.ports StqFastTypeAmoCompact.ports.
Definition wrote env (s:nat->IFF) j i t k :=
 retained env s t j i /\ (k<8)%nat /\ dispatched (fst (s (S t))) i k.
Lemma earlier env s j i t k : wrote env s j i t k ->
 (S t<j)%nat /\ MatchDecodeBus.powered (env (S t))=true.
Proof. intros [[A [B _]] _]. exact (conj A B). Qed.
Lemma back env s j i t k : wrote env s (S j) i t k ->
 (S t=j /\ update (fst (s j)) i=true) \/
 ((S t<j)%nat /\ MatchDecodeBus.powered (env j)=true /\ update (fst (s j)) i=false /\ wrote env s j i t k).
Proof.
 intros [[X [Y [U V]]] D].
 destruct (Nat.eq_dec (S t) j) as [Z|Z];[left;subst;auto|].
 right. destruct (V j ltac:(lia)) as [A B]. split;[lia|]. split;[exact A|]. split;[exact B|].
 split;[|exact D]. split;[lia|]. split;[exact Y|]. split;[exact U|]. intros;apply V;lia.
Qed.
Lemma row_history start env s j i a r :
 DutTrace.legal start env s j -> (0<j)%nat -> (i<64)%nat -> 0<=r<width a ->
 (data (fst (s j)) (current i) (probe a r) <->
 exists t k,wrote env s j i t k /\ data (fst (s (S t))) (compact k) (probe a r)).
Proof.
 induction j as [|j IH];intros L J I R;[lia|].
 rewrite (StqFastTypeQBWidthRow.edge _ _ _ _ _ _ _ L I R).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 assert (D:0<=probe a r<123) by (destruct a;unfold probe,base,width in *;lia).
 split.
 - intros [B A]. destruct j as [|j];[rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in B;discriminate|].
   destruct (update _ _) eqn:U.
   + apply (proj1 (StqFastTypeQBWidthGate.written _ _ H _ _ I D)) in A.
     destruct A as (k&K&X&V). exists j,k. split;[|exact V]. split;[|exact (conj K X)].
     split;[lia|]. split;[exact B|]. split;[exact U|intros;lia].
   + destruct (proj1 (IH P ltac:(lia) I R) A) as (t&k&[[X [Y [G F]]] C]&V).
     exists t,k. split;[|exact V]. split;[|exact C]. split;[lia|]. split;[exact Y|]. split;[exact G|].
     intros u T. destruct (Nat.eq_dec u (S j)) as [->|Z];[exact (conj B U)|apply F;lia].
 - intros (t&k&A&V). destruct (back _ _ _ _ _ _ A) as [[<- U]|[X [B [U W]]]].
   + rewrite U. destruct A as [[_ [B _]] C]. split;[exact B|].
     apply (proj2 (StqFastTypeQBWidthGate.written _ _ H _ _ I D)).
     exists k. exact (conj (proj1 C) (conj (proj2 C) V)).
   + rewrite U. split;[exact B|]. apply (proj2 (IH P ltac:(lia) I R)). exists t,k. exact (conj W V).
Qed.
Definition routed env s j p t k :=
 exists i,(i<64)%nat /\ route (fst (s j)) (StqFastTypeAmoIssue.ports (port p)) i /\ wrote env s j i t k.
Theorem origin start env s j p a r :
 DutTrace.legal start env s j -> (0<j)%nat -> StqStaStage.member_port p -> 0<=r<width a ->
 (Z.testbit (word (fst (s j)) (Stq.id (StqStaStage.uop p))) (probe a r)=true <->
 exists t k,routed env s j p t k /\ data (fst (s (S t))) (compact k) (probe a r)).
Proof.
 intros L J P R. destruct (index _ P) as [I E].
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. rewrite <- E.
 rewrite (StqFastTypeQBWidthGate.issue _ _ H (port p) (probe a r) I ltac:(destruct a;unfold probe,base,width in *;lia)).
 split.
 - intros (i&N&D&V). destruct (proj1 (row_history _ _ _ _ _ _ _ L J N R) V) as (t&k&W&B).
   exists t,k. split;[exists i;exact (conj N (conj D W))|exact B].
 - intros (t&k&[i [N [D W]]]&B). exists i. split;[exact N|]. split;[exact D|].
   apply (proj2 (row_history _ _ _ _ _ _ _ L J N R)). exists t,k. exact (conj W B).
Qed.
End StqFastTypeQBWidthHistory.
