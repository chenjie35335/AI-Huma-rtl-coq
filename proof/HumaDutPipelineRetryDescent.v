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
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import ReadZero LoadLogic.

From Huma Require Import HumaDutPipelineWriteValid.
Import PipelineWriteValid.
From Huma Require Import HumaDutPipelineRetryPins.
From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryPins PipelineRetryEntry.
From Huma Require Import HumaDutPipelineRetryLatch HumaDutPipelineWriteHistory HumaDutWbRobRetained.
Import WbRobRetained PipelineRetryLatch PipelineWriteHistory.
From Huma Require Import HumaDutPipelineRetryCause HumaDutPipelineRetryPrior.
From Huma Require Import HumaDutPipelineRetryLower.
Module PipelineRetryDescent.
Import PipelineRetryLower.
Definition incoming st aft i:=fresh st i=true /\ pending aft i=true.
Definition refill st aft i:=ready_key st i /\ flag st (id (hazard (lane i)))=true /\ issue aft i=true.
Definition boundary st aft i:=incoming st aft i \/ refill st aft i.
Inductive evidence (s:nat->IFF):nat->nat->nat->nat->Prop:=
| direct j i:boundary (fst(s j)) (fst(s(S j))) i -> evidence s (S j) i j i
| stalled j i:incoming (fst(s j)) (fst(s(S j))) i ->
 flag (fst(s(S j))) (id (blocked (lane i)))=true ->
 waiting (fst(s(S(S j)))) i=true -> evidence s (S(S j)) i j i
| earlier j i n t l:ready_key (fst(s j)) i -> loses (fst(s j)) i n -> issue (fst(s(S j))) i=true ->
 evidence s j (other i n) t l -> evidence s (S j) i t l.
Lemma waiting_due init env s j i:DutTrace.legal init env s (S(S j)) -> (14<=i<18)%nat ->
 fresh (fst(s(S j))) i=false -> waiting (fst(s(S(S j)))) i=true ->
 incoming (fst(s j)) (fst(s(S j))) i /\ flag (fst(s(S j))) (id (blocked (lane i)))=true.
Proof.
 intros L I B W.
 assert (X:pending (fst(s(S j))) i=true).
 { destruct (pending (fst(s(S j))) i) eqn:E;[reflexivity|].
   pose proof (PipelineRetryPrior.absent _ _ _ _ _ L I B E) as T. unfold pending in T. rewrite W in T. discriminate T. }
 assert (G:flag (fst(s(S j))) (id (blocked (lane i)))=true).
 { destruct (flag (fst(s(S j))) (id (blocked (lane i)))) eqn:Q;[reflexivity|].
   rewrite (ready _ _ _ _ _ L I Q B) in W. discriminate W. }
 split;[|exact G]. split;[|exact X].
 destruct (fresh (fst(s j)) i) eqn:F;[reflexivity|].
 pose proof (PipelineRetryPrior.blocked_by_new _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I X F) as K.
 unfold no_block in K. congruence.
Qed.
Theorem descend init env s j i:DutTrace.legal init env s j -> (14<=i<18)%nat ->
 (i<=j+12)%nat -> pending (fst(s j)) i=true -> exists t l,evidence s j i t l.
Proof.
 revert i. induction j as [|j IH];[lia|]. intros i L I J W.
 destruct (fresh (fst(s j)) i) eqn:F.
 - exists j,i. apply direct. left. exact (conj F W).
 - destruct (waiting (fst(s(S j))) i) eqn:D.
   + destruct j as [|j];[lia|]. destruct (waiting_due _ _ _ _ _ L I F D) as [X Y].
     exists j,i. exact (stalled s j i X Y D).
   + unfold pending in W. rewrite D in W. cbn [orb] in W.
     destruct (conflict _ _ _ _ _ L I W) as [R G].
     pose proof (DutEdge.previous _ _ _ _ L) as P.
     destruct (Frame.at_edge _ _ _ _ P) as [d H].
     destruct (cause _ _ H _ I F R G) as [X [Y|[n Y]]].
     * exists j,i. apply direct. right. exact (conj X (conj Y W)).
     * pose proof (proj1 (proj2 Y)) as E.
       pose proof (actual _ _ H (other i n) ltac:(lia) (proj2 (proj2 (proj2 (proj2 Y))))) as V.
       destruct (IH (other i n) P ltac:(lia) ltac:(lia) V) as [t [l A]].
       exists t,l. exact (earlier s j i n t l X Y W A).
Qed.
Lemma witness s j i t l:evidence s j i t l -> (14<=i<18)%nat ->
 (14<=l<=i /\ t<j /\ j+l<=t+i+2)%nat /\ boundary (fst(s t)) (fst(s(S t))) l.
Proof.
 intro E. induction E;intro I.
 - split;[lia|assumption].
 - split;[lia|left;assumption].
 - pose proof (proj1 (proj2 H0)) as K. destruct (IHE ltac:(lia)) as [A B]. split;[lia|exact B].
Qed.
Theorem trail_loss init env s j k i q a:DutTrace.legal init env s j -> (14<=i<18)%nat ->
 trail s i q k j -> (k<=a /\ a+i<j+12)%nat ->
 exists t l, (a<=t<a+i-12 /\ 14<=l<=i)%nat /\ boundary (fst(s t)) (fst(s(S t))) l.
Proof.
 intros L I (_&_&W) A. set (p:=(a+i-12)%nat).
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (PipelineRetryCause.occupancy _ _ H i q I (W p ltac:(lia))) as V.
 destruct (descend _ _ _ _ i P I ltac:(lia) V) as [t [l E]].
 destruct (witness _ _ _ _ _ E I) as [X Y]. exists t,l. split;[lia|exact Y].
Qed.
End PipelineRetryDescent.
