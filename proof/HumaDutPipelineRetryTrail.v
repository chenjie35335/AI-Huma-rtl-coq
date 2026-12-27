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
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryEntry.
From Huma Require Import HumaDutPipelineRetry HumaDutPipelineWriteHistory
 HumaDutPipelineWriteOverlap HumaDutWbRobRetained.
Import WbRobRetained PipelineWriteHistory.
From Huma Require Import HumaDutPipelineRetryCause HumaDutPipelineRetryPrior.
Module PipelineRetryTrail.
Definition boundary st i:=flag st 185496=true \/ exists l,(14<=l<=i)%nat /\ fresh st l=true.
Definition pressure (s:nat->IFF) i a b:=exists t,(a<=t<b)%nat /\ boundary (fst(s t)) i.
Lemma demand st i l:~boundary st i -> (14<=l<=i)%nat -> fresh st l=false.
Proof.
 intros T B. destruct (fresh st l) eqn:F;[exfalso;apply T;right;exists l;auto|reflexivity].
Qed.
Lemma drained init env s h i a:
 DutTrace.legal init env s h -> (14<=i<18)%nat -> (a+5<=h)%nat ->
 (~pressure s i a (a+5)) -> pending (fst(s(a+5)%nat)) i=false.
Proof.
 intros L I B Q.
 assert (Y:forall t,(a<=t<a+5)%nat -> ~boundary (fst(s t)) i) by (intros t T E;apply Q;exists t;auto).
 enough (J:forall u,(u<=4)%nat -> forall l,(14<=l<14+u /\ l<=i)%nat ->
    pending (fst(s(S(a+u)))) l=false).
 { replace (a+5)%nat with (S(a+4)) by lia. apply J;lia. }
 intro u. induction u as [|u IH];[lia|]. intros V l K. rewrite Nat.add_succ_r.
 pose proof (prefix _ _ _ _ (S(S(a+u))) L ltac:(lia)) as R.
 pose proof (Y (S(a+u)) ltac:(lia)) as N.
 pose proof (demand _ _ l N ltac:(lia)) as E.
 destruct (pending (fst(s(S(a+u)))) l) eqn:P.
 - assert (F:flag (fst(s(S(a+u)))) 185496=false).
   { destruct (flag (fst(s(S(a+u)))) 185496) eqn:A;[exfalso;apply N;left;exact A|reflexivity]. }
   pose proof (PipelineRetryPrior.blocked_by_new _ _ _ _ l (DutEdge.previous _ _ _ _ R)
     ltac:(lia) P (demand _ _ l (Y (a+u)%nat ltac:(lia)) ltac:(lia))) as C.
   exact (PipelineRetry.first_clears _ _ _ _ l R ltac:(lia) F C E P (fun t T=>IH ltac:(lia) t ltac:(lia))).
 - exact (PipelineRetryPrior.absent _ _ _ _ l R ltac:(lia) E P).
Qed.
Theorem required init env s j i q k a:
 DutTrace.legal init env s j -> (14<=i<18)%nat -> trail s i q k j ->
 (k<=a /\ a+5<j)%nat -> pressure s i a (a+5).
Proof.
 intros L I (_&_&W) T. destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (a+5)%nat L ltac:(lia))) as [d H].
 pose proof (PipelineRetryCause.occupancy _ _ H i q I (W (a+5)%nat ltac:(lia))) as V.
 assert (M:forall u, ((a+u)<=a+5)%nat -> pressure s i a (a+u) \/ ~pressure s i a (a+u)).
 { intro u. induction u as [|u IH].
   - right. intros [p [B _]]. lia.
   - intro U. destruct (IH ltac:(lia)) as [[p [B Z0]]|Q];[left;exists p;split;[lia|assumption]|].
     assert (A:forall st,boundary st i \/ ~boundary st i).
     { intro st. destruct (flag st 185496) eqn:F;[left;left;assumption|].
       destruct (existsb (fresh st) (seq 14 (i-13))) eqn:D.
       - apply existsb_exists in D as [p [In E]]. apply in_seq in In. left;right;exists p;split;[lia|exact E].
       - right. intros [X|[p [B E]]];[congruence|].
         apply Bool.diff_false_true. rewrite <- D. apply existsb_exists. exists p. split;[apply in_seq;lia|exact E]. }
     destruct (A (fst(s(a+u)%nat))) as [E|E].
     + left;exists (a+u)%nat;split;[lia|exact E].
     + right. intros [p [B X]]. destruct (Nat.eq_dec p (a+u)%nat) as [->|Z0];[contradiction|].
       apply Q;exists p;split;[lia|assumption]. }
 destruct (M 5%nat ltac:(lia)) as [E|E];[exact E|].
 pose proof (drained _ _ _ _ i a L I ltac:(lia) E) as X. congruence.
Qed.
Theorem collision init env s j q:DutTrace.legal init env s j ->
 PipelineWriteOverlap.pending s q j -> exists k p i l,
 (14<=i<18 /\ 14<=l<18 /\ i<>l /\ k<p)%nat /\
 trail s i q k j /\ trail s l q p j /\
 forall a,(k<=a /\ a+5<j)%nat -> pressure s i a (a+5).
Proof.
 intros L (k&p&i&l&T&_&_&A&B). exists k,p,i,l. split;[exact T|].
 split;[exact A|]. split;[exact B|]. exact (fun a=>required _ _ _ _ _ _ _ a L (proj1 T) A).
Qed.
End PipelineRetryTrail.
