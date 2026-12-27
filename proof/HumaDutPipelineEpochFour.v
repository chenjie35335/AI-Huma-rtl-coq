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

From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutPipelineWriteStampSource.
Import PipelineWriteStampSource.

From Huma Require Import HumaDutPipelineEpochPattern.
Import PipelineEpochPattern.

From Huma Require Import HumaDutPipelineEpochRemote.
Import PipelineEpochRemote.
Module PipelineEpochFour.
Definition slot k y:=(k+5+5*y+2)%nat.
Definition count_ok env s q j k i:=exists ys ps,NoDup ys /\ NoDup (i::ps) /\
 (List.length ys+List.length ps=7 /\ 4<=List.length ys)%nat /\
 (forall y,In y ys -> (y<7 /\ slot k y<j)%nat /\ local_ s q (slot k y)) /\
 (forall p,In p ps -> exists y,(y<7)%nat /\ earlier env s q k i (slot k y) p).
Theorem four init env s j q k i :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 (14<=i<18 /\ k+43<=S j)%nat -> tracked s q j i k -> schedule env s q k 1 ->
 count_ok env s q j k i.
Proof.
 intros L N Q T Tr W.
 assert (F:forall n,(n<=7)%nat -> exists ys ps,NoDup ys /\ NoDup ps /\
 (List.length ys+List.length ps=n)%nat /\
 (forall y,In y ys -> (y<n /\ slot k y<j)%nat /\ local_ s q (slot k y)) /\
 (forall p,In p ps -> exists y,(y<n)%nat /\ earlier env s q k i (slot k y) p)).
 { induction n as [|n IH];intros U.
   - exists [],[]. repeat split;try constructor;intros;contradiction.
   - destruct (IH ltac:(lia)) as (ys&ps&H&G&Y&A&B).
     destruct (W n ltac:(lia)) as [_ [V E]].
     destruct (step init env s j q k i (slot k n) L N Q (proj1 T) Tr
        ltac:(unfold slot;lia) V (E ltac:(lia))) as [M|[p D]].
     + exists (n::ys),ps. split.
       * constructor;[intro J;pose proof (A n J);lia|exact H].
       * split;[exact G|]. split;[cbn [List.length];lia|]. split.
         -- intros y [<-|X];[split;[unfold slot;lia|exact M]|].
            destruct (A _ X) as [R Z]. split;[lia|exact Z].
         -- intros p P. destruct (B _ P) as (y&J&Z). exists y. split;[lia|exact Z].
     + exists ys,(p::ps). split;[exact H|]. split.
       * constructor;[|exact G]. intro J. destruct (B _ J) as (y&R&Z).
         exact (distinct init env s j q k i (slot k y) (slot k n) p L Q ltac:(unfold slot;lia) Z D).
       * split;[cbn [List.length];lia|]. split.
         -- intros y X. destruct (A _ X) as [R Z]. split;[lia|exact Z].
         -- intros z [<-|P];[exists n;split;[lia|exact D]|].
            destruct (B _ P) as (y&J&Z). exists y. split;[lia|exact Z]. }
 destruct (F 7%nat ltac:(lia)) as (ys&ps&H&G&Y&A&B).
 assert (D:NoDup (i::ps)).
 { constructor;[|exact G]. intro J. destruct (B _ J) as (y&_&[_ X]&_). exact (X eq_refl). }
 assert (I:incl (i::ps) (seq 14 4)).
 { intros p P. apply in_seq. destruct P as [<-|P];[lia|].
   destruct (B _ P) as (y&_&[R _]&_). lia. }
 pose proof (NoDup_incl_length D I) as U. rewrite seq_length in U. cbn [List.length] in U.
 exists ys,ps. split;[exact H|]. split;[exact D|]. split;[lia|auto].
Qed.
End PipelineEpochFour.
