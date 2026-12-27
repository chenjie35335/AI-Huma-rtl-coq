From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutPipelineWriteVolume HumaDutPipelineFillView.
Import PipelineWriteVolume PipelineFillView.

Module PipelineWriteRun.
Definition high st:=flag st 185496 && flag st 177699.
Definition tally (s:nat->IFF) a n := List.length (filter (fun j=>high (fst(s j))) (seq a n)).
Definition span (s:nat->IFF) a n:=forall j,(a<=j<a+n)%nat -> held (fst(s j)).
Lemma effort s u i:cost s u i -> (i<17)%nat -> (20<=i+tally s (S u) 6)%nat.
Proof.
 intros (xs&D&H&V) I.
 assert (Y:(List.length xs<=tally s (S u) 6)%nat).
 { apply NoDup_incl_length;[exact D|]. intros j J. destruct (V j J) as (T&[(l&O&_&A&B&_)|[O _]]);[|lia].
   apply filter_In. split;[apply in_seq;lia|]. unfold high. rewrite A,B. reflexivity. }
 lia.
Qed.
Lemma divide s a m n:tally s a (m+n)=(tally s a m+tally s (a+m) n)%nat.
Proof. unfold tally. now rewrite seq_app,filter_app,length_app. Qed.
Lemma full s a n:(n<=tally s a n)%nat -> span s a n.
Proof.
 intro T. assert (X:incl (seq a n) (filter (fun j=>high (fst(s j))) (seq a n))).
 { apply NoDup_length_incl;[apply NoDup_filter,seq_NoDup|rewrite seq_length;exact T|].
   intros j J;exact (proj1 (proj1 (filter_In _ _ _) J)). }
 intros j J. specialize (X j (proj2 (in_seq _ _ _) J)). apply filter_In in X as [_ Y]. exact (andb_prop _ _ Y).
Qed.
Lemma ordered s a n:(n<=tally s a n)%nat \/ (tally s a n<n)%nat.
Proof. lia. Qed.
Lemma uninterrupted s u i:cost s u i -> (14<=i<17)%nat ->
 exists a n,(S u<=a /\ a+n<=u+7 /\ (i=14 -> n=6) /\ (i=15 -> n=3) /\ (i=16 -> n=2))%nat /\ span s a n.
Proof.
 intros C I. pose proof (effort _ _ _ C (proj2 I)) as H.
 destruct (Nat.eq_dec i 14) as [J|J].
 { exists (S u),6%nat. split;[lia|apply full;lia]. }
 destruct (Nat.eq_dec i 15) as [K|K].
 { change (20<=i+tally s (S u) (3+3))%nat in H. rewrite (divide s (S u) 3 3) in H.
   destruct (ordered s (S u) 3) as [M|M].
   - exists (S u),3%nat. split;[lia|apply full;lia].
   - exists (S u+3)%nat,3%nat. split;[lia|apply full;lia]. }
 change (20<=i+tally s (S u) (2+(2+2)))%nat in H. rewrite (divide s (S u) 2 (2+2)),(divide s (S u+2)%nat 2 2) in H.
 destruct (ordered s (S u) 2) as [M|M].
 { exists (S u),2%nat. split;[lia|apply full;lia]. }
 destruct (ordered s (S u+2)%nat 2) as [T|T].
 - exists (S u+2)%nat,2%nat. split;[lia|apply full;lia].
 - exists (S u+2+2)%nat,2%nat. split;[lia|apply full;lia].
Qed.
End PipelineWriteRun.
