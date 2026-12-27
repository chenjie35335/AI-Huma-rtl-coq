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

From Huma Require Import HumaDutPipelineWriteVolume.
Import PipelineWriteVolume.

From Huma Require Import HumaDutPipelineWriteRun.

Import PipelineWriteRun.

Module PipelineWriteBlocks.
Lemma streak s b n d k:(d*k<=n /\ n<d+tally s b n)%nat ->
 exists j,(b<=j /\ j+k<=b+n)%nat /\ span s j k.
Proof.
 revert b n. induction d as [|d IH];intros b n [D T].
 - unfold tally in T. pose proof (filter_length (fun j=>high (fst(s j))) (seq b n)) as W.
   rewrite seq_length in W. lia.
 - rewrite Nat.mul_succ_l in D. destruct (ordered s b k) as [A|A].
   + exists b. split;[lia|exact (full s b k A)].
   + replace n with (k+(n-k))%nat in T by lia. rewrite (divide s b k (n-k)) in T.
     destruct (IH (b+k)%nat (n-k)%nat ltac:(lia)) as (j&B&Y). exists j. split;[lia|exact Y].
Qed.
Definition shared (s:nat->IFF) u a i:=filter (fun j=>Nat.eqb i 17 && flag (fst(s j)) 177400) (seq u (a+5-u)).
Definition expense s u a i:=(i-13+2*List.length (shared s u a i))%nat.
Lemma charge s u a i:(14<=i /\ u<=a)%nat ->
 (exists xs,NoDup xs /\ (a+18<=u+i+List.length xs)%nat /\
 forall j,In j xs -> (u<j<a+5)%nat /\ occupied s j i) ->
 (a+4-u<expense s u a i+tally s (S u) (a+4-u))%nat.
Proof.
 intros T (xs&D&R&Y).
 assert (U:incl xs (filter (fun j=>high (fst(s j))) (seq (S u) (a+4-u)) ++
   shared s u a i ++ map S (shared s u a i))).
 { intros j J. destruct (Y j J) as [B [(l&Z&_&A&V&_)|[E [A|A]]]].
   - apply in_or_app. left. apply filter_In. split;[apply in_seq;lia|unfold high;rewrite A,V;reflexivity].
   - apply in_or_app. right. apply in_or_app. left. apply filter_In.
     split;[apply in_seq;lia|rewrite E,A;reflexivity].
   - apply in_or_app. right. apply in_or_app. right. apply in_map_iff.
     exists (Nat.pred j). split;[lia|]. apply filter_In.
     split;[apply in_seq;lia|rewrite E,A;reflexivity]. }
 pose proof (NoDup_incl_length D U) as W. rewrite !length_app,length_map in W.
 unfold expense,tally. lia.
Qed.
End PipelineWriteBlocks.
