From Stdlib Require Import Arith Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaRTLIL HumaCircuit.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
From Huma Require Import HumaDutTrace HumaDutFrame HumaDutMatchReplay HumaDutMatchDecodeBus HumaDutMatchPipeEdge HumaDutEdge.
Module PipelineReplay.
Import MatchReplay MatchDecodeBus MatchPipeEdge.
Section Field.
Context {A:Type}.
Variable empty:A.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Variables (payload decoded renamed:nat->A).
Variable j:nat.
Hypothesis L:DutTrace.legal init env s j.
Hypothesis D:forall k,(k<j)%nat -> decoded (S k)=
 if powered (env k) then if take_decode (fst(s k)) then payload k else decoded k else empty.
Hypothesis R:forall k,(k<=j)%nat -> renamed k=
 if powered (env k) then if take_rename (fst(s k)) then decoded k else renamed (Nat.pred k) else empty.
Definition at_time (t:option nat):=match t with Some k=>payload k|None=>empty end.
Lemma first k : (k<j)%nat -> decoded (S k)=at_time (decode_time env s (S k)).
Proof.
 induction k as [|k IH];intro K;rewrite (D _ K);cbn [decode_time].
 - rewrite (begin_reset _ _ _ _ L). reflexivity.
 - rewrite IH by lia.
   unfold at_cycle. destruct (powered (env (S k))),(take_decode (fst(s(S k))));reflexivity.
Qed.
Theorem both : renamed j=at_time (rename_time env s (S j)).
Proof.
 assert (V:forall k,(k<=j)%nat -> renamed k=at_time (rename_time env s (S k))).
 { induction k as [|k IH];intro K;rewrite (R _ K);cbn [rename_time].
   - rewrite (begin_reset _ _ _ _ L). reflexivity.
   - change (Nat.pred (S k)) with k. rewrite (first k K), (IH (Nat.le_trans _ _ _ (Nat.le_succ_diag_r k) K)).
     unfold at_cycle. destruct (powered (env (S k))),(take_rename (fst(s(S k))));reflexivity. }
 exact (V j (Nat.le_refl _)).
Qed.
End Field.
End PipelineReplay.
