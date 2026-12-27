From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus HumaDutLoadCore HumaDutReadZero HumaDutEdge HumaDutSafety
 HumaDutArbKill HumaDutArbSources HumaDutArbIssue HumaDutArbExec HumaDutArbResults
 HumaDutResetZero HumaDutResetRows HumaDutResetEval HumaDutResetPropagate HumaDutStateNextAge HumaDutResetFourth.
Local Open Scope Z_scope.
Module ResetReplies.
Import Bus LoadLogic ReadZero ArbKill ArbSources ArbIssue ArbResults.
Definition source r:=id (valid_in r).
Lemma idle st : ResetEval.valid st ResetRows.final ->
 Forall (fun r => flag st (source r)=false) requests.
Proof.
 intro F. apply Forall_forall. intros r J.
 pose proof (in_map source requests _ J) as K.
 change (In (source r) ResetRows.targets) in K.
 pose proof (proj1 (forallb_forall _ _) ResetRows.done _ K) as X.
 unfold flag. rewrite (F _ X). reflexivity.
Qed.
Lemma quiet st a xs : Forall (fun r=>flag st (source r)=false) xs ->
 forall ys rs,outputs_of st a (List.combine ys xs) rs=[].
Proof.
 intro V. induction V as [|x xs H T IH];intros [|y ys] [|r rs];try reflexivity.
 cbn [List.combine outputs_of]. unfold hit,keep. cbn [snd]. unfold source in H.
 rewrite H,andb_false_r. cbn [andb]. rewrite andb_false_r. exact (IH ys rs).
Qed.
Lemma silence start env s j : DutTrace.legal start env s (S (S j)) ->
 DutTrace.signal (env j) reset_n_id 1 0 -> forall a, results (fst (s (S j))) a=[].
Proof.
 intros L R a. exact (quiet _ a _ (idle _ (ResetPropagate.requests _ _ _ _ L R)) used ArbExec.routes).
Qed.
Section Replay.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let k:=S (S (S j)).
Hypotheses (L:DutTrace.legal start env s k) (R:DutTrace.signal (env j) reset_n_id 1 0).
Theorem age : Safety.at_port (fst (s k)) 112.
Proof.
 apply (proj2 (StateNextAge.on_trace _ _ _ _ L)). intros _ t E _ _ _.
 unfold k in E. injection E as ->. unfold StateNextAge.collision. cbv zeta.
 intros (r & n & z & _ & _ & _ & _ & _ & _ & I & _).
 rewrite (silence _ _ _ _ (DutEdge.previous _ _ _ _ L) R) in I. exact I.
Qed.
Theorem safe : DutTrace.safe (fst (s k)).
Proof. exact (proj2 (ResetFourth.remaining _ _ _ _ L R) age). Qed.
End Replay.
End ResetReplies.
