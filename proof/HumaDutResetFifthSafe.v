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
From Huma Require Import HumaDutResetPathRows HumaDutResetPathTrace HumaDutResetFifth
 HumaDutResetReplies HumaDutRobDoneCapacity HumaDutResetWindow.
Local Open Scope Z_scope.
Module ResetFifthSafe.
Import Bus LoadLogic ReadZero ArbKill ArbSources ArbIssue ArbResults.
Lemma silence start env s j : DutTrace.legal start env s (S (S (S j))) ->
 DutTrace.signal (env j) reset_n_id 1 0 -> forall a,results (fst (s (S (S j)))) a=[].
Proof.
 intros L R a.
 destruct (RobCapacity.reset_value _ _ _ _ (DutEdge.previous _ _ _ _ (DutEdge.previous _ _ _ _ L))) as [[] V].
 2:exact (ResetReplies.silence _ _ _ _ L V a).
 destruct (ResetPathTrace.quiet _ _ _ _ L R V) as [F T].
 refine (ResetReplies.quiet _ a requests _ used ArbExec.routes).
 apply Forall_forall. intros r J. pose proof (in_map ResetReplies.source requests _ J) as K.
 change (In (ResetReplies.source r) ResetPathRows.targets) in K.
 pose proof (proj1 (forallb_forall _ _) T _ K) as X.
 unfold flag. rewrite (F _ X). reflexivity.
Qed.
Section Replay.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let k:=S (S (S (S j))).
Hypotheses (L:DutTrace.legal start env s k) (R:DutTrace.signal (env j) reset_n_id 1 0).
Theorem age : Safety.at_port (fst (s k)) 112.
Proof.
 apply (proj2 (StateNextAge.on_trace _ _ _ _ L)). intros _ t E _ _ _.
 unfold k in E. assert (t=S j) as -> by lia. unfold StateNextAge.collision. cbv zeta.
 intros (r & n & z & _ & _ & _ & _ & _ & _ & I & _).
 rewrite (silence _ _ _ _ (DutEdge.previous _ _ _ _ L) R) in I. exact I.
Qed.
Theorem safe : DutTrace.safe (fst (s k)).
Proof. exact (proj2 (ResetFifth.remaining _ _ _ _ L R) age). Qed.
End Replay.
Theorem window start env s j k : DutTrace.legal start env s k ->
 DutTrace.signal (env j) reset_n_id 1 0 -> (j<=k<=j+4)%nat -> DutTrace.safe (fst (s k)).
Proof.
 intros L R B. destruct (le_dec k (j+2)) as [K|K].
 - exact (proj2 (proj2 (ResetWindow.window _ _ _ j _ L R ltac:(lia)))).
 - assert (k=S (S (S j)) \/ k=S (S (S (S j)))) as [->| ->] by lia.
   + exact (ResetReplies.safe _ _ _ _ L R).
   + exact (safe _ _ _ _ L R).
Qed.
End ResetFifthSafe.
