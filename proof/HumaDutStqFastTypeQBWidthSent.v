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
From Huma Require Import HumaDutReadZero HumaDutEdge.
Import Bus ReadZero.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchPipe
 HumaDutMatchExtract HumaDutStqWrite.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeGate HumaDutStqFastTypeEval HumaDutStqFastTypeFault.

From Huma Require Import HumaDutStqFastTypeQIssue HumaDutStqFastTypeQOrigin.

From Huma Require Import HumaDutStqFastTypeReplay HumaDutStqFastTypeQBWidthFlow HumaDutStqFastTypeQBWidthDecode HumaDutStqFastTypeQBWidthVector.
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
From Huma Require Import HumaDutPipelineFault.
Module StqFastTypeQBWidthSent.
Import StqFastTypeGate StqFastTypeQBWidthFlow MatchPipe MatchDecodeBus MatchExtract.
Module Fault := StqFastTypeFault.
Definition safe x v f := x mod 128=35 -> f=0 -> v=LoadHistory.funct3 x.
Definition obey z := safe (GprOriginMatch.insn z) (cut z 97 3) (cut z 8 1).
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (slice st (single (raw i)) 3) (slice st (Loc (queue_key i) 10) 1).
Proof.
 intros H I. destruct (StqFastTypeQBWidthDecode.wiring _ I) as [Q [P _]].
 pose proof (StqFastTypeQBWidthDecode.raw_value _ _ _ H I) as Y.
 unfold StqFastTypeQBWidthVector.plain,code,StqFastTypeEval.accepts,pick,t in Y. cbn [offset Bus.key] in Y. rewrite Q,P in Y.
 unfold safe. change (cut (word st (queue_key i)) 11 32 mod 2^7=35 -> cut (word st (queue_key i)) 10 1=0 ->
    cut (word st (raw i)) 0 3=cut (bitSlice (word st (queue_key i)) 11 (11+32)) 12 3).
 rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)).
 change (cut (bitSlice (word st (queue_key i)) 11 (11+32)) 0 7 =35 -> cut (word st (queue_key i)) 10 1=0 ->
    cut (word st (raw i)) 0 3=cut (bitSlice (word st (queue_key i)) 11 (11+32)) 12 3).
 rewrite (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),
   (nested _ 11 32 12 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 intros X B. exact (Y X (proj2 (Z.eqb_eq _ _) B)).
Qed.
Lemma zero : safe 0 0 0.
Proof. intros H;discriminate. Qed.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 obey (word (fst (s j)) (in_key i)).
Proof.
 exact (PipelineFault.sent (fun st l=>slice st (single (raw l)) 3)
   db rb wb safe zero raw_ok latchD latchR dispatch start env s j i).
Qed.

Theorem accepted start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 StqFastTypeQOrigin.kind (fst (s (S j))) i=6 ->
 let z:=word (fst (s j)) (in_key i) in
 cut z 97 3=LoadHistory.funct3 (GprOriginMatch.insn z).
Proof.
 intros L I K z. rewrite (StqFastTypeQIssue.rename _ _ _ _ _ L I) in K.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (StqFastTypeReplay.sent _ _ _ _ _ P I)) as X.
 rewrite K,Z.eqb_refl in X. destruct (andb_prop _ _ (eq_sym X)) as [A B].
 exact (sent _ _ _ _ _ P I (proj1 (Z.eqb_eq _ _) A) (proj1 (Z.eqb_eq _ _) B)).
Qed.
End StqFastTypeQBWidthSent.
