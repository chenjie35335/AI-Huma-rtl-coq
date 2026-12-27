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

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchPipe HumaDutMatchExtract HumaDutStqWrite.

From Huma Require Import HumaDutNpcDeepSrcFlow HumaDutGprPermitTree HumaDutGprPermitPins
 HumaDutGprPermitEval HumaDutGprPositiveFields.
From Huma Require Import HumaDutPipelineBruBusyEnCode HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQIssue
 HumaDutGprOriginMatch HumaDutPipelineFault HumaDutStqFastTypeReplay.
Module PipelineBruBusyEnSent.
Import MatchPipe MatchDecodeBus MatchExtract NpcDeepSrcFlow.
Definition safe x a f:= x mod 128=103 -> f=0 -> a=1.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (slice st (single (NpcDeepSrcFlow.raw Src i)) 1) (slice st (Loc (queue_key i) 10) 1).
Proof.
 intros H I K F.
 pose proof (PipelineBruBusyEnCode.raw _ _ i H I) as D.
 unfold GprPermitEval.code,GprPositiveFields.fault,pick,t in D. cbn [offset Bus.key] in D.
 assert (Q:id (GprPermitTree.queue (GprPermitPins.port i))=queue_key i) by (do 8 (destruct i;[reflexivity|]);lia).
 rewrite Q in D.
 change (cut (word st (queue_key i)) 11 32 mod 128=103) in K.
 rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)) in K.
 change (cut (bitSlice (word st (queue_key i)) 11 (11+32)) 0 7=103) in K.
 rewrite (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in K.
 pose proof (D K F) as M. unfold slice,single,NpcDeepSrcFlow.raw. cbn [lo pin_id]. rewrite M;reflexivity.
Qed.
Lemma sent init env s j i:DutTrace.legal init env s j -> (i<8)%nat ->
 let z:=word (fst(s j)) (in_key i) in
 safe (GprOriginMatch.insn z) (wb Src (fst(s j)) i) (cut z 8 1).
Proof.
 intros P I z.
 exact (PipelineFault.sent (fun st l=>slice st (single (NpcDeepSrcFlow.raw Src l)) 1)
   (db Src) (rb Src) (wb Src) safe (fun X=>False_rect _ ltac:(discriminate X)) raw_ok
   (fun a b t k l=>latchD a b t k l Src)
   (fun a b t k l=>latchR a b t k l Src)
   (fun a b t k l=>dispatch a b t k l Src) init env s j i P I).
Qed.
End PipelineBruBusyEnSent.
