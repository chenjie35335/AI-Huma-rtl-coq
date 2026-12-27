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
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay.
From Huma Require Import HumaDutStqFastTypeFault.
From Huma Require Import HumaDutStqFastTypeAluVector.
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.

From Huma Require Import HumaDutCsrPathIqOperandImmRaw HumaDutCsrPathIqOperandFlow HumaDutNpcDeepSrcFlow HumaDutGprPermitTree
 HumaDutGprPermitPins HumaDutGprPermitEval HumaDutGprPositiveFields HumaDutCsrPathIqOperandMask HumaDutStqFastTypeAlu.
From Huma Require Import HumaDutCsrPathIqOperandImmOp.
Module CsrPathIqOperandImmSent.
Import CsrPathIqOperandImmOp.
Import MatchPipe MatchDecodeBus MatchExtract.
Module Fault := StqFastTypeFault.
Module A:=NpcDeepSrcFlow.
Module B:=CsrPathIqOperandFlow.
Definition safe x a b f:= supported (x mod 128) -> f=0 -> a=Z.b2z (live (x mod 128)) /\ b=0.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (slice st (single (A.raw A.Src i)) 1) (slice st (single (B.raw B.Src i)) 1) (slice st (Loc (queue_key i) 10) 1).
Proof.
 intros H I K F.
 pose proof (CsrPathIqOperandImmRaw.raw _ _ i H I) as D.
 unfold GprPermitEval.code,GprPositiveFields.fault,pick,t in D. cbn [offset Bus.key] in D.
 assert (Q:id (GprPermitTree.queue (GprPermitPins.port i))=queue_key i) by (do 8 (destruct i;[reflexivity|]);lia).
 rewrite Q in D.
 change (supported (cut (word st (queue_key i)) 11 32 mod 128)) in K.
 rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)) in K.
 change (supported (cut (bitSlice (word st (queue_key i)) 11 (11+32)) 0 7)) in K.
 rewrite (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in K.
 destruct (D K F) as [M N]. unfold slice,single,A.raw,B.raw. cbn [lo pin_id]. rewrite M,N.
 change (cut (Z.b2z (live (cut (word st (queue_key i)) 11 7))) 0 1=Z.b2z (live (cut (word st (queue_key i)) 11 32 mod 128)) /\ 0=0).
 rewrite <- (StqWrite.cut_zero (cut _ 11 32) 7 ltac:(lia)). change (cut (Z.b2z (live (cut (word st (queue_key i)) 11 7))) 0 1=Z.b2z (live (cut (bitSlice (word st (queue_key i)) 11 (11+32)) 0 7)) /\ 0=0). rewrite (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). destruct (live _);split;reflexivity.
Qed.
Lemma zero:safe 0 0 0 0. Proof. intros [H|[H|H]];discriminate. Qed.
Lemma decoded_ok start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 safe (fst (fst (decoded (fst (s (S j))) i))) (A.db A.Src (fst (s (S j))) i) (B.db B.Src (fst (s (S j))) i) (Fault.db (fst (s (S j))) i).
Proof.
 intros L I. cbv zeta. pipeline_stage j L k Prev take_decode.

   rewrite (A.latchD _ _ _ _ _ A.Src L I),(B.latchD _ _ _ _ _ B.Src L I),(Fault.latchD _ _ _ _ _ L I);
   match goal with |- safe _ ?v ?w ?f => match type of L with DutTrace.legal _ _ _ ?n => change (safe (fst (fst (decoded (MatchReplay.at_cycle s n) i))) v w f) end end;
   rewrite (MatchPipeEdge.decode _ _ _ _ _ L I);unfold MatchReplay.at_cycle.
 pipeline_cases Prev j Hold zero.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (raw_ok _ _ _ H I).
 - exact (Hold eq_refl).
Qed.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 let z:=word (fst(s j)) (in_key i) in safe (GprOriginMatch.insn z) (cut z 107 1) (cut z 106 1) (cut z 8 1).
Proof.
 intros L I. change (safe (fst (fst (MatchLatch.packet (word (fst (s j)) (in_key i))))) (A.wb A.Src (fst (s j)) i) (B.wb B.Src (fst (s j)) i) (Fault.wb (fst (s j)) i)). pipeline_stage j L k Prev take_rename.
   rewrite (input_rename _ _ _ _ _ L I),(A.dispatch _ _ _ _ _ A.Src L I),(B.dispatch _ _ _ _ _ B.Src L I),(Fault.dispatch _ _ _ _ _ L I).
 pipeline_cases Prev j Hold zero.
 - exact (decoded_ok _ _ _ _ _ L I).
 - specialize (Hold eq_refl).
   rewrite (A.latchR _ _ _ _ _ A.Src L I),(B.latchR _ _ _ _ _ B.Src L I),(Fault.latchR _ _ _ _ _ L I).
   match goal with |- safe _ ?v ?w ?f => change (safe (fst (fst (renamed (MatchReplay.at_cycle s (S j)) i))) v w f) end.
   rewrite (MatchPipeEdge.rename _ _ _ _ _ L I). exact Hold.
Qed.
Lemma both start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 let z:=word (fst(s j)) (in_key i) in supported (GprOriginMatch.insn z mod 128) -> cut z 8 1=0 ->
 CsrPathIqOperandMask.decoded z=(Z.b2z (live (GprOriginMatch.insn z mod 128)),0).
Proof.
 intros L I z K F. destruct (sent _ _ _ _ _ L I K F) as [X Y]. fold z in X,Y.
 pose proof (proj1 (StqFastTypeAlu.sent _ _ _ _ _ L I (or_intror K))) as T.
 change (StqFastTypeAluVector.allowed (cut z 109 5)=true) in T.
 unfold CsrPathIqOperandMask.decoded. rewrite X,Y.
 unfold StqFastTypeAluVector.allowed in T. rewrite !orb_true_iff,!Z.eqb_eq in T.
 destruct K as [K|[K|K]];rewrite K;destruct T as [[[[->| ->]| ->]| ->]| ->];reflexivity.
Qed.
End CsrPathIqOperandImmSent.
