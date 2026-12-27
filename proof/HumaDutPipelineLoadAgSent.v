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
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchPipe HumaDutMatchExtract HumaDutStqWrite.
From Huma Require Import HumaDutGprOriginMatch.

From Huma Require Import HumaDutGprPermitEval.

Import GprPermitEval.

From Huma Require Import HumaDutGprLastNormal HumaDutStqFastTypeTree HumaDutStqFastTypePins.

From Huma Require Import HumaDutPipelineFault.
From Huma Require Import HumaDutCsrPathFlow HumaDutNpcNextIndirect.

From Huma Require Import HumaDutGprOpPins HumaDutPipelineLoadAgRaw HumaDutLoadHistory.
Module PipelineLoadAgSent.
Import MatchPipe MatchDecodeBus MatchExtract CsrPathFlow.
Definition supported x:=x mod 128=3.
Definition imm x:=NpcNextIndirect.immediate x mod 2^32.
Lemma empty: ~supported 0. Proof. discriminate. Qed.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 let x:=fst (fst (queued st i)) in
 supported x -> slice st (Loc (queue_key i) 10) 1=0 ->
 slice st (single (raw Fn3 i)) 3=LoadHistory.funct3 x /\
 slice st (single (raw Imm i)) 32=imm x.
Proof.
 intros H I x Op V.
 destruct (GprLastNormal.ids _ I) as [Q P].
 set (r:=StqFastTypePins.port i) in *. set (q:=StqFastTypeTree.queue r) in *.
 assert (L:x=StqWrite.cut (word st (id q)) 11 32) by (rewrite Q;reflexivity).
 assert (A:x mod 128=code st q).
 { rewrite L. change (cut (word st (id q)) 11 32 mod 2^7=code st q).
   rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)).
   exact (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }

 unfold supported in Op. rewrite A in Op.
 assert (D:LoadHistory.funct3 x=pick st 3 (t q 43 23)).
 { rewrite L. exact (nested _ 11 32 12 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
 change (cut (word st (queue_key i)) 10 1=0) in V. rewrite <- Q in V.
 destruct (PipelineLoadAgRaw.fields _ _ _ H I Op (proj2 (Z.eqb_eq _ _) V)) as [Y F].
 fold r q in F. split.
 - change (StqWrite.cut (word st (id (GprOpPins.f3 (GprOpPins.pin i)))) 0 3=LoadHistory.funct3 x).
   rewrite StqWrite.cut_zero,F,<-D by lia. exact (Z.mod_small _ _ (bitSlice_bounds 12 15 x)).
 - change (StqWrite.cut (word st (CsrPathFlow.raw CsrPathFlow.Imm i)) 0 32=imm x).
   rewrite StqWrite.cut_zero by lia. unfold imm. rewrite L. apply (f_equal (fun z=>z mod 2^32)) in Y. exact Y.
Qed.
Lemma value start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 let z:=word (fst (s j)) (in_key i) in let x:=GprOriginMatch.insn z in
 supported x -> cut z 8 1=0 -> cut z 58 32=imm x.
Proof.
 refine (PipelineFault.sent (fun st l=>slice st (single (raw Imm l)) 32)
   (db Imm) (rb Imm) (wb Imm) (fun x v f=>supported x -> f=0 -> v=imm x)
   (fun K=>False_rect _ (empty K)) (fun d st l H I K F=>proj2 (raw_ok d st l H I K F))
   (fun a b t k l=>latchD a b t k l Imm)
   (fun a b t k l=>latchR a b t k l Imm)
   (fun a b t k l=>dispatch a b t k l Imm) start env s j i).
Qed.
Lemma f3 start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 let z:=word (fst (s j)) (in_key i) in let x:=GprOriginMatch.insn z in
 supported x -> cut z 8 1=0 -> cut z 97 3=LoadHistory.funct3 x.
Proof.
 refine (PipelineFault.sent (fun st l=>slice st (single (raw Fn3 l)) 3)
   (db Fn3) (rb Fn3) (wb Fn3) (fun x v f=>supported x -> f=0 -> v=LoadHistory.funct3 x)
   (fun K=>False_rect _ (empty K)) (fun d st l H I K F=>proj1 (raw_ok d st l H I K F))
   (fun a b t k l=>latchD a b t k l Fn3)
   (fun a b t k l=>latchR a b t k l Fn3)
   (fun a b t k l=>dispatch a b t k l Fn3) start env s j i).
Qed.
End PipelineLoadAgSent.
