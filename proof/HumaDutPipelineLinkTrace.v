From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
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

From Huma Require Import HumaDutGprOpFlow HumaDutGprLastNormal HumaDutStqFastTypeTree
 HumaDutStqFastTypePins.

From Huma Require Import HumaDutPipelineFault.
From Huma Require Import HumaDutPipelineImmediateRaw HumaDutPipelineImmediateFlag.
Module PipelineLinkTrace.
Import MatchPipe MatchDecodeBus MatchExtract GprOpFlow.
Definition jumps x:=x mod 128=103 \/ x mod 128=111.
Definition control x e:=match e with
 |Kind=>PipelineImmediateRaw.category (x mod 128)
 |Fn7=>bitSlice x 25 32
 |SrcPC|SrcImm=>1
 |_=>0 end.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 let x:=fst (fst (queued st i)) in
 jumps x -> slice st (Loc (queue_key i) 10) 1=0 ->
 (forall e,slice st (single (raw e i)) (length e)=control x e).
Proof.
 intros H I x Op V.
 destruct (GprLastNormal.ids _ I) as [Q P].
 set (r:=StqFastTypePins.port i) in *. set (q:=StqFastTypeTree.queue r) in *.
 assert (L:x=StqWrite.cut (word st (id q)) 11 32) by (rewrite Q;reflexivity).
 assert (A:x mod 128=code st q).
 { rewrite L. change (cut (word st (id q)) 11 32 mod 2^7=code st q).
   rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)).
   exact (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
 unfold jumps in Op. rewrite A in Op.
 change (cut (word st (queue_key i)) 10 1=0) in V. rewrite <- Q in V.
 destruct (PipelineImmediateRaw.decode_fields _ _ i H I (or_intror Op) (proj2 (Z.eqb_eq _ _) V)) as (Ty & Y & B & Pc & W & Top & Fn).
 pose proof (proj2 (PhysicalGuard.field _ _ _ _ (PipelineImmediateFlag.immediate _ _ H i I (or_intror Op) B))) as Imm.
 assert (D7:bitSlice x 25 32=pick st 7 (t q 43 36)) by (rewrite L;exact (nested _ 11 32 25 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
 fold r q in Top. rewrite <-D7 in Top.
 cbv zeta in Pc,Fn.
 fold r q in Ty,Pc,Fn. rewrite P in Ty.
 intros e. change (StqWrite.cut (word st (raw e i)) 0 (length e)=control x e).
 rewrite StqWrite.cut_zero by (destruct e;cbn [length];lia).
 assert (R:word st (raw e i)=control x e).
 { destruct e;[unfold control;now rewrite A| | |exact W| |exact Top].
   - etransitivity;[exact Pc|]. change (Z.b2z (PipelineImmediateRaw.use_pc (code st q))=1). destruct Op as [->| ->];reflexivity.
   - unfold word. cbn [raw]. rewrite Imm. reflexivity.
   - etransitivity;[exact Fn|]. change ((if code st q=?19 then pick st 3 (t q 43 23) else 0)=0). destruct Op as [->| ->];reflexivity. }
 rewrite R. destruct e;cbn [control length];try reflexivity.
 - rewrite A. destruct Op as [->| ->];reflexivity.
 - exact (Z.mod_small _ _ (bitSlice_bounds 25 32 x)).
Qed.
Lemma none:~jumps 0.
Proof. intros [H|H];discriminate. Qed.
Lemma sent start env s j i e : DutTrace.legal start env s j -> (i<8)%nat ->
 let z:=word (fst (s j)) (in_key i) in let x:=GprOriginMatch.insn z in
 jumps x -> cut z 8 1=0 -> cut z (rpos e) (length e)=control x e.
Proof.
 refine (PipelineFault.sent (fun st l=>slice st (single (raw e l)) (length e))
   (db e) (rb e) (wb e) (fun x v f=>jumps x -> f=0 -> v=control x e)
   (fun K=>False_rect _ (none K)) (fun d st l H I K F=>raw_ok d st l H I K F e)
   (fun a b t k l=>latchD a b t k l e)
   (fun a b t k l=>latchR a b t k l e)
   (fun a b t k l=>dispatch a b t k l e) start env s j i).
Qed.
End PipelineLinkTrace.
