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

From Huma Require Import HumaDutGprOpFlow HumaDutGprLastImmRaw HumaDutGprLastNormal
 HumaDutStqFastTypeTree HumaDutStqFastTypePins.

From Huma Require Import HumaDutPipelineFault.
From Huma Require Import HumaDutPipelineProductRaw HumaDutPipelineProductVector.
Module PipelineProductTrace.
Import MatchPipe MatchDecodeBus MatchExtract GprOpFlow.
Definition mode x:=bitSlice x 14 15=?1.
Definition code_of x:=if mode x then 15 else 14.
Definition arithmetic x:=x mod 128=51 /\ bitSlice x 25 32=1.
Definition intended x e:=match e with Kind=>PipelineProductVector.kind (mode x)|Fn3=>bitSlice x 12 15|Fn7=>bitSlice x 25 32|_=>0 end.
Lemma reg_ok d st i : observed d st -> (i<8)%nat ->
 let x:=fst (fst (queued st i)) in
 (x mod 128=51 /\ bitSlice x 25 32=1) -> slice st (Loc (queue_key i) 10) 1=0 ->
 (forall e,slice st (single (raw e i)) (length e)=intended x e).
Proof.
 intros H I x Op V.
 destruct (GprLastNormal.ids _ I) as [Q P].
 set (r:=StqFastTypePins.port i) in *. set (q:=StqFastTypeTree.queue r) in *.
 assert (L:x=StqWrite.cut (word st (id q)) 11 32) by (rewrite Q;reflexivity).
 assert (A:x mod 128=code st q).
 { rewrite L. change (cut (word st (id q)) 11 32 mod 2^7=code st q).
   rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)).
   exact (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
 destruct Op as [Op N]. rewrite A in Op.
 assert (D:bitSlice x 12 15=pick st 3 (t q 43 23)).
 { rewrite L. exact (nested _ 11 32 12 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
 change (cut (word st (queue_key i)) 10 1=0) in V. rewrite <- Q in V.
 assert (D7:bitSlice x 25 32=pick st 7 (t q 43 36)) by (rewrite L;exact (nested _ 11 32 25 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
 assert (B:pick st 1 (t q 43 25)=Z.b2z (mode x)).
 { assert (D1:bitSlice x 14 15=pick st 1 (t q 43 25)) by (rewrite L;exact (nested _ 11 32 14 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
   unfold mode. rewrite <- D1. destruct (bool1 _ (bitSlice_bounds 14 15 x)) as [b E]. rewrite E. destruct b;reflexivity. }
 destruct (PipelineProductRaw.fields _ _ H (mode x) _ I Op (eq_trans (eq_sym D7) N) B (proj2 (Z.eqb_eq _ _) V)) as (Ty & Pc & W & Fn & Top).
 pose proof (proj2 (PhysicalGuard.field _ _ _ _ (GprLastImmRaw.imm _ _ H _ I Op))) as Imm.
 fold r q in Top. rewrite <-D7 in Top.
 fold r q in Ty,Fn. rewrite <- D in Fn. rewrite P in Ty.
 - intros e. change (StqWrite.cut (word st (raw e i)) 0 (length e)=intended x e).
   rewrite StqWrite.cut_zero by (destruct e;cbn [length];lia).
   assert (R:word st (raw e i)=intended x e).
   { destruct e;[exact Ty|exact Pc| |exact W|exact Fn|exact Top].
     unfold word. cbn [raw]. now rewrite Imm. }
   rewrite R. destruct e;cbn [intended length];try reflexivity.
   + destruct (mode x);reflexivity.
   + exact (Z.mod_small _ _ (bitSlice_bounds 12 15 x)).
   + exact (Z.mod_small _ _ (bitSlice_bounds 25 32 x)).
Qed.
Lemma none : ~arithmetic 0.
Proof. intros [X _];discriminate. Qed.
Lemma sent start env s j i e : DutTrace.legal start env s j -> (i<8)%nat ->
 let z:=word (fst (s j)) (in_key i) in let x:=GprOriginMatch.insn z in
 arithmetic x -> cut z 8 1=0 -> cut z (rpos e) (length e)=intended x e.
Proof.
 refine (PipelineFault.sent (fun st l=>slice st (single (raw e l)) (length e))
   (db e) (rb e) (wb e) (fun x v f=>arithmetic x -> f=0 -> v=intended x e)
   (fun K=>False_rect _ (none K)) (fun d st l H I K F=>reg_ok d st l H I K F e)
   (fun a b t k l=>latchD a b t k l e)
   (fun a b t k l=>latchR a b t k l e)
   (fun a b t k l=>dispatch a b t k l e) start env s j i).
Qed.
End PipelineProductTrace.
