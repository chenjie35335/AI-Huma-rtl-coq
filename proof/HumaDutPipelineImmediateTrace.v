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

From Huma Require Import HumaDutStqFastTypeFault.
From Huma Require Import HumaDutUpper.

From Huma Require Import HumaDutGprOpFlow HumaDutGprOpRaw HumaDutGprLastImmRaw HumaDutGprLastNormal
 HumaDutStqFastTypeTree HumaDutStqFastTypePins.

From Huma Require Import HumaDutPipelineFault.
From Huma Require Import HumaDutPipelineImmediateDecode HumaDutPipelineImmediateRaw HumaDutPipelineImmediateFlag
 HumaDutCsrPathFlow HumaDutUpper HumaDutNpcNextIndirect.
Module PipelineImmediateTrace.
Import MatchPipe MatchDecodeBus MatchExtract GprOpFlow.
Module Fault := StqFastTypeFault.
Definition supported x:=PipelineImmediateDecode.legal (x mod 128).
Definition arithmetic x:=supported x \/ (x mod 128=51 /\ bitSlice x 25 32<>1).
Definition imm_bit x:=negb (x mod 128=?51).
Definition fn x:=if (x mod 128=?51)||(x mod 128=?19) then bitSlice x 12 15 else 0.
Lemma bound x:0<=fn x<2^3. Proof. unfold fn. destruct ((x mod 128=?51)||(x mod 128=?19));[exact (bitSlice_bounds 12 15 x)|lia]. Qed.
Definition encoding x := PipelineImmediateDecode.legal (x mod 128) /\
 (x mod 128=19 -> bitSlice x 12 15=0).
Definition pc x:= x mod 128=?23.
Definition imm x:=(if x mod 128=?19 then NpcNextIndirect.immediate x else Upper.uimm x) mod 2^32.
Definition intended x e:=match e with Kind=>3|Fn3=>fn x|Fn7=>bitSlice x 25 32|SrcImm=>Z.b2z (imm_bit x)|SrcPC=>Z.b2z (pc x)|_=>0 end.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 let x:=fst (fst (queued st i)) in
 supported x -> slice st (Loc (queue_key i) 10) 1=0 ->
 (forall e,slice st (single (raw e i)) (length e)=intended x e) /\
 slice st (single (CsrPathFlow.raw CsrPathFlow.Imm i)) 32=imm x.
Proof.
 intros H I x Op V.
 destruct (GprLastNormal.ids _ I) as [Q P].
 set (r:=StqFastTypePins.port i) in *. set (q:=StqFastTypeTree.queue r) in *.
 assert (L:x=StqWrite.cut (word st (id q)) 11 32) by (rewrite Q;reflexivity).
 assert (A:x mod 128=code st q).
 { rewrite L. change (cut (word st (id q)) 11 32 mod 2^7=code st q).
   rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)).
   exact (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
 unfold supported in Op. rewrite A in Op. assert (N:(code st q=?51)=false) by (apply Z.eqb_neq;destruct Op as [B|[B|B]];lia).
 assert (D:bitSlice x 12 15=pick st 3 (t q 43 23)).
 { rewrite L. exact (nested _ 11 32 12 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
 change (cut (word st (queue_key i)) 10 1=0) in V. rewrite <- Q in V.
 destruct (PipelineImmediateRaw.fields _ _ _ H I Op (proj2 (Z.eqb_eq _ _) V)) as (Ty & Y & B & Pc & W & Top & Fn).
 pose proof (proj2 (PhysicalGuard.field _ _ _ _ (PipelineImmediateFlag.imm _ _ H _ I Op B))) as Imm.
 assert (D7:bitSlice x 25 32=pick st 7 (t q 43 36)) by (rewrite L;exact (nested _ 11 32 25 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
 fold r q in Top. rewrite <-D7 in Top.
 fold r q in Ty,Y,Pc,Fn. rewrite <- D in Fn. rewrite P in Ty. split.
 - intros e. change (StqWrite.cut (word st (raw e i)) 0 (length e)=intended x e).
   rewrite StqWrite.cut_zero by (destruct e;cbn [length];lia).
   assert (R:word st (raw e i)=intended x e).
   { destruct e;[exact Ty| | |exact W| |exact Top].
     - unfold intended,pc. rewrite A. exact Pc.
     - unfold word. cbn [raw]. unfold intended,imm_bit. now rewrite Imm,A,N.
     - unfold intended,fn. rewrite A,N. exact Fn. }
   rewrite R. destruct e;cbn [intended length];try reflexivity.
   + destruct (pc x);reflexivity.
   + destruct (imm_bit x);reflexivity.
   + exact (Z.mod_small _ _ (bound x)).
   + exact (Z.mod_small _ _ (bitSlice_bounds 25 32 x)).
 - change (StqWrite.cut (word st (CsrPathFlow.raw CsrPathFlow.Imm i)) 0 32=imm x).
   rewrite StqWrite.cut_zero by lia. unfold imm. rewrite A,L. apply (f_equal (fun z=>z mod 2^32)) in Y. exact Y.
Qed.
Lemma empty : ~supported 0.
Proof. intros [A|[A|A]];discriminate. Qed.
Lemma reg_ok d st i : observed d st -> (i<8)%nat ->
 let x:=fst (fst (queued st i)) in
 (x mod 128=51 /\ bitSlice x 25 32<>1) -> slice st (Loc (queue_key i) 10) 1=0 ->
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
 destruct (GprOpRaw.fields _ _ H _ I Op ltac:(exact (fun E=>N (eq_trans D7 E))) (proj2 (Z.eqb_eq _ _) V)) as (Ty & Pc & W & Fn & Top).
 pose proof (proj2 (PhysicalGuard.field _ _ _ _ (GprLastImmRaw.imm _ _ H _ I Op))) as Imm.
 fold r q in Top. rewrite <-D7 in Top.
 fold r q in Ty,Fn. rewrite <- D in Fn. rewrite P in Ty.
 - intros e. change (StqWrite.cut (word st (raw e i)) 0 (length e)=intended x e).
   rewrite StqWrite.cut_zero by (destruct e;cbn [length];lia).
   assert (R:word st (raw e i)=intended x e).
   { destruct e;[exact Ty| | |exact W| |exact Top].
     - unfold intended,pc. rewrite A,Op. exact Pc.
     - unfold word. cbn [raw]. unfold intended,imm_bit. now rewrite Imm,A,Op.
     - unfold intended,fn. rewrite A,Op. exact Fn. }
   rewrite R. destruct e;cbn [intended length];try reflexivity.
   + destruct (pc x);reflexivity.
   + destruct (imm_bit x);reflexivity.
   + exact (Z.mod_small _ _ (bound x)).
   + exact (Z.mod_small _ _ (bitSlice_bounds 25 32 x)).
Qed.
Lemma none : ~arithmetic 0.
Proof. intros [X|[X _]];[exact (empty X)|discriminate]. Qed.
Lemma sent start env s j i e : DutTrace.legal start env s j -> (i<8)%nat ->
 let z:=word (fst (s j)) (in_key i) in let x:=GprOriginMatch.insn z in
 arithmetic x -> cut z 8 1=0 -> cut z (rpos e) (length e)=intended x e.
Proof.
 refine (PipelineFault.sent (fun st l=>slice st (single (raw e l)) (length e))
   (db e) (rb e) (wb e) (fun x v f=>arithmetic x -> f=0 -> v=intended x e)
   (fun K=>False_rect _ (none K)) (fun d st l H I K F=>match K with or_introl B=>proj1 (raw_ok d st l H I B F) e|or_intror B=>reg_ok d st l H I B F e end)
   (fun a b t k l=>latchD a b t k l e)
   (fun a b t k l=>latchR a b t k l e)
   (fun a b t k l=>dispatch a b t k l e) start env s j i).
Qed.
Import CsrPathFlow.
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
End PipelineImmediateTrace.
