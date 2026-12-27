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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchPipe HumaDutMatchExtract HumaDutMatchTree
 HumaDutMatchFtqLogic HumaDutStqWrite.
From Huma Require Import HumaDutMatchDecode.

From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay.

From Huma Require Import HumaDutPipelineField.
From Huma Require Import HumaDutPipelineReplay HumaDutWbRobRetained.
Module StqFastTypeQBDFlow.
Import MatchTree MatchExtract MatchPipe MatchDecodeBus.
Inductive part := Rd | Fp.
Definition length e := match e with Rd=>6 | Fp=>1 end.
Definition dpos e := match e with Rd=>128 | Fp=>10 end.
Definition source_addr i:=nth i [(ReadZero.L 135180 400 101);(ReadZero.L 137677 401 31);(ReadZero.L 140157 401 71);(ReadZero.L 142694 401 111);(ReadZero.L 145217 401 151);(ReadZero.L 147778 401 191);(ReadZero.L 150265 401 231);(ReadZero.L 152757 401 271)] (ReadZero.L 0 0 0).
Definition source_fp i:=nth i [(ReadZero.L 135194 506 168);(ReadZero.L 137690 506 192);(ReadZero.L 140180 506 216);(ReadZero.L 142707 506 240);(ReadZero.L 145251 506 264);(ReadZero.L 147791 507 16);(ReadZero.L 150291 507 40);(ReadZero.L 152776 507 64)] (ReadZero.L 0 0 0).

Definition raw e i := id ((match e with Rd=>source_addr | Fp=>source_fp end) i).
Definition dec e i := dkey i + match e with Rd=>17 | Fp=>19 end.
Definition off e i := high i-146+dpos e.
Definition feeds e i :=
 let a:=decode_stage i in let w:=length e in
 seek bus (off e i) w=Some (output_key i,dpos e) /\
 seek (fresh a) (dpos e) w=Some (raw e i,0) /\ seek (stale a) (dpos e) w=Some (dec e i,0) /\
 d_ff i w (dec e i) (off e i).
Lemma layout e i : (i<8)%nat -> feeds e i.
Proof. intro I. destruct e;do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.

Definition db e st i := slice st (single (dec e i)) (length e).
Lemma latchD start env s j i e :
  DutTrace.legal start env s (S j) -> (i<8)%nat ->
  let st:=fst (s j) in db e (fst (s (S j))) i =
    if powered (env j) then if take_decode st then slice st (single (raw e i)) (length e) else db e st i else 0.
Proof.
 intros L I. destruct (layout e i I) as (A&B&C&F).
 exact (PipelineField.decode _ _ _ _ _ (dpos e) (length e) (raw e i) (dec e i) L I
   ltac:(destruct e;cbn [dpos];lia) ltac:(destruct e;cbn [length];lia)
   ltac:(destruct e;cbn [dpos length];lia) A B C F).
Qed.

Lemma sampled start env s h i e r :
 DutTrace.legal start env s h -> (i<8)%nat -> MatchPipeEdge.decode_time env s h=Some r ->
 db e (fst(s h)) i=slice (fst(s r)) (single (raw e i)) (length e).
Proof.
 intros L I A. destruct h as [|h];[discriminate|].
 pose proof (PipelineReplay.first 0 start env s
   (fun k=>slice (fst (s k)) (single (raw e i)) (length e))
   (fun k=>db e (fst (s k)) i) (S h) L
   (fun k K=>latchD _ _ _ _ i e (WbRobRetained.prefix _ _ _ _ (S k) L K) I)
   h ltac:(lia)) as B.
 rewrite A in B. exact B.
Qed.
End StqFastTypeQBDFlow.
