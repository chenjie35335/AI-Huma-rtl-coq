From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import Bus LoadLogic.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutStqWrite.
From Huma Require Import HumaDutMatchDecode.

From Huma Require Import HumaDutMatchPipeEdge.

From Huma Require Import HumaDutGprOpFlow.
From Huma Require Import HumaDutPipelineField.
Module PipelineLastFlow.
Import MatchTree MatchExtract MatchPipe MatchDecodeBus.
Inductive part := Last.
Definition length (e:part):Z:=match e with Last=>1 end.
Definition dpos (e:part):Z:=match e with Last=>118 end.
Definition rpos (e:part):Z:=match e with Last=>114 end.
Definition raw (_:part) i:=queue_key i.
Definition dec (_:part) i:=dkey i+3.
Definition ren (_:part) i:=rkey i+3.
Definition off e i := high i-146+dpos e.
Definition feeds e i :=
 let a:=decode_stage i in let b:=rename_stage i in let w:=length e in
 seek bus (off e i) w=Some (output_key i,dpos e) /\
 seek (fresh a) (dpos e) w=Some (raw e i,0) /\ seek (stale a) (dpos e) w=Some (dec e i,0) /\
 seek (fresh b) (rpos e) w=Some (dec e i,0) /\ seek (stale b) (rpos e) w=Some (ren e i,0) /\
 d_ff i w (dec e i) (off e i) /\ MatchPipeEdge.r_ff w (ren e i) i (rpos e).
Lemma layout e i : (i<8)%nat -> feeds e i.
Proof. intro I. destruct e;do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition db e st i := slice st (single (dec e i)) (length e).
Definition rb e st i := slice st (single (ren e i)) (length e).
Definition wb e st i := cut (word st (in_key i)) (rpos e) (length e).
Lemma latchD start env s j i e :
  DutTrace.legal start env s (S j) -> (i<8)%nat ->
  let st:=fst (s j) in db e (fst (s (S j))) i =
    if powered (env j) then if take_decode st then slice st (single (raw e i)) (length e) else db e st i else 0.
Proof.
 intros L I. destruct (layout e i I) as (A&B&C&_&_&F&_).
 exact (PipelineField.decode _ _ _ _ _ (dpos e) (length e) (raw e i) (dec e i) L I
   ltac:(destruct e;cbn [dpos];lia) ltac:(destruct e;cbn [length];lia)
   ltac:(destruct e;cbn [dpos length];lia) A B C F).
Qed.
Lemma latchR start env s j i e :
  DutTrace.legal start env s (S j) -> (i<8)%nat ->
  rb e (fst (s (S j))) i = wb e (fst (s j)) i.
Proof.
  intros L I. destruct (DutEdge.at_edge _ _ _ _ L) as [v [G U]].
  destruct (layout e _ I) as (_&_&_&_&_&_&T).
  exact (MatchPipeEdge.capture _ _ _ _ _ _ _ _ _ _ _ _ G U T ltac:(lia)).
Qed.
Lemma dispatch start env s j i e :
  DutTrace.legal start env s j -> (i<8)%nat ->
  let st:=fst (s j) in wb e st i =
  if powered (env j) then if take_rename st then db e st i else rb e st i else 0.
Proof.
 intros L I. destruct (layout e i I) as (_&_&_&A&B&_).
 exact (PipelineField.rename _ _ _ _ _ (rpos e) (length e) (dec e i) (ren e i) L I
   ltac:(destruct e;cbn [rpos];lia) ltac:(destruct e;cbn [length];lia)
   ltac:(destruct e;cbn [rpos length];lia) A B).
Qed.
End PipelineLastFlow.
