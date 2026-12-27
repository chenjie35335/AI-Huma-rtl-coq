From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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

From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWbRobMask.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutGprPermitEval.
From Huma Require Import HumaDutGprPermitPins.
Import GprPermitTree GprPermitFast GprPermitEval.

From Huma Require Import HumaDutGprPositivePins.

From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutCsrPathIqOperandImmBits HumaDutCsrPathIqOperandVec HumaDutStqFastTypePins HumaDutStqFastTypeTree.
Module CsrPathIqOperandImmOp.
Import GprPositivePins GprPositiveOp.
Definition supported o:=o=19 \/ o=23 \/ o=55.
Definition live o:=(o=?19)||(o=?55).
Definition direct_at i o:=nth (if o=?19 then 0%nat else 2%nat) (direct (port i)) (L 0 0 0).
Local Opaque GprPermitFast.drives_b.
Lemma controls i : (i<8)%nat ->
 let x:=GprPermitPins.port i in
 drives_b (WbRobMask.cache ps) (direct_at i 19) 1 (test (queue x) 19)=true /\
 drives_b (WbRobMask.cache ps) (direct_at i 55) 1 (test (queue x) 55)=true.
Proof.
 intros I. pose proof (proj1 (GprPositivePins.wires _ I)) as R. unfold route in R. cbv zeta in R. rewrite !andb_true_iff in R.
 destruct R as [[[[[[[[[[[A _] _] _] _] _] _] _] _] _] _] _].
 unfold direct_at. destruct (direct (GprPositivePins.port i)) as [|a l];[discriminate|].
 cbn [codes simple] in A. apply andb_prop in A as [A B]. apply andb_prop in A as [C _]. split;[exact C|].
 destruct l as [|b l];[discriminate|]. cbn [simple] in B. apply andb_prop in B as [_ D].
 destruct l as [|c l];[discriminate|]. cbn [simple] in D. apply andb_prop in D as [E _]. exact (proj1 (andb_prop _ _ E)).
Qed.
Lemma checked i o : (i<8)%nat -> o=19 \/ o=55 ->
 let x:=GprPermitPins.port i in let r:=direct_at i o in
 drives_b (WbRobMask.cache ps) r 1 (test (queue x) o)=true /\
 CsrPathIqOperandVec.enabled 15 (bits x) (id r)=true /\
 (o=55 -> CsrPathIqOperandVec.enabled 9 (bits x) (id r)=true).
Proof.
 intros I O. pose proof (controls _ I) as [C D]. split;[destruct O as [->| ->];assumption|].
 clear C D. destruct O as [->| ->];do 8 (destruct i;[vm_compute;split;[reflexivity|intros X;try discriminate;reflexivity]|]);lia.
Qed.
Lemma links i:(i<8)%nat -> let x:=GprPermitPins.port i in let y:=StqFastTypePins.port i in
 queue x=StqFastTypeTree.queue y /\ root (bits x)=StqFastTypeTree.root (StqFastTypeTree.bits y).
Proof. intro I. do 8 (destruct i;[split;reflexivity|]);lia. Qed.
Lemma request d st i : observed d st -> (i<8)%nat ->
 let x:=GprPermitPins.port i in let o:=code st (queue x) in
 supported o ->
 Z.testbit (word st (id (root (bits x)))) 15=live o /\ Z.testbit (word st (id (root (bits x)))) 14=false.
Proof.
 intros H I x o J.
 destruct (GprPermitPins.each _ I) as (Q&_&_&Tree&_). fold x in Q,Tree.
 assert (F:forall z,14<=z<=15 -> CsrPathIqOperandImmBits.blank o z (StqFastTypeTree.bits (StqFastTypePins.port i))=true ->
   Z.testbit (word st (id (root (bits x)))) z=false).
 { intros z Zb K. destruct (links _ I) as [X Y]. fold x in X,Y.
   unfold o in K. rewrite X in K. rewrite Y.
   destruct (StqFastTypePins.each _ I) as (V&T&_).
   destruct (CsrPathIqOperandImmBits.vector _ _ H _ V z Zb _ T K) as (v&P&R).
   now rewrite (MatchFtqBus.same _ _ _ _ _ P). }
 pose proof (CsrPathIqOperandImmBits.pins _ I) as E. rewrite !andb_true_iff in E. destruct E as [[[E1 E2] E3] E4].
 split.
 - destruct (Z.eq_dec o 23) as [Z0|Z0].
   + rewrite Z0. exact (F 15 ltac:(lia) ltac:(rewrite Z0;exact E1)).
   + assert (D:o=19 \/ o=55) by (unfold supported in J;lia).
     destruct (checked _ _ I D) as (C&W&_).
     pose proof (opcode _ _ H _ Q _ _ C ltac:(lia)) as R. fold o in R. rewrite Z.eqb_refl in R.
     replace (live o) with true by (destruct D as [->| ->];reflexivity).
     exact (CsrPathIqOperandVec.set 15 ltac:(lia) _ _ H _ _ _ Tree W R).
 - apply F;[lia|]. destruct J as [->|[->| ->]];assumption.
Qed.
End CsrPathIqOperandImmOp.
