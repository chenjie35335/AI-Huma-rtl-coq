From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutReadTree.
Import NpcFault.
From Huma Require Import HumaDutLdStep.
From Huma Require Import HumaDutPipelineBranchFault HumaDutPipelineBranch HumaDutSeqTotal
 HumaDutNpcNextStep HumaDutNpcNextMux HumaDutNpcDeepVector HumaDutNpcNextImm.
Module PipelineBranchChoice.
Import PipelineBranchFault.
Definition taken a b x:=decision a b false false x.
Definition dest a x p:=
 if 103 =? LoadHistory.key x then NpcNextMux.even ((a + NpcNextImm.immediate x) mod 2^32)
 else (NpcNextImm.immediate x + p) mod 2^32.
Definition successor a b x p:=if taken a b x then dest a x p else (p+4) mod 2^32.
Lemma low x:LoadHistory.key x mod 128=x mod 128.
Proof.
 rewrite SeqFetch.key_low. unfold LoadHistory.opcode.
 rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. reflexivity.
Qed.
Lemma selected a b x r t:
 decision a b r t x=taken a b x && negb (if 103=?LoadHistory.key x then t else r).
Proof.
 unfold taken,decision. rewrite <-SeqFetch.key_low. generalize (LoadHistory.key x). intro k.
 destruct (Z.eqb_spec 103 k) as [<-|D];[reflexivity|].
 repeat match goal with |- context [if ?c then _ else _] => destruct c end;
 now rewrite ?andb_true_r.
Qed.
Lemma operands a b c d x:
 (x mod 128<>111 -> a=c) -> (x mod 128=99 -> b=d) ->
 taken a b x=taken c d x.
Proof.
 intros A B. unfold taken,decision.
 pose proof (low x) as K.
 destruct (Z.eq_dec (x mod 128) 99) as [H|H].
 - now rewrite (A ltac:(lia)),(B H).
 - assert (No:forall n,n mod 128=99 -> (n=?LoadHistory.key x)=false).
   { intros n W. apply Z.eqb_neq. congruence. }
   rewrite (No 28771 eq_refl),(No 24675 eq_refl),(No 20579 eq_refl),(No 16483 eq_refl),(No 4195 eq_refl),(No 99 eq_refl). reflexivity.
Qed.
Lemma special x:PipelineBranch.supported x ->
 (0x30200073=?x)=false /\ (0x10200073=?x)=false.
Proof.
 intros [H _]. unfold NpcDeepVector.legal in H. rewrite !Z.eqb_neq. split;intros <-;vm_compute in H;intuition discriminate.
Qed.
Lemma redirect st x:PipelineBranch.supported x ->
 SeqTotal.redirect st x=taken (SeqCompare.a st) (SeqCompare.b st) x.
Proof.
 intro B. destruct (special _ B) as [M S].
 unfold SeqTotal.redirect,taken,decision. rewrite M,S,!andb_true_r. reflexivity.
Qed.
Lemma next st x p a b:PipelineBranch.supported x ->
 word st 21386=NpcNextImm.immediate x ->
 (x mod 128<>111 -> SeqCompare.a st=a) -> (x mod 128=99 -> SeqCompare.b st=b) ->
 (if SeqTotal.redirect st x then NpcNextStep.target st x p else (p+4) mod 2^32)=successor a b x p.
Proof.
 intros B R A D. destruct (special _ B) as [M S].
 unfold successor,dest,NpcNextStep.target. rewrite (redirect _ _ B),(operands _ _ _ _ _ A D),M,S,R.
 destruct (103=?LoadHistory.key x) eqn:J;[|reflexivity].
 apply Z.eqb_eq in J. pose proof (low x) as K. rewrite <-J in K. change (103=x mod 128) in K. assert (U:x mod 128<>111) by lia. now rewrite (A U).
Qed.
End PipelineBranchChoice.
