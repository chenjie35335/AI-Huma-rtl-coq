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

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutArbBus HumaDutExLoadMux.

From Huma Require Import HumaDutExLoadAgSelect HumaDutPipelineL1Unique HumaDutReclaim.

From Huma Require Import HumaDutPipelineAgMask.
From Huma Require Import HumaDutPipelineAgSeen HumaDutPipelineAgPacket HumaDutExLoadAgUpdate
 HumaDutPipelineLoadPaAccept HumaDutPipelineLoadPaSource.
Module PipelineLoadPaForward.
Import PipelineAgMask PipelineAgSeen PipelineAgPacket PipelineL1Unique.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma grant k i q:(k<64)%nat -> (i<4)%nat -> 0<=q<=Z.of_nat k ->
 ExLoadAgSelect.win st (member i q)=true ->
 Z.testbit (match k with O=>ArbBus.val st (pack O)|S n=>word st (id (PipelineAgMask.source n)) end) (Z.of_nat i)=true.
Proof.
 induction k as [|k IH];intros K I Q W.
 - replace q with (Z.of_nat O) in W by lia. exact (eq_trans (hit_at d st i O H I K) W).
 - pose proof (gate k ltac:(lia)) as T.
   pose proof (merged _ _ _ _ _ _ _ H T (PipelineAgSeen.entry d st H k ltac:(lia)) (ArbBus.evaluate _ _ _ H (ok _ K))) as [_ R].
   rewrite (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ T) R),Z.mod_pow2_bits_low,Z.lor_spec by lia.
   apply orb_true_iff. destruct (Z.eq_dec q (Z.of_nat (S k))) as [->|].
   + right. rewrite (hit_at d st i (S k) H I K). exact W.
   + left. apply IH;try lia. exact W.
Qed.
Lemma from_hit q i:0<=q<64 -> (i<4)%nat -> ExLoadAgSelect.win st (member i q)=true ->
 ag st i /\ at_ag st i=q.
Proof.
 intros Q I W. split.
 - unfold ag,StqWrite.cut. apply Z.eqb_eq. rewrite Reclaim.extract by lia.
   exact (grant 63%nat i q ltac:(lia) I ltac:(lia) W).
 - destruct (PipelineAgPacket.selected d st q i H Q I W) as [[A P] _].
   rewrite (position_at st i I) in P. exact P.
Qed.
Lemma to_hit q i:(i<4)%nat -> ag st i -> at_ag st i=q -> ExLoadAgUpdate.accepted st q=true.
Proof.
 intros I G A. destruct (PipelineAgSeen.any d st H _ I G) as [u [B V]].
 pose proof (proj2 (from_hit _ _ B I V)) as T. rewrite <-A,T.
 exact (PipelineLoadPaAccept.accepted_lane d st H _ _ I B V).
Qed.
Lemma source_of q:0<=q<64 -> ExLoadAgUpdate.accepted st q=true ->
 exists i,(i<4)%nat /\ ag st i /\ at_ag st i=q /\ PipelineLoadPaAccept.va st q=PipelineLoadPaSource.value st i.
Proof.
 intros Q A. destruct (PipelineLoadPaAccept.stage _ _ _ H Q A) as (i&I&W&Z).
 destruct (from_hit _ _ Q I W) as [X Y]. exists i. tauto.
Qed.
End Run.
End PipelineLoadPaForward.
