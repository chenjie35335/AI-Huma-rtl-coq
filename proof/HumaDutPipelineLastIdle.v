From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutContLast HumaDutContNextGate HumaDutNpcRob HumaDutRobDoneSpan
 HumaDutRobDoneOccupancy HumaDutEdgeRetire HumaDutLoadCore HumaDutBus HumaDutMatchPath
 HumaDutStqFastTypeQNoA HumaDutMatchDecodeBus HumaDutNpcDeepJointRedirect.
Module PipelineLastIdle.
Import LoadLogic Bus.
Lemma empty d st : observed d st -> ContLast.idle st 8 ->
 flag st 89879=false /\ RobOccupancy.used st=0.
Proof.
 intros H I. specialize (I O ltac:(lia)). unfold ContGate.active in I.
 split.
 - destruct (flag st 89879) eqn:F;[|reflexivity]. apply Z.eqb_eq in F.
   unfold EdgeRetire.rob_valid in I. rewrite (NpcRob.flush_mask d st H ltac:(lia)) in I. discriminate.
 - apply Z.eqb_neq in I. rewrite (proj2 (RobSpan.spec _ _ H) O) in I.
   unfold RobOccupancy.used. lia.
Qed.
Lemma interval init env s j t i : DutTrace.legal init env s j -> ContLast.latest s j t i ->
 forall y,(t<y<j)%nat -> DutTrace.signal (env y) reset_n_id 1 1 /\
 flag (fst(s y)) 89879=false /\ RobOccupancy.used (fst(s y))=0.
Proof.
 intros L (_&_&_&K) y Y. destruct (K y Y) as [R I].
 destruct (ContGate.context _ _ _ _ (MatchPath.earlier _ _ _ _ y L ltac:(lia))) as (d&H&_&B).
 rewrite R in B. exact (conj B (empty _ _ H I)).
Qed.
Theorem window init env s j t i : DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 ContLast.latest s j t i -> forall y,(t<y<j)%nat -> DutTrace.signal (env y) reset_n_id 1 1 /\
 flag (fst(s y)) 89879=false /\ RobOccupancy.used (fst(s y))=0.
Proof. intros L _. exact (interval init env s j t i L). Qed.
Theorem powered init env s j t i : DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 ContLast.latest s j t i -> forall y,(t<y<j)%nat -> MatchDecodeBus.powered (env y)=true.
Proof. intros L _ T y Y. exact (NpcDeepJointRedirect.active _ _ (proj1 (interval _ _ _ _ _ _ L T y Y))). Qed.
End PipelineLastIdle.
