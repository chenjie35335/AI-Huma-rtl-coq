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
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutLdOwnerUpdate.

From Huma Require Import HumaDutRobDoneOffers HumaDutNpcDeepLdIqSources HumaDutNpcDeepLdState.

From Huma Require Import HumaDutNpcDeepLdFlow HumaDutNpcDeepLdBound HumaDutCsrPathIqLoadPending.

From Huma Require Import HumaDutNpcDeepLdCut HumaDutNpcDeepMaskBase HumaDutPipelineWriteCount.
Module PipelineWriteBranch.
Import PipelineWriteCount NpcDeepLdState.
Definition victims st q:=negb (busy st q) || Z.testbit (NpcDeepLdCut.bits st q) (word st 236989).
Definition slots st q:=filter (fun i=>victims st (Z.of_nat i)) (seq 0 (Z.to_nat q)).
Lemma cleared init env s u r:DutTrace.legal init env s (S u) -> StqFastTypeQPlain.no_atomic s (S u) ->
 (0<u)%nat -> 0<=r<64 -> flag (fst(s u)) 236994=true ->
 victims (fst(s u)) r=true -> busy (fst(s(S u))) r=false.
Proof.
 intros L N T R M V. destruct (busy (fst(s(S u))) r) eqn:B;[|reflexivity].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 assert (A:LdOwnerUpdate.allocated (fst(s u)) r=false).
 { destruct (LdOwnerUpdate.allocated (fst(s u)) r) eqn:E;[|reflexivity].
   destruct (NpcDeepLdIqSources.allocated _ _ H _ R E) as (m&[[I J] _]&_).
   rewrite (proj2 (proj1 (RobOffers.eligible _ _ H _ I J))) in M. discriminate. }
 pose proof (NpcDeepLdFlow.keeps _ _ _ _ _ L R (proj2 (CsrPathIqLoadPending.closes _ _ _ _ L N u ltac:(lia) r R))
    (NpcDeepLdBound.response _ _ H _ R) B A) as O.
 pose proof (NpcDeepLdCut.clear _ _ _ _ _ L R O A B M) as E.
 unfold victims in V. rewrite O in V. cbn [negb orb] in V.
 rewrite (NpcDeepMaskBase.decode _ _ H) in E.
 apply (f_equal (fun x=>Z.testbit x (word (fst(s u)) 236989))) in E. cbn beta in E.
 pose proof (proj1 (PhysicalPc.get d _ H 236989 5 849 1017 ltac:(vm_compute;auto))) as W.
 rewrite Z.land_spec,Z.bits_0,Z.pow2_bits_true,V in E by lia. discriminate.
Qed.
Lemma charged init env s u q:DutTrace.legal init env s (S u) -> StqFastTypeQPlain.no_atomic s (S u) ->
 (0<u)%nat -> 0<=q<64 -> flag (fst(s u)) 236994=true ->
 (S (List.length (slots (fst(s u)) q))<=need s u q)%nat.
Proof.
 intros L N T Q M. apply le_n_S,NoDup_incl_length.
 - apply NoDup_filter,seq_NoDup.
 - intros i I. apply filter_In in I as [A V]. apply filter_In. split;[assumption|].
   apply in_seq in A. apply negb_true_iff. exact (cleared _ _ _ _ (Z.of_nat i) L N T ltac:(lia) M V).
Qed.
Theorem budget init env s h q u t:DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 0<=q<64 -> (0<u<h)%nat -> flag (fst(s u)) 236994=true -> capacity s u q t ->
 (List.length (slots (fst(s u)) q)<6*(t-u-4))%nat.
Proof.
 intros L N Q T M [B _].
 pose proof (charged _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia))
    ltac:(intros a b R;apply N;lia) ltac:(lia) Q M). lia.
Qed.
End PipelineWriteBranch.
