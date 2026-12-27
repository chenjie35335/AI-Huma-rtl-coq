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

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutLdOwnerUpdate.

From Huma Require Import HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutStqFastTypeQBNoKill HumaDutNpcDeepLdProtect
 HumaDutNpcDeepLdIqSources HumaDutNpcDeepLdState.

From Huma Require Import HumaDutStq.

From Huma Require Import HumaDutPipelineWriteCover.
From Huma Require Import HumaDutPipelineWriteSix.
Module PipelineWriteCount.
Import PipelineWriteCover.
Definition lower (s:nat->IFF) u q :=
 filter (fun i=>negb (NpcDeepLdState.busy (fst(s(S u))) (Z.of_nat i))) (seq 0 (Z.to_nat q)).
Definition need s u q := S (List.length (lower s u q)).
Lemma scale s u t: List.length (supply s u t)=(6*(t-u-4))%nat.
Proof.
 unfold supply. rewrite <- (seq_length (t-u-4) (u+5)) at 2.
 generalize (seq (u+5) (t-u-4)). intro l. induction l as [|x l IH];[reflexivity|].
 cbn [flat_map List.length]. rewrite length_app,IH. unfold ports. rewrite length_map,seq_length. lia.
Qed.
Theorem bounded init env s h u t q: DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 MatchDecodeBus.powered (env u)=true -> ~StqFastTypeQBNoKill.steady (fst(s u)) ->
 (u<t<=h)%nat -> 0<=q<64 -> LdOwnerUpdate.allocated (fst(s t)) q=true ->
 (need s u q<=6*(t-u-4))%nat.
Proof.
 intros L N P F T Q A.
 assert (D:NoDup (Z.to_nat q::lower s u q)).
 { constructor.
   - intros X. apply filter_In in X as [X _]. apply in_seq in X. lia.
   - apply NoDup_filter,seq_NoDup. }
 assert (X:incl (Z.to_nat q::lower s u q) (map Z.to_nat (supply s u t))).
 { intros i [<-|I].
   - apply in_map.
     destruct (Stq.on_trace _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as (d&H&U).
     destruct (NpcDeepLdIqSources.allocated _ _ H _ Q A) as (m&[M _]&V&_).
     pose proof (PipelineWriteCover.delay _ _ _ _ u L P F t m T M) as W.
     apply in_flat_map. exists t. split;[apply in_seq;lia|].
     exact (PipelineWriteSix.assigned _ _ H _ U Q A).
   - apply filter_In in I as [I B]. apply in_seq in I. apply negb_true_iff in B.
     apply in_map_iff. exists (Z.of_nat i). split;[lia|].
     exact (covers _ _ _ h u L N P F t q (Z.of_nat i) T Q A ltac:(lia) B). }
 pose proof (NoDup_incl_length D X) as W. rewrite length_map,scale in W. exact W.
Qed.
Lemma flushed init env s u q:DutTrace.legal init env s (S u) -> 0<=q<64 ->
 flag (fst(s u)) 89879=true -> need s u q=S (Z.to_nat q).
Proof.
 intros L Q F. unfold need,lower.
 assert (X:forall xs:list nat,(forall i,In i xs -> (i<Z.to_nat q)%nat) ->
   filter (fun i=>negb (NpcDeepLdState.busy (fst(s(S u))) (Z.of_nat i))) xs=xs).
 { induction xs as [|x xs IH];intro J;[reflexivity|].
   pose proof (J x (or_introl eq_refl)) as T. cbn [filter].
   destruct (NpcDeepLdState.busy _ _) eqn:B.
   - rewrite (NpcDeepLdFlush.clear _ _ _ _ (Z.of_nat x) L ltac:(lia) B) in F. discriminate.
   - rewrite IH by (intros;apply J;now right). reflexivity. }
 rewrite X,seq_length;[reflexivity|intros i I;apply in_seq in I;lia].
Qed.
Definition capacity s u q t := (need s u q<=6*(t-u-4))%nat /\
 (flag (fst(s u)) 89879=true -> (Z.to_nat q<6*(t-u-4))%nat).
Theorem limit init env s h q u t:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> 0<=q<64 ->
 (u<t<=h)%nat -> MatchDecodeBus.powered (env u)=true ->
 LdOwnerUpdate.allocated (fst(s t)) q=true -> NpcDeepLdFlush.killed (fst(s u)) q=true ->
 capacity s u q t.
Proof.
 intros L N Q T P A K.
 assert (F:~StqFastTypeQBNoKill.steady (fst(s u))).
 { intros [X Y]. destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u L ltac:(lia))) as [d H].
   rewrite (NpcDeepLdProtect.safe _ _ H _ Q X ltac:(intros;congruence)) in K. discriminate. }
 pose proof (bounded _ _ _ _ u t q L N P F T Q A) as B. split;[exact B|].
 intro G. rewrite (flushed _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia)) Q G) in B. exact B.
Qed.
End PipelineWriteCount.
