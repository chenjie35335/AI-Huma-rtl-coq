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

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutLdOwnerUpdate.

From Huma Require Import HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutStqFastTypeQBNoKill HumaDutNpcDeepLdProtect HumaDutNpcDeepLdState.

From Huma Require Import HumaDutPipelineWriteFetch HumaDutPipelineWriteCount
 HumaDutPipelineWriteCover.
Import PipelineWriteFetch PipelineWriteCover PipelineWriteCount.

From Huma Require Import HumaDutPipelineWriteStart.
Module PipelineWriteService.
Import PipelineWriteStart.
Definition assigned (s:nat->IFF) q j:=nodup Z.eq_dec
  (filter (fun r=>(r<=?q) && LdOwnerUpdate.allocated (fst(s j)) r) (ports s j)).
Definition cycles (s:nat->IFF) q a t := flat_map (assigned s q) (seq (a+3) (t-a-2)).
Definition profile s u t q:=exists a f b,
 first s u a /\ trace s u a f b /\ (a+3<=t)%nat /\
 (need s u q<=List.length (cycles s q a t)<=6*(t-a-2))%nat.
Lemma bound s q a t:(List.length (cycles s q a t)<=6*(t-a-2))%nat.
Proof.
 unfold cycles. rewrite <- (seq_length (t-a-2) (a+3)) at 2.
 generalize (seq (a+3) (t-a-2)). intro l. induction l as [|j l IH];[reflexivity|].
 cbn [flat_map List.length]. rewrite length_app.
 assert (W:(List.length (assigned s q j)<=List.length (ports s j))%nat).
 { apply NoDup_incl_length;[apply NoDup_nodup|].
   intros x I. apply nodup_In in I. apply filter_In in I. exact (proj1 I). }
 unfold ports in W. rewrite length_map,seq_length in W. lia.
Qed.
Theorem charged init env s h u t q: DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 MatchDecodeBus.powered (env u)=true -> ~StqFastTypeQBNoKill.steady (fst(s u)) ->
 (u<t<=h)%nat -> 0<=q<64 -> LdOwnerUpdate.allocated (fst(s t)) q=true ->
 profile s u t q.
Proof.
 intros L N P F T Q A.
 destruct (first_at _ _ _ _ u L P F t q T Q A) as (a&f&b&D&R&X).
 exists a,f,b. refine (conj D (conj R (conj X (conj _ (bound _ _ _ _))))).
 assert (E:forall r,0<=r<=q -> (r=q \/ NpcDeepLdState.busy (fst(s(S u))) r=false) ->
   In r (cycles s q a t)).
 { intros r B Y. destruct (entry _ _ _ _ u L N P F a t q r D T Q A B Y) as (j&J&V&W).
   apply in_flat_map. exists j. split;[apply in_seq;lia|].
   apply nodup_In,filter_In. split;[exact W|]. rewrite V,andb_true_r. apply Z.leb_le;lia. }
 assert (U:NoDup (Z.to_nat q::lower s u q)).
 { constructor.
   - intros I. apply filter_In in I as [I _]. apply in_seq in I. lia.
   - apply NoDup_filter,seq_NoDup. }
 assert (C:incl (Z.to_nat q::lower s u q) (map Z.to_nat (cycles s q a t))).
 { intros i [<-|I].
   - apply in_map. apply E;auto;lia.
   - apply filter_In in I as [I Y]. apply in_seq in I. apply negb_true_iff in Y.
     apply in_map_iff. exists (Z.of_nat i). split;[lia|]. apply E;[lia|right;assumption]. }
 pose proof (NoDup_incl_length U C) as W. rewrite length_map in W. exact W.
Qed.
Theorem limit init env s h q u t:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> 0<=q<64 ->
 (u<t<=h)%nat -> MatchDecodeBus.powered (env u)=true ->
 LdOwnerUpdate.allocated (fst(s t)) q=true -> NpcDeepLdFlush.killed (fst(s u)) q=true ->
 profile s u t q.
Proof.
 intros L N Q T P A K.
 refine (charged _ _ _ _ _ _ _ L N P _ T Q A).
 intros [X Y]. destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u L ltac:(lia))) as [d H].
 rewrite (NpcDeepLdProtect.safe _ _ H _ Q X ltac:(intros;congruence)) in K. discriminate.
Qed.
End PipelineWriteService.
