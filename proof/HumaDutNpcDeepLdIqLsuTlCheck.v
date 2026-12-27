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
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutNpcDeepLdIqLsuHasData.

From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.
From Huma Require Import HumaDutNpcDeepLdIqLsuFault.
From Huma Require Import HumaDutNpcDeepLdIqLsuTlMux HumaDutNpcDeepLdIqLsuBack
 HumaDutNpcDeepLdIqLsuPort HumaDutNpcDeepLdIqLsuLaunch HumaDutNpcDeepLdIqLsuConsistent
 HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuClean HumaDutPipelineWriteConflict
 HumaDutPipelineWriteIndex HumaDutStqFastTypeQPlain HumaDutExLoadQueue HumaDutWbRobRetained
 HumaDutStateNextProducer HumaDutCsrPathIqLoadResult HumaDutWbRobRetained.
Module NpcDeepLdIqLsuTlCheck.
Import ExLoadQueue NpcDeepLdIqLsuPriority WbRobRetained NpcDeepLdIqLsuStage NpcDeepLdIqLsuHasData
 NpcDeepLdIqLsuPairs NpcDeepLdIqLsuTlMux.
Lemma locate r:In r lanes -> exists i,(14<=i<18)%nat /\
 id (first r)=NpcDeepLdIqLsuPort.bank_id i /\ ready r=t hd 4 (Z.of_nat i-14) /\
 PipelineWriteIndex.index i=id (held (line1 i)).
Proof.
 intros [<-|[<-|[<-|[<-|[]]]]].
 - exists 17%nat. split;[lia|repeat split;reflexivity].
 - exists 16%nat. split;[lia|repeat split;reflexivity].
 - exists 15%nat. split;[lia|repeat split;reflexivity].
 - exists 14%nat. split;[lia|repeat split;reflexivity].
Qed.
Lemma clean init env s j q r :
 DutTrace.legal init env s (S(S j)) -> 0<=q<64 ->
 In r lanes -> matches (fst(s(S(S j)))) q r=true ->
 (NpcDeepLdIqLsuFault.incoming (fst(s j)) q=?1)=false ->
 (forall i,(14<=i<18)%nat -> valid (fst(s(S j))) i=true ->
  address (fst(s(S j))) i=q -> ~duplicate (fst(s(S j))) i) ->
 take (fst(s(S(S j)))) r=true.
Proof.
 intros L Q M H C U. destruct (locate _ M) as (i&I&F&R&X).
 unfold matches in H. rewrite andb_true_iff,Z.eqb_eq,F in H. destruct H as [Live A].
 unfold take. rewrite Live,R,(sampled _ _ _ _ _ L I).
 destruct (flag (fst(s(S j))) (selected i)) eqn:Sel;[|reflexivity].
 destruct (word (fst(s(S j))) (status i)=?2) eqn:Pf;[|reflexivity].
 exfalso. apply Z.eqb_eq in Pf.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [e Y].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ K)) as [d G].
 pose proof (active _ _ i Y I Sel) as V.
 rewrite (PipelineWriteIndex.sampled _ _ _ _ _ L I Sel),X in A.
 destruct (NpcDeepLdIqLsuLaunch.pf _ _ _ _ _ K I Sel Pf) as (P&B&Z).
 assert (Eq:index (fst(s j)) i=q) by (unfold index;rewrite <- Z;exact A).
 assert (Other:forall l,(i<l<18)%nat -> target (fst(s j)) q l=false).
 { intros l T. apply not_true_iff_false. unfold target. rewrite andb_true_iff,Z.eqb_eq.
   intros [W D]. apply (U _ I V A).
   exact (transfer init env s j i l K I ltac:(lia) ltac:(lia) V (eq_trans D (eq_sym Eq)) W). }
 rewrite (last _ _ _ G Q i I ltac:(unfold target;rewrite P,Eq,Z.eqb_refl;reflexivity) B Other) in C. discriminate.
Qed.
Theorem permitted init env s h p n v z:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat ->
 StateNextProducer.mem_result (fst(s p)) n v z ->
 ~PipelineWriteConflict.clash (fst(s p)) n ->
 (forall i,(14<=i<18)%nat -> valid (fst(s(Nat.pred p))) i=true ->
  ~duplicate (fst(s(Nat.pred p))) i) ->
 NpcDeepLdIqLsuConsistent.permitted (fst(s p)) n.
Proof.
 intros L N T M C A q Q S0 X B.
 pose proof (proj1 (CsrPathIqLoadResult.selected _ _ _ _ _ _ _ _ L N T M)) as P.
 pose proof (proj1 (NpcDeepLdIqLsuClean.recover _ _ _ _ _ _ _ _ _ L N T M Q (proj1 (andb_prop _ _ S0)) X)) as F.
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as K.
 destruct (NpcDeepLdIqLsuBack.before _ _ _ _ _ K ltac:(intros u b H;apply N;lia) P Q S0 B F) as [j [-> Y]].
 apply NpcDeepLdIqLsuConsistent.singleton. unfold supported. destruct (inputs _ _) as [|r [|r' xs]] eqn:E;[reflexivity| |].
 - assert (W:In r (inputs (fst(s(S(S j)))) q)) by (rewrite E;now left).
   unfold inputs in W. apply filter_In in W as [I D].
   exact (clean _ _ _ _ _ _ K Q I D Y (fun i Iv V _=>A i Iv V)).
 - exfalso. apply C. exists q. split;[exact Q|]. split;[exact S0|]. split;[exact X|]. split;[exact B|].
   exists r,r',xs. exact E.
Qed.
End NpcDeepLdIqLsuTlCheck.
