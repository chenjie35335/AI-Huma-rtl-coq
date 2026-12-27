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

Import Bus.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutStq.

Import Stq StqWrite.

From Huma Require Import HumaDutStqStaRequest.
From Huma Require Import HumaDutStqFastTypeQBReplay.
From Huma Require Import HumaDutStqFastTypeQBTarget.
From Huma Require Import HumaDutStqFastTypeQBChoice.
From Huma Require Import HumaDutStore HumaDutStqFastTypeQBPort HumaDutStqStaHistory HumaDutStqStaStage
 HumaDutStqStaFields HumaDutStqStaDeferred HumaDutReadRoute HumaDutSelect HumaDutStqFastTypeQBPayloadValid.
From Huma Require Import HumaDutNpcDeepStaTlbRetry HumaDutNpcDeepStaTlbGuard HumaDutMemReadyStore.
From Huma Require Import HumaDutEdge HumaDutWbRobRetained HumaDutWbRobGeneration HumaDutWbRobEnqueue
 HumaDutWbRobOwner HumaDutWbRobEdge HumaDutStqFastTypeQPlain HumaDutStqFastTypeQIdentity
 HumaDutStqFastTypeQExact HumaDutStqFastTypeQBWidthHistory HumaDutStqFastTypeQBPayloadAge
 HumaDutStqFastTypeQBPayloadValid HumaDutStqFastTypeQBPayloadSeen HumaDutStqFastTypeQBPayloadFault
 HumaDutStqFastTypeQBSingleUnique HumaDutNpcDeepStaTlbCompete HumaDutNpcDeepStaTlbPeek
 HumaDutNpcDeepStaTlbDirect HumaDutNpcDeepStaTlbOrigin HumaDutNpcDeepStaTlbVaddr
 HumaDutNpcDeepStaTlbRouteVA HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbPins
 HumaDutPipelineDrobStaFlag HumaDutPipelineStaChoice HumaDutSqNextControl HumaDutStqUpdate HumaDutLoadCore.
Module PipelineStaWindow.
Import NpcDeepStaTlbCompete WbRobRetained StqFastTypeQBPayloadValid StqFastTypeQBPayloadFault.
Definition pulse st n i:=(i<3)%nat /\ request st i /\
 pick st 7 (NpcDeepStaTlbPins.rob (NpcDeepStaTlbOwner.lane_at i))=Z.of_nat n.
Definition kept (s:nat->IFF) t k n m q :=
 0<=q<64 /\ StqFastTypeQExact.writer (fst(s(S t))) q m /\
 (forall u,(S t<u<k)%nat -> SqNextControl.fresh (fst(s u)) q=false) /\
 (forall u,(S t<u<=k)%nat -> StqFastTypeQIdentity.stored (fst(s u)) q=Z.of_nat n).
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j n t m:nat).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQPlain.no_atomic s j.
Hypothesis O:WbRobGeneration.origin env s j n t m.
Lemma window k i:(S t<k<j)%nat -> pulse (fst(s k)) n i ->
 kept s t k n m (slot (fst(s k)) i).
Proof.
 intros K [I [V Id]]. destruct (PipelineDrobStaFlag.writer _ _ _ _ _ _ _ _ _ L N O K I V Id) as (Q & W & F).
 refine (conj Q (conj W (conj F _))).
 rewrite (NpcDeepStaTlbPeek.tag _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia)) I) in Id.
 set (q:=slot (fst(s k)) i) in *.
 assert (E:StqFastTypeQIdentity.stored (fst(s k)) q=Z.of_nat n)
   by (unfold q;destruct i as [|[|[|i]]];[exact Id|exact Id|exact Id|lia]).
 intros u U. remember (k-u)%nat as a eqn:D. revert u D U.
 induction a as [|a IH];intros u D U;[replace u with k by lia;exact E|].
 pose proof (IH (S u) ltac:(lia) ltac:(lia)) as X.
 rewrite (StqFastTypeQIdentity.capture _ _ _ _ _ (prefix _ _ _ _ (S u) L ltac:(lia)) Q),
   (F u ltac:(lia)) in X. exact X.
Qed.
Variables (k:nat) (q:Z).
Hypothesis K:(S t<k<j)%nat.
Hypothesis W:kept s t k n m q.
Lemma prior u : (S t<u<=k)%nat -> available (fst(s u)) q 21=true ->
 exists v p,(S t<v<u)%nat /\ StqStaReplay.winner env s v q=Some p.
Proof.
 intros U A. destruct W as [Q [Y [F _]]].
 pose proof (proj1 (StqFastTypeQBPayloadValid.step _ _ _ (S t) q (prefix _ _ _ _ (S(S t)) L ltac:(lia)) Q)) as X.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 assert (B:SqNextControl.fresh (fst(s(S t))) q=true).
 { apply (proj2 (StqFastTypeQExact.every _ _ H q Q)). exists m. split;[exact Y|].
   intros r V. exact (StqFastTypeQExact.unique _ _ _ _ Y V). }
 unfold more in X. rewrite B in X.
 assert (D:forall h,(S t<h<u)%nat -> available (fst(s(S h))) q 21=
      (available (fst(s h)) q 21 || present (StqStaReplay.winner env s h q))).
 { intros h R. rewrite (proj1 (StqFastTypeQBPayloadValid.step _ _ _ h q (prefix _ _ _ _ (S h) L ltac:(lia)) Q)).
   unfold more. rewrite (F h ltac:(lia)),(sta_route _ _ _ _ q (prefix _ _ _ _ h L ltac:(lia)) Q). reflexivity. }
 exact (proj1 (StqFastTypeQBPayloadSeen.accumulated (fun h=>StqStaReplay.winner env s h q)
       (fun h=>available (fst(s h)) q 21) (S t) u ltac:(lia) X D) A).
Qed.
Lemma launched a p : (S t<S a<=k)%nat -> StqStaStage.member_port p ->
 StqStaReplay.hit env s (S a) q p=true ->
 StqFastTypeQBPayloadAge.trigger env s a p /\ StqFastTypeQBWidthHistory.routed env s a p t m.
Proof.
 intros A P Y.
 pose proof (proj1 (proj2 (WbRobGeneration.held _ _ _ _ _ _ O))) as Bound.
 pose proof (proj1 (proj2 (proj1 (proj1 (WbRobGeneration.packet _ _ _ _ _ _ _ L O))))) as B.
 destruct W as [Q [_ [_ R]]].
 destruct (NpcDeepStaTlbDirect.origin _ _ _ _ n (S t) a q p L N B ltac:(lia) Q P Y
   (R (S a) A)) as [E (v&r&X&Z&T&_)].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S v) L ltac:(lia))) as [d H].
 assert (V:v=t).
 { destruct (Nat.eq_dec v t);[assumption|].
   pose proof (proj2 (proj2 (proj1 O)) (S v) ltac:(lia)) as C.
   rewrite (proj1 (WbRobEnqueue.selected _ _ _ _ H Bound T)) in C. discriminate. }
 subst v. rewrite (WbRobEnqueue.same _ _ _ _ _ H T (proj2 O)) in X. exact (conj E X).
Qed.
Lemma single u v p : (S t<u<v)%nat -> (v<=k)%nat -> StqStaReplay.winner env s u q=Some p ->
 StqStaReplay.winner env s v q=None.
Proof.
 intros U V A. destruct (StqStaReplay.winner env s v q) as [r|] eqn:B;[exfalso|reflexivity].
 assert (D:forall h b,StqStaReplay.winner env s h q=Some b ->
    StqStaStage.member_port b /\ StqStaReplay.hit env s h q b=true).
 { intros h b R. unfold StqStaReplay.winner in R.
   repeat match type of R with context [if ?c then _ else _] => destruct c eqn:? end;
    inversion R;subst;(split;[unfold StqStaStage.member_port;cbn;auto|assumption]). }
 destruct u as [|u],v as [|v];try lia.
 destruct (D _ _ A) as [P G]. destruct (D _ _ B) as [R F].
 destruct (launched u p ltac:(lia) P G) as [T X].
 destruct (launched v r ltac:(lia) R F) as [_ Y].
 exact (StqFastTypeQBSingleUnique.once _ _ _ _ _ u v p r (prefix _ _ _ _ v L ltac:(lia))
    ltac:(lia) P T R X Y).
Qed.
End Run.
End PipelineStaWindow.
