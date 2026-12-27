From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.

From Huma Require Import HumaDutLdOwnerRead.

From Huma Require Import HumaDutExLoadQueue.
From Huma Require Import HumaDutNpcDeepLdMask.


From Huma Require Import HumaDutNpcDeepLdResponse.

From Huma Require Import HumaDutExLoadOrigin HumaDutExLoadAgIssue HumaDutExLoadResolve
 HumaDutExLoadLast HumaDutExLoadObserver HumaDutNpcDeepLdIqLsuClean HumaDutLdOwnerRead.
Import ExLoadOrigin ExLoadResolve ExLoadAgIssue.

From Huma Require Import HumaDutExLoadPackets HumaDutExLoadPaths HumaDutExLoadMux HumaDutExLoadFinal
 HumaDutExLoadResponse HumaDutExLoadArray HumaDutReadZero HumaDutBus HumaDutLoadCore
 HumaDutNpcDeepLdIqLsuFault HumaDutNpcDeepLdIqLsuFaultBit HumaDutPc
 HumaDutCsrPathIqLoadTag HumaDutStateNextProducer HumaDutExLoadReplay HumaDutGuard HumaDutStq.
Import ExLoadMux Bus LoadLogic ReadZero.
From Huma Require Import HumaDutPipelineLoadReturned HumaDutPipelineLoadPf HumaDutPipelineLoadPfFinal
 HumaDutMemReadyPayload HumaDutMemReadySelector HumaDutMemReadySeen HumaDutMemReady
 HumaDutExLoadTree HumaDutExLoadRetire HumaDutExLoadPort HumaDutExLoadWidth
 HumaDutWbRobRetained HumaDutSlots HumaDutPriority HumaDutEdge
 HumaDutStqFastTypeQNoA HumaDutGprOrigin HumaDutGprOriginMatch HumaDutLoadHistory HumaDutIrqWinner.
From Huma Require Import HumaDutWbRobEdge HumaDutPipelineLoadReady HumaDutMemReadyFinal HumaDutMemReadyDone
 HumaDutMemReadyPermit HumaDutStqProtocol HumaDutLdEnable HumaDutContNextGate HumaDutEdgeRetire.
From Huma Require Import HumaDutPipelineExtend.
From Huma Require Import HumaDutPipelineLoadGeneration HumaDutPipelineRobGeneration
 HumaDutPipelineLoadDeviceSeen HumaDutPipelineLoadTake HumaDutPipelineLoadPresent
 HumaDutPipelineLoadResidual HumaDutPipelineLoadAgReady HumaDutPipelineLoadChannel
 HumaDutNpcDeepLdKeep HumaDutPipelineLoadWordMux.
From Huma Require Import HumaDutPipelineLoadSeen HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuWbp HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState HumaDutPipelineLoadSample
 HumaDutPipelineLoadRawBypass HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineLoadErase HumaDutPipelineLoadGroup.


From Huma Require Import HumaDutNpcDeepLdIqLsuHasData.

From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.
From Huma Require Import HumaDutNpcDeepLdIqLsuFault.
From Huma Require Import HumaDutNpcDeepLdIqLsuTlMux HumaDutNpcDeepLdIqLsuBack
 HumaDutNpcDeepLdIqLsuPort HumaDutNpcDeepLdIqLsuLaunch HumaDutNpcDeepLdIqLsuConsistent
 HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuClean HumaDutPipelineWriteConflict
 HumaDutPipelineWriteIndex HumaDutStqFastTypeQPlain HumaDutExLoadQueue HumaDutWbRobRetained
 HumaDutStateNextProducer HumaDutCsrPathIqLoadResult HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutPipelineCoverage HumaDutPipelineJoint
 HumaDutNpcDeepLdWindow HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLdIqGuard HumaDutNpcDeepLdIqCard
 HumaDutNpcDeepLdIqFit HumaDutNpcDeepLdIqFree HumaDutNpcDeepLdIqPicker HumaDutNpcDeepLdIqActiveAge
 HumaDutNpcDeepLdIqReturn HumaDutNpcDeepLdIqRelease HumaDutEdge HumaDutBus.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdAg HumaDutNpcDeepLdState
 HumaDutCsrPathIqLoadPending HumaDutExLoadAgUpdate.
From Huma Require Import HumaDutNpcDeepLdBound HumaDutNpcDeepLdPacket HumaDutNpcDeepLdFlush
 HumaDutExLoadMux HumaDutReadZero HumaDutLdOwnerUpdate HumaDutNpcDeepLdGate
 HumaDutNpcDeepLdIqLsuFault.
From Huma Require Import HumaDutPipelineLoadEntry HumaDutNpcDeepLdIqRpUnique HumaDutPipelineWriteLaunch.
From Huma Require Import HumaDutPipelineLoadWbd.
Module PipelineLoadEntryPf.
Import NpcDeepLdWindow NpcDeepLdKeep NpcDeepLdAg NpcDeepLdState NpcDeepLdFlush PipelineLoadEntry.
Lemma sent_group st q:buffered st q -> sent st q=true.
Proof.
 unfold buffered,state,sent,busy. rewrite andb_true_iff,!negb_true_iff,!Z.eqb_neq. lia.
Qed.
Lemma prior init env s t q:
 DutTrace.legal init env s (S t) -> 0<=q<64 ->
 sent (fst(s(S t))) q=true -> buffered (fst(s(S t))) q -> sent (fst(s t)) q=true.
Proof.
 intros L Q B V. set (st:=fst(s t)) in *. destruct (sent st q) eqn:T;[reflexivity|].
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&R).
 assert (F:state st q=0 \/ state st q=1).
 { unfold sent,busy in T. rewrite andb_false_iff,!negb_false_iff,!Z.eqb_eq in T. exact T. }
 assert (Y:writing st q=false) by (destruct (writing st q) eqn:G;[rewrite (NpcDeepLdBound.response d st H _ Q G) in T;discriminate|reflexivity]).
 destruct (early d st q H R Q ltac:(lia) Y) as (P&E).
 pose proof (proj2 (step _ _ _ _ _ L Q (proj1 (andb_prop _ _ B)))) as D.
 change (state (fst(s(S t))) q=Bus.word st (ReadZero.id (NpcDeepLdGate.incoming q))) in D.
 rewrite (forward d st H _ Q) in D. unfold value_in in D.
 unfold buffered in V. rewrite (proj2 (proj2 (alive_reset d st H _ Q))),P,E in D.
 destruct (replay st q),(killed st q),(LdOwnerUpdate.allocated st q),(ExLoadAgUpdate.accepted st q);cbn [andb] in D;lia.
Qed.
Lemma clean init env s j i k b:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<8)%nat ->
 ContGate.rst (fst(s j))=true -> LdEnable.valid (fst(s j)) i=true ->
 ExLoadLast.final s j (ExLoadRetire.robno (fst(s j)) i) k b ->
 NpcDeepLdIqLsuFault.failed (fst(s k)) (ExLoadAgIssue.slot (fst(s k)) b)=false.
Proof.
 intros L N I R V F.
 assert (X:EdgeRetire.rob_valid (fst(s j)) i=1).
 { unfold LdEnable.valid in V. rewrite !andb_true_iff,Z.eqb_eq in V. exact (proj1 (proj1 V)). }
 destruct (PipelineExtend.extend _ _ _ _ _ L N I R X) as (e&u&K&B&E&Y&Z).
 pose proof (fun a A=>proj1 (Z a A)) as Eq.
 assert (W:LdEnable.valid (fst(u j)) (Slots.slot (e(S j)))=true) by (rewrite Y,Eq by lia;exact V).
 rewrite <-Y in E.
 destruct (PipelineLoadReady.decoded _ _ _ _ K E B W) as [Tr Code].
 pose proof (PipelineLoadPf.by_opcode _ _ _ _ k b K E B Tr Code) as A. cbv zeta in A.
 rewrite Y,(Eq j (le_n _)),(Eq k ltac:(pose proof (proj1 F);lia)) in A.
 exact (A (proj2 (PipelineLoadResidual.final s u j _ _ _ Eq) F)).
Qed.
Lemma previous init env s k q t:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> 0<=q<64 ->
 window s q t k -> NpcDeepLdIqLsuFault.failed (fst(s k)) q=false ->
 NpcDeepLdIqLsuFault.failed (fst(s t)) q=false.
Proof.
 intros L N Q [[T J] [_ [G _]]] F.
 assert (A:forall u,(t<=u<=k)%nat -> NpcDeepLdIqLsuFault.failed (fst(s u)) q=false).
 { intros u U. remember (k-u)%nat as n. revert u U Heqn.
   induction n as [|n IH];intros u U Eq;[replace u with k by lia;exact F|].
   pose proof (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia)) as M.
   exact (proj1 (NpcDeepLdIqLsuFault.step _ _ _ _ _ M Q
     (NpcDeepLdIqLsuBack.fresh _ _ _ _ _ M ltac:(intros a m D;apply N;lia) Q
        (sent_group _ _ (G (S u) ltac:(lia)))) (IH (S u) ltac:(lia) ltac:(lia)))). }
 apply A. lia.
Qed.
Import NpcDeepLdIqLsuStage NpcDeepLdIqLsuPairs NpcDeepLdIqLsuTlMux.
Lemma data init env s k q t:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> 0<=q<64 ->
 window s q t k -> NpcDeepLdIqLsuFault.failed (fst(s k)) q=false ->
 PipelineLoadGroup.wbd (fst(s t)) q -> MemReadySelector.available (fst(s t)) q=true.
Proof.
 intros L N Q W F A. pose proof (previous _ _ _ _ _ _ L N Q W F) as B.
 destruct W as [T [_ [G _]]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as M.
 pose proof (prior _ _ _ _ _ M Q (sent_group _ _ (G (S t) ltac:(lia))) (G (S t) ltac:(lia))) as S0.
 destruct t as [|j];[lia|]. pose proof (DutEdge.previous _ _ _ _ M) as K.
 assert (U:StqFastTypeQPlain.no_atomic s (S j)) by (intros a b H;apply N;lia).
 pose proof (proj1 (powered _ _ _ _ _ K Q (proj1 (andb_prop _ _ S0)))) as J.
 pose proof (proj2 (NpcDeepLdIqLsuFault.step _ _ _ _ _ K Q
   (NpcDeepLdIqLsuBack.fresh _ _ _ _ _ K U Q S0) B)) as C.
 destruct (Frame.at_edge _ _ _ _ K) as [e Y].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ K)) as [d H].
 destruct (MemReadySelector.available (fst(s(S j))) q) eqn:Z0;[reflexivity|].
 destruct (PipelineLoadWbd.port _ _ _ _ _ K Q A (PipelineLoadPresent.taking _ _ _ Y Q Z0))
   as (i&I&[Sel [X _]]&Pf).
 pose proof (NpcDeepLdIqLsuPairs.active _ _ i Y I Sel) as V.
 pose proof (NpcDeepLdIqRpUnique.direct _ _ _ _ _ K U J I V) as D.
 destruct (NpcDeepLdIqLsuLaunch.pf _ _ _ _ _ K I Sel Pf) as (P&R&Z).
 assert (E:PipelineWriteIndex.index i=id (held (line1 i))).
 { assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
   destruct H0 as [->|[->|[->| ->]]];reflexivity. }
 rewrite E in X.
 assert (Eq:index (fst(s j)) i=q) by (unfold index;rewrite <- Z;exact X).
 assert (Other:forall l,(i<l<18)%nat -> target (fst(s j)) q l=false).
 { intros l O. apply not_true_iff_false. unfold target. rewrite andb_true_iff,Z.eqb_eq.
   intros [W X0]. apply D.
   exact (transfer init env s j i l K I ltac:(lia) ltac:(lia) V (eq_trans X0 (eq_sym Eq)) W). }
 rewrite (last _ _ _ H Q i I ltac:(unfold target;rewrite P,Eq,Z.eqb_refl;reflexivity) R Other) in C. discriminate.
Qed.
Definition wake (s:nat->IFF) j i:=
 forall k b,ExLoadLast.final s j (ExLoadRetire.robno (fst(s j)) i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 (state (fst(s k)) q=6 \/ state (fst(s k)) q=9) ->
 forall t,window s q t k -> waking (fst(s t)) q=true ->
 MemReadySelector.available (fst(s t)) q=true.
Theorem reduce init env s j i:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j -> (i<8)%nat ->
 ContGate.rst (fst(s j))=true -> LdEnable.valid (fst(s j)) i=true ->
 (MemReadyPayload.source s j i <-> wake s j i).
Proof.
 intros L N I R V.
 rewrite (PipelineLoadResidual.lane _ _ _ _ i L N I R V),
   (PipelineLoadSeen.reduce _ _ _ _ i L N I R V),(PipelineLoadEntry.reduce _ _ _ _ i L N).
 split.
 - intros A k b F q G t W X. exact (A k b F G t W (or_introl X)).
 - intros A k b F q G t W [X|X];[exact (A k b F G t W X)|].
   pose proof (proj1 F) as J.
   pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as K.
   pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ K (proj1 (proj2 F)))) as Q.
   pose proof (StqFastTypeQNoA.plain _ _ _ _ L N) as U.
   exact (data _ _ _ _ q t K ltac:(intros a m D;apply U;lia) Q W
     (clean _ _ _ _ _ _ _ L N I R V F) X).
Qed.
End PipelineLoadEntryPf.
