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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow.
Module NpcDeepLdAg.
Import NpcDeepLdWindow NpcDeepLdState WbRobRetained ExLoadAgHistory ExLoadAgUpdate.
Definition sent st q := busy st q && negb (word st (LdOwnerRead.ff q 24)=?1).
Definition progress st after q :=
 sent after q=true -> LdOwnerUpdate.allocated st q=false /\
 (accepted st q=false -> sent st q=true).
Definition steps (s:nat->IFF) m q :=
 forall t,(0<t<m)%nat -> progress (fst(s t)) (fst(s(S t))) q.
Definition operational (s:nat->IFF) q t := sent (fst(s t)) q.
Definition arrive (s:nat->IFF) q t := accepted (fst(s t)) q.
Lemma origin init env s m q k :
 DutTrace.legal init env s m -> 0<=q<64 -> span s q m k ->
 steps s m q -> operational s q m=true -> exists a,paired s m q k a.
Proof.
 intros L Q W P V.
 assert (G:forall t,(t<m)%nat -> operational s q (S t)=true ->
   (0<t)%nat /\ LdOwnerUpdate.allocated (fst(s t)) q=false /\
   (arrive s q t=false -> operational s q t=true)).
 { intros t T A. unfold operational,sent in A.
   pose proof (proj1 (powered _ _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia)) Q
     (proj1 (andb_prop _ _ A)))) as X. split;[exact X|exact (P t ltac:(lia) A)]. }
 assert (Y:exists a,PipelineOrigin.window (fun t=>operational s q (S t)) (arrive s q) m a).
 { apply NpcDeepLdOrigin.source.
   - intros t T A F. destruct (G t T A) as [Z0 [_ H]]. destruct t;[lia|exact (H F)].
   - destruct m;[destruct W;lia|exact V]. }
 destruct Y as (a&A&B&C&D). exists a. split;[exact (recent _ _ _ _ W)|].
 destruct W as (K&_&U&_).
 split.
 - destruct (Nat.lt_trichotomy k a) as [N|[N|N]];[exact N|subst a|].
   + unfold pushed in U. rewrite (proj1 (proj2 (G k K B))) in U. discriminate.
   + unfold pushed in U. rewrite (proj1 (proj2 (G k K (proj1 (D k ltac:(lia)))))) in U. discriminate.
 - split;[exact A|]. split;[exact C|intros;apply D;lia].
Qed.
Theorem owner init env s m q k : DutTrace.legal init env s m -> 0<=q<64 -> span s q m k ->
 steps s m q -> operational s q m=true ->
 exists a,paired s m q k a /\
 ExLoadAgFinal.source s a q =
   (LdOwnerHistory.dispatched (fst(s k)) q, stored (fst(s m)) q).
Proof.
 intros L Q W P V. destruct (origin _ _ _ _ _ _ L Q W P V) as [a Y].
 exists a. split;[exact Y|].
 pose proof (prefix _ _ _ _ a L (Nat.lt_le_incl _ _ (proj1 (proj2 (proj2 Y))))) as A.
 destruct (ExLoadAgSelect.on_trace _ _ _ _ _ A Q (proj1 (proj2 (proj2 (proj2 Y))))) as [T F].
 unfold ExLoadAgFinal.source. rewrite T,(LdOwnerHistory.reconstructed _ _ _ _ _ A Q).
 unfold LdOwnerHistory.provenance. rewrite (ExLoadAgFinal.allocation _ _ _ _ _ Y).
 rewrite (propagated _ _ _ _ _ _ _ L Q Y),<-F. unfold f3,StqWrite.grab,StqWrite.cut.
 rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Zmod_mod. reflexivity.
Qed.
End NpcDeepLdAg.
