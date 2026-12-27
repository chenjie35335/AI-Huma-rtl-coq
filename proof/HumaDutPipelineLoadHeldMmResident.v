From Huma Require Import HumaDutResultCheck.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.
From Huma Require Import HumaDutPipelineLoadHeldMmClock HumaDutPipelineLoadHeldMmFlag
 HumaDutPipelineLoadHeldMmCtl HumaDutPipelineLoadHeldMmAxi HumaDutPipelineLoadHeldMmPm
 HumaDutPipelinePeripheral HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutSlots HumaDutPipelineLoadBoundary HumaDutExMulProduct HumaDutPipelineLoadExtract.
From Huma Require Import HumaDutPipelineLoadHeldMmFinal HumaDutPipelineLoadSplit
 HumaDutPipelineLoadHeldWindow HumaDutPipelineLoadHeldAutomatic HumaDutExLoadRetire.
From Huma Require Import HumaDutPipelineLoadHeldMmSplit HumaDutPipelineLoadHeldMmHistory
 HumaDutPipelineLoadHeldMmGates HumaDutPipelineLoadHeldMmReq HumaDutPipelineLoadHeldMmExact
 HumaDutExLoadPort HumaDutExLoadMeta HumaDutExLoadArray HumaDutExLoadAgUpdate HumaDutExLoadAgHistory
 HumaDutExLoadAgFinal HumaDutLoadHistory HumaDutPipelineLoadField HumaDutPipelinePulseFinal
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutLdEnable HumaDutLdOwnerHistory HumaDutStore.
From Huma Require Import HumaDutPipelineLoadHeldMmOwner HumaDutPipelineLoadHeldMmReduce
 HumaDutPipelineLoadHeldMmLdq HumaDutCapture HumaDutNpcDeepLdIqLsuSticky.
Import NativeStore PipelineLoadHeldMmReq.
From Huma Require Import HumaDutPipelineLoadHeldMmUncStart HumaDutPipelineLoadHeldMmUncRoute.
From Huma Require Import HumaDutPipelineLoadHeldMmGap HumaDutPipelineLoadHeldMmControl HumaDutPipelineLoadHeldMmIndex HumaDutPipelineLoadHeldMmAg.
From Huma Require Import HumaDutPipelineLoadHeldMmUnc HumaDutPipelineLoadHeldMmUncEdge HumaDutEdge HumaDutLdOwnerUpdate HumaDutPipelineLoadHeldMmUncFinal.
From Huma Require Import HumaDutPipelineLoadHeldMmWait.
From Huma Require Import HumaDutPipelineLoadHeldMmSame HumaDutPipelineLoadHeldWindow HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdAg.
From Huma Require Import HumaDutPipelineLoadHeldMmRace.
From Huma Require Import HumaDutPipelineLoadHeldMmAwait HumaDutPipelineLoadHeldMmPowered HumaDutPipelineLoadHeldMmSilent
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdIqGuard HumaDutNpcDeepLdGate.
Module PipelineLoadHeldMmResident.
Import NpcDeepLdKeep NpcDeepLdFlush.
Definition waiting st q := state st q=7 \/ state st q=8.
Lemma step init env s p q:DutTrace.legal init env s (S p) -> 0<=q<64 ->
 let st:=fst(s p) in
 waiting st q -> PipelineLoadWordMux.device st q=false ->
 ExLoadAgUpdate.accepted st q=false -> LdOwnerUpdate.allocated st q=false ->
 MatchDecodeBus.powered (env p)=true -> killed st q=false -> waiting (fst(s(S p))) q.
Proof.
 intros L Q st X D A U P K.
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&R).
 pose proof (PipelineLoadHeldMmSilent.quiet _ _ _ H Q X D) as W.
 destruct (PipelineLoadHeldMmAwait.queued _ _ _ H R Q X W D A) as [V E].
 assert (F:replay st q=false).
 { destruct (replay st q) eqn:G;[|reflexivity].
   pose proof (proj1 (replayed d st H q Q G)) as C. change (state st q=5) in C. unfold waiting in X. lia. }
 pose proof (PipelineLoadHeldMmPowered.step _ _ _ _ _ L Q P) as Z.
 change (state (fst(s(S p))) q=word st (id (NpcDeepLdGate.incoming q))) in Z.
 fold st in V,E. rewrite (forward d st H _ Q) in Z. unfold value_in in Z. fold st in Z.
 rewrite F,(proj2 (proj2 (alive_reset d st H _ Q))) in Z. fold st in Z. rewrite V,K,U in Z.
 unfold waiting. rewrite Z. exact E.
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k v:nat) (q:Z).
Hypothesis L:DutTrace.legal init env s k.
Hypothesis N:StqFastTypeQNoA.rv32im s k.
Hypothesis Q:0<=q<64.
Hypothesis P:(0<v)%nat.
Hypothesis St:state (fst(s v)) q=7.
Hypothesis Win:forall a,(v<a<k)%nat ->
 MatchDecodeBus.powered (env (a-1)%nat)=true /\ flag (fst(s a)) 268369=false.
Lemma resident r:(v<=r<k)%nat ->
 (forall a,(v<=a<r)%nat -> killed (fst(s a)) q=false) ->
 waiting (fst(s r)) q /\ (forall a,(v<=a<=r)%nat -> LdOwnerUpdate.allocated (fst(s a)) q=false).
Proof.
 induction r as [|r IH];intros T C;[lia|].
 assert (B:forall a,(v<=a<S r)%nat -> LdOwnerUpdate.allocated (fst(s a)) q=false).
 { destruct (Nat.eq_dec v (S r));[intros;lia|].
   intros a I. apply (proj2 (IH ltac:(lia) ltac:(intros;apply C;lia)));lia. }
 assert (X:waiting (fst(s(S r))) q).
 { destruct (Nat.eq_dec (S r) v) as [->|J];[left;exact St|].
   pose proof (proj1 (IH ltac:(lia) ltac:(intros;apply C;lia))) as X.
   pose proof (WbRobRetained.prefix _ _ _ _ (S r) L ltac:(lia)) as M.
   assert (N1:StqFastTypeQNoA.rv32im s (S r)) by (intros a m R;apply N;lia).
   pose proof (PipelineLoadHeldMmAg.no_second _ _ _ _ _ _ M N1 P Q ltac:(lia) B r ltac:(lia)) as A.
   destruct (Win (S r) ltac:(lia)) as [R _]. replace (S r-1)%nat with r in R by lia.
   refine (step _ _ _ _ _ M Q X _ A (B r ltac:(lia)) R (C r ltac:(lia))).
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [d H].
   destruct (PipelineLoadWordMux.device _ _) eqn:Y;[|reflexivity].
   destruct (Nat.eq_dec r v) as [->|D].
   - pose proof (PipelineLoadDevicePort.active _ _ _ H Q Y) as G. lia.
   - pose proof (PipelineLoadHeldMmFlag.held _ _ _ H Q Y) as G. rewrite (proj2 (Win r ltac:(lia))) in G. discriminate. }
 split;[exact X|]. intros a I. destruct (Nat.eq_dec a (S r)) as [->|D];[|apply B;lia].
 destruct (LdOwnerUpdate.allocated _ _) eqn:Y;[|reflexivity].
 pose proof (NpcDeepLdIqLsuBack.guards _ _ _ _ L (StqFastTypeQNoA.plain _ _ _ _ L N)) as G.
 pose proof (proj1 (proj1 G (S r) ltac:(lia)) q Q Y) as Z.
 unfold NpcDeepLdState.busy in Z. rewrite negb_false_iff,Z.eqb_eq in Z.
 change (state (fst(s(S r))) q=0) in Z. unfold waiting in X. lia.
Qed.
End Trace.
End PipelineLoadHeldMmResident.
