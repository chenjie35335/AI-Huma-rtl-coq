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
From Huma Require Import HumaDutPipelineLoadHeldMmCollision HumaDutPipelineLoadHeldMmStop.
From Huma Require Import HumaDutPipelineLoadHeldMmAborted HumaDutPipelineLoadHeldMmBefore HumaDutPipelineLoadHeldMmResident HumaDutPipelineLoadHeldMmTimeout HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineLoadHeldMmDead HumaDutNpcDeepLdGate.
From Huma Require Import HumaDutPipelineLoadHeldMmHold HumaDutNpcDeepLdCut.
From Huma Require Import HumaDutPipelineLoadHeldMmRunning HumaDutPipelineLoadHeldMmLive HumaDutPipelineLoadHeldMmReuse.
From Huma Require Import HumaDutPipelineLoadHeldMmGrant HumaDutPipelineLoadHeldMmHazard HumaDutNpcDeepLdCutPins HumaDutCsrIrq HumaDutReadRoute.
From Huma Require Import HumaDutPipelineLoadHeldMmRemoved HumaDutNpcDeepLdProtect HumaDutPipelineWakeMulMask HumaDutStqFastTypeQBClear.
Module PipelineLoadHeldMmStays.
Import PipelineLoadHeldMmUnc PipelineLoadHeldMmLdq PipelineLoadHeldMmUncRoute PipelineLoadHeldMmRunning PipelineLoadHeldMmHazard PipelineLoadHeldMmRemoved.
Local Opaque NpcDeepLdGate.route NpcDeepLdCutPins.route.
Lemma mask init env s r v:
 DutTrace.legal init env s (S(S r)) -> StqFastTypeQNoA.rv32im s (S(S r)) ->
 (0<r)%nat -> fires (fst(s r)) -> last s r v ->
 MatchDecodeBus.powered (env r)=true -> flag (fst(s(S r))) 268369=false ->
 active (fst(s(S r))) (old s v) -> hazard (fst(s(S r))) (old s v) -> forall t,(v<=t<=S r)%nat -> LdOwnerUpdate.allocated (fst(s t)) (old s v)=false.
Proof.
 intros L N P F J Pow No Live Danger.
 pose proof (DutEdge.previous _ _ _ _ L) as M. pose proof (DutEdge.previous _ _ _ _ M) as K.
 pose proof (PipelineLoadHeldMmSame.positive _ _ _ _ _ K P F J) as V.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ v K (proj1 J))) as [d H].
 pose proof (PipelineLoadHeldMmWait.waiting _ _ H (proj1 (proj2 J))) as X.
 pose proof (proj1 (PipelineLoadHeldMmGrant.grant _ _ H (proj1 (proj2 J)))) as Q.
 set (q:=old s v) in *. change (0<=q<64) in Q. change (NpcDeepLdKeep.state (fst(s v)) q=7) in X.
 assert (Win:forall a,(v<a<S(S r))%nat ->
 MatchDecodeBus.powered (env (a-1)%nat)=true /\ flag (fst(s a)) 268369=false).
 { intros a T. destruct (Nat.eq_dec a (S r)) as [->|D].
   - replace (S r-1)%nat with r by lia. exact (conj Pow No).
   - exact (PipelineLoadHeldMmBefore.before _ _ _ _ _ K F J a ltac:(lia)). }
 pose proof (PipelineLoadHeldMmResident.resident _ _ _ _ _ _ L N Q V X Win) as Y.
 destruct (PipelineLoadHeldMmReuse.first (fun a=>NpcDeepLdFlush.killed (fst(s a)) q) v (S r)) as [(a&B&Z&C)|G].
 - destruct (Y a ltac:(lia) C) as [W A].
   rewrite (PipelineLoadHeldMmLive.range _ _ _ _ _ a q K F J eq_refl ltac:(lia) Q W (A a ltac:(lia))) in Z. discriminate.
 - destruct (Y (S r) ltac:(destruct J;lia) G) as [W A].
   exact A.
Qed.
End PipelineLoadHeldMmStays.
