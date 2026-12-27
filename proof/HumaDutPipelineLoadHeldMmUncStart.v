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
From Huma Require Import HumaDutPipelineLoadHeldMmBusy HumaDutPipelineLoadHeldMmDone HumaDutPipelineLoadHeldMmUnc.
Module PipelineLoadHeldMmUncStart.
Import PipelineLoadHeldMmHistory PipelineLoadHeldMmUnc.
Lemma first init env s p u:DutTrace.legal init env s p -> flag (fst(s p)) 271544=true ->
 issue s u p -> (0<u)%nat.
Proof.
 induction p as [|p IH];intros L B [P [A W]];[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as M.
 pose proof (NpcDeepLdIqS2Record.transfer _ _ _ _ _ 1 L ltac:(lia)
   (proj1 (proj2 PipelineLoadHeldMmHistory.checked))) as X.
 change (word (fst(s(S p))) 271544=if MatchDecodeBus.powered (env p) then word (fst(s p)) 280529 else 0) in X.
 unfold flag in B. rewrite X in B. destruct (MatchDecodeBus.powered (env p)) eqn:R;[|discriminate B].
 destruct (Nat.eq_dec u p) as [->|D];[exact (positive _ _ _ _ M R)|].
 destruct (PipelineLoadHeldMmBusy.selected _ _ _ _ M B) as [U|U].
 - destruct (Frame.at_edge _ _ _ _ M) as [d H].
   pose proof (proj1 (proj2 (PipelineLoadHeldMmGates.gates _ _ H)) U) as F.
   rewrite (W p ltac:(lia)) in F. discriminate F.
 - apply (IH M U). split;[lia|split;[exact A|intros;apply W;lia]].
Qed.
Lemma request init env s p u:DutTrace.legal init env s (S(S p)) -> flag (fst(s(S(S p)))) 268369=true ->
 flag (fst(s p)) 194014=false -> flag (fst(s p)) 271549=false ->
 issue s u p -> (0<u)%nat /\ fires (fst(s u)).
Proof.
 intros L F A W U. pose proof (DutEdge.previous _ _ _ _ (DutEdge.previous _ _ _ _ L)) as N.
 destruct (Frame.at_edge _ _ _ _ N) as [d H].
 pose proof (proj1 (PipelineLoadHeldMmClock.stages _ _ _ _ L F)) as S0.
 pose proof (proj1 (PipelineLoadHeldMmGates.gates _ _ H) (PipelineLoadHeldMmDone.selected _ _ _ _ N S0 A)) as B.
 split;[exact (first _ _ _ _ _ N B U)|].
 destruct (PipelineLoadHeldMmHistory.read _ _ _ _ L F A W) as [v [V [X _]]].
 pose proof (PipelineLoadHeldMmExact.unique _ _ _ 0%nat _ _ _ N U V) as Eq. subst v.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u N ltac:(destruct U;lia))) as [g Y].
 exact (start _ _ Y (proj1 (proj2 U)) X).
Qed.
End PipelineLoadHeldMmUncStart.
