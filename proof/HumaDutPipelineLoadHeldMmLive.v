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
From Huma Require Import HumaDutPipelineLoadHeldMmSurvive HumaDutPipelineLoadHeldMmReuse.
Module PipelineLoadHeldMmLive.
Import PipelineLoadHeldMmUnc PipelineLoadHeldMmLdq PipelineLoadHeldMmUncRoute PipelineLoadHeldMmSurvive.
Lemma range init env s p v a q:DutTrace.legal init env s p -> fires (fst(s p)) -> last s p v ->
 idx (fst(s v))=q -> (v<=a<=p)%nat -> 0<=q<64 ->
 PipelineLoadHeldMmResident.waiting (fst(s a)) q -> LdOwnerUpdate.allocated (fst(s a)) q=false ->
 NpcDeepLdFlush.killed (fst(s a)) q=false.
Proof.
 induction p as [|p IH];intros L F [V [G C]] Id T Q B A.
 - assert (a=0%nat) by lia. assert (v=0%nat) by lia. subst a v.
   destruct (Frame.at_edge _ _ _ _ L) as [d H].
   refine (alive _ _ _ H F Q _ _ A);[rewrite G;exact Id|].
   unfold NpcDeepLdState.busy. change (negb (NpcDeepLdKeep.state (fst(s 0%nat)) q=?0)=true).
   unfold PipelineLoadHeldMmResident.waiting in B. rewrite negb_true_iff,Z.eqb_neq. lia.
 - destruct (Frame.at_edge _ _ _ _ L) as [d H].
   destruct (Nat.eq_dec a (S p)) as [->|D].
   + refine (alive _ _ _ H F Q _ _ A).
     * destruct (Nat.eq_dec v (S p)) as [->|N];[rewrite G;exact Id|].
       pose proof (C (S p) ltac:(lia)) as X. rewrite X.
       destruct (prior _ _ H F X) as [Y Z]. rewrite <- Id.
       refine (PipelineLoadHeldMmIndex.last_slot _ _ _ _ _ L Y Z _).
       split;[lia|split;[exact G|intros;apply C;lia]].
     * unfold NpcDeepLdState.busy. change (negb (NpcDeepLdKeep.state (fst(s(S p))) q=?0)=true).
       unfold PipelineLoadHeldMmResident.waiting in B. rewrite negb_true_iff,Z.eqb_neq. lia.
   + destruct (prior _ _ H F (C (S p) ltac:(lia))) as [Y Z].
     destruct (PipelineLoadHeldMmUncEdge.step _ _ _ _ L Y Z) as [J [U [W _]]].
     refine (IH (DutEdge.previous _ _ _ _ L) (conj U W) _ Id ltac:(lia) Q B A).
     split;[lia|split;[exact G|intros;apply C;lia]].
Qed.
Lemma protected init env s p v q:DutTrace.legal init env s p -> StqFastTypeQNoA.rv32im s p ->
 (0<p)%nat -> fires (fst(s p)) -> last s p v -> idx (fst(s v))=q -> 0<=q<64 ->
 forall r,(v<=r<p)%nat -> LdOwnerUpdate.allocated (fst(s r)) q=false.
Proof.
 intros L N P F J Id Q r T.
 pose proof (PipelineLoadHeldMmSame.positive _ _ _ _ _ L P F J) as V.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ v L ltac:(lia))) as [d H].
 pose proof (PipelineLoadHeldMmWait.waiting _ _ H (proj1 (proj2 J))) as X. rewrite Id in X.
 pose proof (PipelineLoadHeldMmResident.resident _ _ _ _ _ _ L N Q V X
   (fun a I=>PipelineLoadHeldMmBefore.before _ _ _ _ _ L F J a ltac:(lia))) as Y.
 destruct (PipelineLoadHeldMmReuse.first (fun a=>NpcDeepLdFlush.killed (fst(s a)) q) v r) as [(a&B&K&C)|G].
 - destruct (Y a ltac:(lia) C) as [W A].
   rewrite (range _ _ _ _ _ a _ L F J Id ltac:(lia) Q W (A a ltac:(lia))) in K. discriminate.
 - exact (proj2 (Y r T G) r ltac:(lia)).
Qed.
End PipelineLoadHeldMmLive.
