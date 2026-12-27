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
From Huma Require Import HumaDutPipelineLoadHeldMmQuiet HumaDutPipelineLoadHeldMmEnv.
From Huma Require Import HumaDutPipelineLoadHeldMmHold HumaDutPipelineLoadHeldMmTimeout.
Module PipelineLoadHeldMmStop.
Import PipelineLoadHeldMmHistory PipelineLoadHeldMmHold.
Definition aborted (s:nat->IFF) u w:=
 exists r,(u<r<w)%nat /\ flag (fst(s r)) 249033=true /\ flag (fst(s r)) 157104=false /\ cancel (fst(s r))=true.
Lemma stop init env s p u w:DutTrace.legal init env s (S(S p)) ->
 flag (fst(s(S(S p)))) 268369=true -> flag (fst(s p)) 194014=false ->
 issue s u p -> flag (fst(s u)) 157104=true -> (u<w<S(S p))%nat ->
 flag (fst(s w)) 157114=true -> aborted s u w.
Proof.
 intros L F A I Start T G.
 pose proof (PipelineLoadHeldMmTimeout.quiet _ _ _ _ _ L F A I) as Y.
 assert (U:forall r,(u<=r<w)%nat -> flag (fst(s r)) 157104=true \/ aborted s u (S r)).
 { induction r as [|r IH];intro R.
   - replace 0%nat with u by lia. left. exact Start.
   - destruct (Nat.eq_dec u (S r)) as [->|K];[left;exact Start|].
     destruct (IH ltac:(lia)) as [B|(a&X&Z)].
     2:{ right. exists a. split;[lia|exact Z]. }
     destruct (Y (S r) ltac:(lia)) as [P D]. replace (S r-1)%nat with r in P by lia.
     pose proof (WbRobRetained.prefix _ _ _ _ (S r) L ltac:(lia)) as M.
     pose proof (capture _ _ _ _ M P) as Eq. rewrite B in Eq.
     destruct (Frame.at_edge _ _ _ _ M) as [d H].
     destruct (hold _ _ H Eq D) as [_ Z].
     destruct (flag (fst(s(S r))) 157104) eqn:C;[left;reflexivity|].
     right. exists (S r). split;[lia|split;[exact Eq|split;[exact C|]]].
     destruct (cancel (fst(s(S r))));[reflexivity|specialize (Z eq_refl);discriminate]. }
 destruct w as [|r];[lia|]. destruct (U r ltac:(lia)) as [B|X];[|exact X].
 destruct (Y (S r) T) as [P D]. replace (S r-1)%nat with r in P by lia.
 pose proof (WbRobRetained.prefix _ _ _ _ (S r) L ltac:(lia)) as M.
 pose proof (capture _ _ _ _ M P) as Eq. rewrite B in Eq.
 destruct (Frame.at_edge _ _ _ _ M) as [d H].
 rewrite (proj1 (hold _ _ H Eq D)) in G. discriminate.
Qed.
End PipelineLoadHeldMmStop.
