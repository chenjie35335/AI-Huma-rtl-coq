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
Module PipelineLoadHeldMmHazard.
Import PipelineLoadHeldMmUnc PipelineLoadHeldMmLdq PipelineLoadHeldMmUncRoute PipelineLoadHeldMmRunning.
Definition old (s:nat->IFF) v:=idx (fst(s v)).
Lemma latched init env s r v:DutTrace.legal init env s (S r) ->
 MatchDecodeBus.powered (env r)=true -> fires (fst(s r)) -> last s r v ->
 active (fst(s(S r))) (old s v).
Proof.
 intros M P F J.
 destruct (advance _ _ _ _ M P F) as [A [B _]].
   exact (conj A (conj B (PipelineLoadHeldMmIndex.last_slot _ _ _ _ _ M A B J))).
Qed.
Definition event (s:nat->IFF) v u w :=
 exists r,(u<=r /\ S r<w)%nat /\ fires (fst(s r)) /\ last s r v /\
 active (fst(s(S r))) (old s v) /\ hazard (fst(s(S r))) (old s v).
Lemma first init env s p u v w:DutTrace.legal init env s (S(S p)) ->
 flag (fst(s(S(S p)))) 268369=true -> flag (fst(s p)) 194014=false ->
 PipelineLoadHeldMmHistory.issue s u p -> fires (fst(s u)) -> last s u v -> (u<w<S(S p))%nat ->
 flag (fst(s w)) 157114=true -> event s v u w.
Proof.
 intros L F A I Start J T G.
 pose proof (PipelineLoadHeldMmTimeout.quiet _ _ _ _ _ L F A I) as Y.
 assert (U:forall r,(u<=r<w)%nat -> fires (fst(s r)) /\ last s r v \/ event s v u w).
 { induction r as [|r IH];intro R.
   - replace 0%nat with u by lia. left. exact (conj Start J).
   - destruct (Nat.eq_dec u (S r)) as [->|K];[left;exact (conj Start J)|].
     destruct (IH ltac:(lia)) as [[B V]|E];[|right;exact E].
     destruct (Y (S r) ltac:(lia)) as [P D]. replace (S r-1)%nat with r in P by lia.
     pose proof (WbRobRetained.prefix _ _ _ _ (S r) L ltac:(lia)) as M.
     pose proof (latched _ _ _ _ _ M P B V) as X.
     destruct (Frame.at_edge _ _ _ _ M) as [d H].
     destruct (running _ _ _ H X D) as [Off [Z|Z]].
     + right. exists r. split;[lia|exact (conj B (conj V (conj X Z)))].
     + left. split;[exact Z|]. destruct V as [N [K1 C]].
       split;[lia|split;[exact K1|]]. intros a Rr. destruct (Nat.eq_dec a (S r)) as [->|E];[exact Off|apply C;lia]. }
 destruct w as [|r];[lia|]. destruct (U r ltac:(lia)) as [[B V]|X];[|exact X].
 destruct (Y (S r) T) as [P D]. replace (S r-1)%nat with r in P by lia.
 pose proof (WbRobRetained.prefix _ _ _ _ (S r) L ltac:(lia)) as M.
 destruct (Frame.at_edge _ _ _ _ M) as [d H].
 rewrite (proj1 (running _ _ _ H (latched _ _ _ _ _ M P B V) D)) in G. discriminate.
Qed.
End PipelineLoadHeldMmHazard.
