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
From Huma Require Import HumaDutPipelineLoadHeldMmLive HumaDutPipelineLoadHeldMmReuse.
From Huma Require Import HumaDutPipelineLoadHeldMmRestart HumaDutPipelineLoadHeldMmHazard HumaDutPipelineLoadHeldMmRemoved.
From Huma Require Import HumaDutPipelineLoadHeldMmEvicted HumaDutPipelineLoadHeldMmDispatch HumaDutPipelineLoadHeldMmGrant.
From Huma Require Import HumaDutPipelineLoadHeldMmTag HumaDutPipelineLoadHeldMmOrdered.
From Huma Require Import HumaDutPipelineLoadHeldMmLate HumaDutLdOwnerHistory HumaDutNpcDeepLdArmed HumaDutNpcDeepLdArrival
 HumaDutNpcDeepLdIqGuard HumaDutNpcDeepLdIqOrigin HumaDutExLoadAgUpdate HumaDutNpcDeepLdGate.
Module PipelineLoadHeldMmGapTime.
Import PipelineLoadHeldMmLdq.
Lemma gap init env s y:DutTrace.legal init env s (S y) -> StqFastTypeQNoA.rv32im s (S y) -> (0<y)%nat ->
 flag (fst(s(S y))) 157114=true ->
 ExLoadAgUpdate.accepted (fst(s y)) (idx (fst(s(S y))))=true -> False.
Proof.
 intros L N P F V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (PipelineLoadHeldMmGrant.grant _ _ H F)) as Q.
 pose proof (PipelineLoadHeldMmWait.waiting _ _ H F) as St.
 set (q:=idx (fst(s(S y)))) in *.
 pose proof (DutEdge.previous _ _ _ _ L) as D.
 pose proof (NpcDeepLdArrival.prior _ _ _ _ _ D Q P V) as A.
 destruct (NpcDeepLdIqOrigin.find _ _ _ _ _ D A) as (k&m&B&J).
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N) as Na.
 pose proof (NpcDeepLdIqGuard.issued_once _ _ _ _ L (NpcDeepLdIqLsuBack.guards _ _ _ _ L Na) y ltac:(lia) _ Q A k m B J) as [_ X].
 pose proof (NpcDeepLdArmed.armed _ _ _ _ _ D Q X) as S0.
 destruct (ExLoadMux.frame _ _ _ _ D) as (e&O&R).
 assert (W0:NpcDeepLdKeep.writing (fst(s y)) q=false).
 { destruct (NpcDeepLdKeep.writing (fst(s y)) q) eqn:W;[|reflexivity].
   pose proof (NpcDeepLdResponse.response _ _ O q Q W) as U. unfold NpcDeepLdResponse.returning in U. rewrite S0 in U. discriminate. }
 destruct (NpcDeepLdKeep.early _ _ q O R Q ltac:(lia) W0) as [Y0 Y1]. rewrite V in Y1.
 assert (Busy:NpcDeepLdState.busy (fst(s(S y))) q=true).
 { unfold NpcDeepLdState.busy. unfold NpcDeepLdKeep.state in St. rewrite St;reflexivity. }
 pose proof (proj2 (NpcDeepLdState.step _ _ _ _ _ L Q Busy)) as E.
 change (NpcDeepLdKeep.state (fst(s(S y))) q=word (fst(s y)) (ReadZero.id (NpcDeepLdGate.incoming q))) in E.
 rewrite St,(NpcDeepLdFlush.forward _ _ O _ Q) in E. unfold NpcDeepLdFlush.value_in in E.
 rewrite (proj2 (proj2 (NpcDeepLdFlush.alive_reset _ _ O _ Q))),Y0,Y1 in E.
 destruct (NpcDeepLdFlush.replay (fst(s y)) q),(NpcDeepLdFlush.killed (fst(s y)) q),(LdOwnerUpdate.allocated (fst(s y)) q);discriminate.
Qed.
Lemma age init env s y o q:DutTrace.legal init env s (S y) -> StqFastTypeQNoA.rv32im s (S y) ->
 (o<y)%nat -> 0<=q<64 -> LdOwnerUpdate.allocated (fst(s o)) q=true ->
 ExLoadAgUpdate.accepted (fst(s y)) q=true -> (S o<y)%nat.
Proof.
 intros L N T Q U V.
 pose proof (DutEdge.previous _ _ _ _ L) as D.
 pose proof (NpcDeepLdArrival.prior _ _ _ _ _ D Q ltac:(lia) V) as A.
 destruct (NpcDeepLdIqOrigin.find _ _ _ _ _ D A) as (k&m&B&J).
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N) as Na.
 pose proof (NpcDeepLdIqGuard.issued_once _ _ _ _ L (NpcDeepLdIqLsuBack.guards _ _ _ _ L Na) y ltac:(lia) _ Q A k m B J) as [X _].
 apply LdOwnerHistory.most_recent in X as [_ [_ Y]].
 destruct J as [G _]. destruct (le_lt_dec o k);[lia|].
 rewrite (Y o ltac:(lia)) in U. discriminate.
Qed.
Import PipelineLoadHeldMmDispatch.
Import PipelineLoadHeldMmSplit PipelineLoadHeldMmHistory PipelineLoadHeldMmOwner PipelineLoadHeldMmUncRoute
 PipelineLoadHeldMmReduce PipelineLoadHeldMmLdq PipelineLoadHeldMmAxi PipelinePeripheral.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let n:=ExLoadRetire.robno old i.
Let op:=LoadHistory.key x.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Import PipelineLoadHeldMmLate.
Definition timed u t v q:=
 late s u t v q /\
 ((u+7<=t)%nat \/
 (idx (fst(s v))<>q /\ exists a,(u<a<t-1)%nat /\ PipelineLoadHeldMmTag.tagged s v a)).
Lemma bound u t v q:(t<=j)%nat -> late s u t v q -> timed u t v q.
Proof.
 intros B G. split;[exact G|].
 destruct G as (a&w&T&C&Last&Eq&Rem&O1&O2&Delay&Reason).
 pose proof (proj1 (proj2 Last)) as F.
 pose proof (WbRobRetained.prefix _ _ _ _ w L ltac:(lia)) as Mw.
 destruct (Frame.at_edge _ _ _ _ Mw) as [d H].
 pose proof (proj1 (PipelineLoadHeldMmGrant.grant _ _ H F)) as Q.
 destruct (le_lt_dec (u+7) t) as [Ok|Small];[left;exact Ok|right].
 assert (Impossible:~(flag (fst(s a)) 89879=true \/ idx (fst(s v))=q)).
 { intros Z. destruct (Delay Z) as (o&y&U&V&Alloc&Accept).
   pose proof (WbRobRetained.prefix _ _ _ _ (S y) Mw ltac:(lia)) as My.
   assert (Ny:StqFastTypeQNoA.rv32im s (S y)) by (intros z m B0;apply N;lia).
   pose proof (age _ _ _ _ o _ My Ny ltac:(lia) Q Alloc Accept) as A.
   assert (W:w=S y) by lia. subst w. exact (gap _ _ _ _ My Ny ltac:(lia) F Accept). }
 split;[tauto|exists a;split;[lia|tauto]].
Qed.
Definition remaining:=op<>8195 -> bitSlice x 7 12<>0 ->
 forall k b,ExLoadLast.final s j n k b -> let q:=ExLoadAgIssue.slot (fst(s k)) b in
 forall t,source s k q t -> let p:=(t-2)%nat in let d:=fst(s p) in
 flag d 194014=false -> flag d 271549=false -> forall u,issue s u p ->
 forall v,last s u v -> PipelineLoadHeldMmRestart.restart s u t v q -> timed u t v q -> let f:=PipelineLoadHeldMmUncFinal.field s v in
 narrow op f=false -> op<>3+4096*f -> valid op (convert f (word d 268488)).
Theorem exact:PipelineLoadHeldMmLate.remaining env s j <-> remaining.
Proof.
 split;intros C O Z k b Fin q t S0 p d A W u I v V Y G.
 - exact (C O Z k b Fin t S0 A W u I v V Y (proj1 G)).
 - refine (C O Z k b Fin t S0 A W u I v V Y (bound _ _ _ _ _ G)).
   destruct Fin as [K _]. destruct S0 as [_ S1].
   destruct (PipelineLoadWordMux.device (fst(s k)) q) eqn:D;[subst t;lia|].
   destruct S1 as [[T _] _]. lia.
Qed.
End Report.
End PipelineLoadHeldMmGapTime.
