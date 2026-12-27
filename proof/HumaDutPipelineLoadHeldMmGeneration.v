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
From Huma Require Import HumaDutPipelineLoadHeldMmHazard HumaDutPipelineLoadHeldMmGrant HumaDutPipelineLoadHeldMmOldest HumaDutPipelineLoadHeldMmRemoved
 HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqAgAge HumaDutNpcDeepLdIqGuard HumaDutNpcDeepLdWindow HumaDutNpcDeepLdAg.
From Huma Require Import HumaDutRobDoneHistory HumaDutNpcDeepTagUnited HumaDutFrontRetired
 HumaDutNpcDeepLdBrLive HumaDutNpcDeepLdBrPush HumaDutNpcDeepTagMarked HumaDutNpcDeepLdProtect
 HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQBOr HumaDutStqFastTypeQBTrace HumaDutStqFastTypeQPlain.
Module PipelineLoadHeldMmGeneration.
Import NpcDeepLdWindow WbRobRetained.
Lemma generation init env s t q:DutTrace.legal init env s (S t) -> StqFastTypeQPlain.no_atomic s (S t) ->
 (0<t)%nat -> 0<=q<64 -> present s q t=true ->
 exists k n i,(0<k<t)%nat /\ span s q t k /\ StqFastTypeQBBirth.branch env s t n k i /\
 NpcDeepLdCut.packet (fst(s k)) q=StqFastTypeQBOr.code (fst(s k)) i.
Proof.
 intros L N T Q B.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj2 (NpcDeepLdIqLsuBack.guards _ _ _ _ L N)) as Iso.
 pose proof (NpcDeepLdIqActiveAge.maintained _ _ _ _ _ L N Iso Q) as Act.
 set (n:=Z.to_nat (LdOwnerRead.index (fst(s t)) q)).
 assert (R:LdOwnerRead.index (fst(s t)) q=Z.of_nat n).
 { unfold n. rewrite Z2Nat.id;[reflexivity|]. unfold LdOwnerRead.index. apply Z.mod_pos_bound;lia. }
 destruct (NpcDeepLdBrLive.previous_generation _ _ _ _ q t n L ltac:(lia) Q ltac:(intros u U;apply Act;lia) B R) as (k&W&V&U).
 destruct (NpcDeepLdBrPush.origin_of _ _ _ _ _ _ _ P Q (recent _ _ _ _ W) R) as [i [A X]].
 pose proof (proj1 W) as K.
 pose proof (proj1 (powered _ _ _ _ _ (prefix _ _ _ _ (S k) P ltac:(lia)) Q (proj1 (proj2 W)))) as K0.
 exists k,n,i. split;[lia|split;[exact W|split;[|exact X]]].
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N (FrontRetired.pending _ _ _ _ L N))) as D.
 refine (NpcDeepTagMarked.source _ _ _ _ _ _ _ P ltac:(intros u E;apply D;lia) K A ltac:(intros u E;apply U;lia) _).
 split;[|exact V]. apply Nat2Z.inj_lt. rewrite <-R. unfold LdOwnerRead.index. change (word (fst(s t)) (LdOwnerRead.ff q 14) mod 128<128).
 apply Z.mod_pos_bound;lia.
Qed.
End PipelineLoadHeldMmGeneration.
