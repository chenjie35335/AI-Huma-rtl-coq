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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutContNextSame HumaDutMatchSource HumaDutMatchFront
 HumaDutMatchFtqRead HumaDutPclenShared HumaDutMatchDiagJoint HumaDutMatchDiagVa
 HumaDutMatchDiagField HumaDutMatchDiagTrace HumaDutMatchDiagAll HumaDutStq HumaDutEnvironment.
From Huma Require Import HumaDutPipelineExtend HumaDutPipelineLanes
 HumaDutStqFastTypeQNoA HumaDutContAdjacent HumaDutFrontRetired HumaDutFrontPacket
 HumaDutFrontOrigin HumaDutFrontSweep HumaDutMatchFtqEdge HumaDutMatchDiag.
From Huma Require Import HumaDutPipelineAdjacent HumaDutPipelineAdjacentControl
 HumaDutPipelineAdjacentPredict HumaDutNpcDeepRecord HumaDutNpcNextOrigin HumaDutNpcNextBru
 HumaDutRobDoneGrant HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineAdjacentResolution HumaDutPipelineAdjacentSpan
 HumaDutPipelineAdjacentCursor.
From Huma Require Import HumaDutPipelineAdjacentPacket HumaDutPipelineAdjacentDirection
 HumaDutPipelineFrontDirection HumaDutPipelineAdjacentRank HumaDutNpcDeepJalWriteHistory
 HumaDutNpcDeepJalRead HumaDutMatchFtqOrigin.
From Huma Require Import HumaDutPipelineAdjacentBlock HumaDutPipelineAdjacentSeam HumaDutNpcDeepPorts.
From Huma Require Import HumaDutPipelineAdjacentBase HumaDutPipelineAdjacentHit.
From Huma Require Import HumaDutPipelineAdjacentAcross HumaDutPipelineAdjacentOrigin
 HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalIbRank HumaDutNpcDeepJalIbOrigin.
From Huma Require Import HumaDutPipelineAdjacentForecast HumaDutPipelineAdjacentEnd
 HumaDutPipelineAdjacentPlain HumaDutPipelineAdjacentCorrection HumaDutRobDonePhysical.
From Huma Require Import HumaDutPipelineAdjacentFlow HumaDutPipelineFrontSeq.
From Huma Require Import HumaDutFrontCount HumaDutPtabCount HumaDutMatchDecodeBus HumaDutCacheFlush.
From Huma Require Import HumaDutMatchFtqLogic HumaDutFaFlow HumaDutFaCount.
From Huma Require Import HumaDutStqWrite HumaDutPtabCredit.
Module PipelineFrontBpuPc.
Definition final_pc st:=StqWrite.cut (word st 279470) 37 32.
Definition stage1 st:=flag st 168237.
Definition override st:=flag st 168218.
Definition issue st:=flag st 168251.
Definition pc_d st:=if issue st then word st 328722 else
 if PtabCount.clear st then word st 158744 else
 if override st then final_pc st else
 if stage1 st then word st 328633 else word st 262134.
Section Pins.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Definition fin:=Tap 279470 76 (Some 37) 307 42.
Lemma decoded :
 word st 279179=(if PtabCount.clear st then (if issue st then word st 328722 else word st 158744)
 else if flag st 168249 then word st 328722 else
 if override st then final_pc st else if stage1 st then word st 328633 else word st 262134).
Proof.
 destruct (DutInput.at_edge _ _ _ _ L) as (d&H&U&V).
 assert (Z:forall k n,row_at inputs 2 n=Some (RV.Eqn k 32 false None (RV.resize 32 (RV.lit 1 0))) ->
    exists v, good d st 32 (node k) v).
 { intros k n T. destruct (V _ _ _ T) as [v [B E]]. exists v. split;[exact B|].
   exact (eq_trans (U _ _ _ T) E). }
 destruct (Z 367164 291%nat ltac:(vm_compute;reflexivity)) as [v367164 M367164].
 destruct (Z 367165 292%nat ltac:(vm_compute;reflexivity)) as [v367165 M367165].
 destruct (Z 367166 293%nat ltac:(vm_compute;reflexivity)) as [v367166 M367166].
 destruct (Z 367167 294%nat ltac:(vm_compute;reflexivity)) as [v367167 M367167].
 destruct (Z 367168 295%nat ltac:(vm_compute;reflexivity)) as [v367168 M367168].
 destruct (Z 367169 296%nat ltac:(vm_compute;reflexivity)) as [v367169 M367169].
 destruct (Z 367170 297%nat ltac:(vm_compute;reflexivity)) as [v367170 M367170].
 pose proof (LoadLogic.mux d st H 279180 355 591 32 168237 (node 328633) (node 262134) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 168237 352 463 ltac:(vm_compute;auto))
   (PhysicalPc.get d st H 328633 32 217 205 ltac:(vm_compute;auto)) (PhysicalPc.get d st H 262134 32 867 324 ltac:(vm_compute;auto))) as M279180.
 pose proof (LoadLogic.mux d st H 279182 356 422 32 168218 (node 367168) (node 279180) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 168218 335 492 ltac:(vm_compute;auto))
   M367168 M279180) as M279182.
 pose proof (LoadLogic.mux d st H 279183 357 420 32 158743 (node 367169) (node 279182) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 158743 14 108 ltac:(vm_compute;auto))
   M367169 M279182) as M279183.
 pose proof (LoadLogic.mux d st H 279184 358 407 32 168218 (tap_expr 32 fin) (node 279183) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 168218 335 492 ltac:(vm_compute;auto))
   (good_tap d st H 32 fin ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) M279183) as M279184.
 pose proof (LoadLogic.mux d st H 279185 359 170 32 158743 (node 367170) (node 279184) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 158743 14 108 ltac:(vm_compute;auto))
   M367170 M279184) as M279185.
 pose proof (LoadLogic.mux d st H 279186 360 174 32 158743 (node 158744) (node 279185) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 158743 14 108 ltac:(vm_compute;auto))
   (PhysicalPc.get d st H 158744 32 14 109 ltac:(vm_compute;auto)) M279185) as M279186.
 pose proof (LoadLogic.mux d st H 279174 361 12 32 168237 (node 328633) (node 279186) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 168237 352 463 ltac:(vm_compute;auto))
   (PhysicalPc.get d st H 328633 32 217 205 ltac:(vm_compute;auto)) M279186) as M279174.
 pose proof (LoadLogic.mux d st H 279175 365 310 32 168218 (node 367165) (node 279174) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 168218 335 492 ltac:(vm_compute;auto))
   M367165 M279174) as M279175.
 pose proof (LoadLogic.mux d st H 279176 378 382 32 158743 (node 367166) (node 279175) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 158743 14 108 ltac:(vm_compute;auto))
   M367166 M279175) as M279176.
 pose proof (LoadLogic.mux d st H 279177 380 557 32 168218 (tap_expr 32 fin) (node 279176) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 168218 335 492 ltac:(vm_compute;auto))
   (good_tap d st H 32 fin ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) M279176) as M279177.
 pose proof (LoadLogic.mux d st H 279178 382 54 32 158743 (node 367167) (node 279177) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 158743 14 108 ltac:(vm_compute;auto))
   M367167 M279177) as M279178.
 pose proof (LoadLogic.mux d st H 279172 504 398 32 168249 (node 328722) (node 279178) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 168249 358 406 ltac:(vm_compute;auto))
   (PhysicalPc.get d st H 328722 32 503 650 ltac:(vm_compute;auto)) M279178) as M279172.
 pose proof (LoadLogic.mux d st H 279173 504 795 32 158743 (node 367164) (node 279172) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 158743 14 108 ltac:(vm_compute;auto))
   M367164 M279172) as M279173.
 pose proof (LoadLogic.mux d st H 168276 504 397 32 168251 (node 328722) (node 158744) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 168251 359 167 ltac:(vm_compute;auto))
   (PhysicalPc.get d st H 328722 32 503 650 ltac:(vm_compute;auto)) (PhysicalPc.get d st H 158744 32 14 109 ltac:(vm_compute;auto))) as M168276.
 pose proof (LoadLogic.mux d st H 279179 507 68 32 158743 (node 168276) (node 279173) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 158743 14 108 ltac:(vm_compute;auto))
   M168276 M279173) as M279179.
 pose proof (MatchFtqBus.same d st _ _ _ M279179) as P.
 unfold PtabCount.clear,issue,override,stage1.
 destruct (flag st 158743),(flag st 168218),(flag st 168237);exact P.
Qed.
End Pins.
End PipelineFrontBpuPc.
