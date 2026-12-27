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
From Huma Require Import HumaDutPipelineFrontBpuPc HumaDutPipelineFrontRefetch.
Module PipelineFrontBpuControl.
Import PipelineFrontBpuPc PtabCredit MatchFront MatchDecodeBus.
Lemma pins d st:observed d st ->
 (override st=true -> r1 st=true) /\
 (stage1 st=true -> r0 st=true) /\
 (PtabCount.clear st=false -> issue st=flag st 168249 /\
   (issue st=true -> override st=false /\ stage1 st=false)).
Proof.
 intro H.
 pose proof (RobGrant.logical_not d st H 172945 57 326 158743 _ ltac:(vm_compute;reflexivity)
   (tap_bit d st H 158743 14 108 ltac:(vm_compute;auto))) as M172945.
 pose proof (CsrIrq.land d st H 168205 96 139 262258 172945 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit d st H 262258 867 448 ltac:(vm_compute;auto)) M172945) as M168205.
 pose proof (CsrIrq.land d st H 168218 335 492 168205 168217 _ _ ltac:(vm_compute;reflexivity)
   M168205 (tap_bit d st H 168217 330 423 ltac:(vm_compute;auto))) as M168218.
 pose proof (ReadRoute.bit_value _ _ _ _ M168218) as E168218.
 clear M168218. pose proof (tap_bit d st H 168218 335 492 ltac:(vm_compute;auto)) as M168218.
 pose proof (RobGrant.logical_not d st H 168220 339 847 168218 _ ltac:(vm_compute;reflexivity)
   M168218) as M168220.
 pose proof (CsrIrq.land d st H 168221 343 686 172945 168220 _ _ ltac:(vm_compute;reflexivity)
   M172945 M168220) as M168221.
 pose proof (CsrIrq.land d st H 168222 346 745 168221 262162 _ _ ltac:(vm_compute;reflexivity)
   M168221 (tap_bit d st H 262162 867 352 ltac:(vm_compute;auto))) as M168222.
 pose proof (CsrIrq.land d st H 168223 349 0 168222 161605 _ _ ltac:(vm_compute;reflexivity)
   M168222 (tap_bit d st H 161605 122 493 ltac:(vm_compute;auto))) as M168223.
 pose proof (CsrIrq.land d st H 168237 352 463 168223 168235 _ _ ltac:(vm_compute;reflexivity)
   M168223 (tap_bit d st H 168235 287 188 ltac:(vm_compute;auto))) as M168237.
 pose proof (ReadRoute.bit_value _ _ _ _ M168237) as E168237.
 clear M168237. pose proof (tap_bit d st H 168237 352 463 ltac:(vm_compute;auto)) as M168237.
 pose proof (RobGrant.logical_not d st H 168242 339 848 168218 _ ltac:(vm_compute;reflexivity)
   M168218) as M168242.
 pose proof (CsrIrq.land d st H 168243 343 687 172945 168242 _ _ ltac:(vm_compute;reflexivity)
   M172945 M168242) as M168243.
 pose proof (RobGrant.logical_not d st H 168245 355 589 168237 _ ltac:(vm_compute;reflexivity)
   M168237) as M168245.
 pose proof (CsrIrq.land d st H 168246 356 420 168243 168245 _ _ ltac:(vm_compute;reflexivity)
   M168243 M168245) as M168246.
 pose proof (CsrIrq.land d st H 168247 357 419 168246 158763 _ _ ltac:(vm_compute;reflexivity)
   M168246 (tap_bit d st H 158763 105 647 ltac:(vm_compute;auto))) as M168247.
 pose proof (CsrIrq.land d st H 168249 358 406 168247 168248 _ _ ltac:(vm_compute;reflexivity)
   M168247 (tap_bit d st H 168248 115 246 ltac:(vm_compute;auto))) as M168249.
 pose proof (ReadRoute.bit_value _ _ _ _ M168249) as E168249.
 clear M168249. pose proof (tap_bit d st H 168249 358 406 ltac:(vm_compute;auto)) as M168249.
 pose proof (CsrIrq.land d st H 168250 110 152 158763 158743 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit d st H 158763 105 647 ltac:(vm_compute;auto)) (tap_bit d st H 158743 14 108 ltac:(vm_compute;auto))) as M168250.
 pose proof (CsrIrq.lor d st H 168251 359 167 168249 168250 _ _ ltac:(vm_compute;reflexivity)
   M168249 M168250) as M168251.
 pose proof (ReadRoute.bit_value _ _ _ _ M168251) as E168251.
 clear M168251. pose proof (tap_bit d st H 168251 359 167 ltac:(vm_compute;auto)) as M168251.
 unfold override,issue,stage1,r0,r1,PtabCount.clear.
 split;[rewrite E168218;repeat rewrite andb_true_iff;tauto|].
 split;[rewrite E168237;repeat rewrite andb_true_iff;tauto|].
 intro C. rewrite E168251,C,andb_false_r,orb_false_r. split;[reflexivity|].
 rewrite E168249. repeat rewrite andb_true_iff. repeat rewrite negb_true_iff. tauto.
Qed.
Theorem pc init env s j:DutTrace.legal init env s (S j) -> powered (env j)=true ->
 word (cycle s (S j)) 262134=pc_d (cycle s j).
Proof.
 intros L P.
 rewrite (PipelineFrontRefetch.save _ _ _ _ 262134 867 324 277634 509 60 279179 507 68 L P
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 unfold cycle,pc_d. rewrite (PipelineFrontBpuPc.decoded _ _ _ _ K).
 destruct (PtabCount.clear _) eqn:C.
 - destruct (issue _);reflexivity.
 - now rewrite (proj1 (proj2 (proj2 (pins _ _ H)) C)).
Qed.
End PipelineFrontBpuControl.
