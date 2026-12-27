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
Module PipelineLoadHeldMmSurvive.
Import PipelineLoadHeldMmUnc PipelineLoadHeldMmLdq PipelineLoadHeldMmUncRoute.
Local Opaque NpcDeepLdGate.route.
Lemma alive d st q:observed d st -> fires st -> 0<=q<64 ->
 (if flag st 157114 then idx st else word st 249031)=q ->
 NpcDeepLdState.busy st q=true -> LdOwnerUpdate.allocated st q=false ->
 NpcDeepLdFlush.killed st q=false.
Proof.
 intros H [R S0] Q Eq B N.
 assert (W89879:atwidth (L 89879 287 110) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157072:atwidth (L 157072 619 337) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157081:atwidth (L 157081 42 373) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157089:atwidth (L 157089 384 198) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157091:atwidth (L 157091 565 54) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157093:atwidth (L 157093 565 55) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157102:atwidth (L 157102 579 914) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157114:atwidth (L 157114 381 565) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W249032:atwidth (L 249032 857 965) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W249033:atwidth (L 249033 857 966) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D157082:drives (L 157082 95 68) 1 (VExprBinOp VBinLAnd (op (L 249033 857 966)) (op (L 157081 42 373)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157082) as W157082.
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157082
   (tap_bit _ _ H _ _ _ W249033) (tap_bit _ _ H _ _ _ W157081))) as X157082. cbv [id] in X157082.
 assert (D157083:drives (L 157083 383 731) 1 (VExprBinOp VBinLOr (op (L 157082 95 68)) (op (L 157114 381 565)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157083) as W157083.
 pose proof (ReadRoute.bit_value _ _ _ _ (NpcDeepLdIqLsuSticky.logical_or _ _ _ _ _ _ _ H D157083
   (tap_bit _ _ H _ _ _ W157082) (tap_bit _ _ H _ _ _ W157114))) as X157083. cbv [id] in X157083.
 assert (D157090:drives (L 157090 386 180) 1 (VExprBinOp VBinLAnd (op (L 157083 383 731)) (op (L 157089 384 198)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157090) as W157090.
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157090
   (tap_bit _ _ H _ _ _ W157083) (tap_bit _ _ H _ _ _ W157089))) as X157090. cbv [id] in X157090.
 assert (D157092:drives (L 157092 568 513) 1 (VExprBinOp VBinLAnd (op (L 157090 386 180)) (op (L 157091 565 54)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157092) as W157092.
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157092
   (tap_bit _ _ H _ _ _ W157090) (tap_bit _ _ H _ _ _ W157091))) as X157092. cbv [id] in X157092.
 assert (D157094:drives (L 157094 570 630) 1 (VExprBinOp VBinLAnd (op (L 157092 568 513)) (op (L 157093 565 55)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157094) as W157094.
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157094
   (tap_bit _ _ H _ _ _ W157092) (tap_bit _ _ H _ _ _ W157093))) as X157094. cbv [id] in X157094.
 assert (D157095:drives (L 157095 573 413) 1 (VExprCond (node 89879) (node 157094) (node 157083))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157095) as W157095.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D157095 (tap_bit _ _ H _ _ _ W89879)
  (PhysicalPc.get _ _ H _ _ _ _ W157094) (PhysicalPc.get _ _ H _ _ _ _ W157083)) as X157095. cbv [id] in X157095.
 assert (D157103:drives (L 157103 585 140) 1 (VExprBinOp VBinLAnd (op (L 157095 573 413)) (op (L 157102 579 914)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157103) as W157103.
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157103
   (tap_bit _ _ H _ _ _ W157095) (tap_bit _ _ H _ _ _ W157102))) as X157103. cbv [id] in X157103.
 assert (D157104:drives (L 157104 620 820) 1 (VExprBinOp VBinLOr (op (L 157103 585 140)) (op (L 157072 619 337)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157104) as W157104.
 pose proof (ReadRoute.bit_value _ _ _ _ (NpcDeepLdIqLsuSticky.logical_or _ _ _ _ _ _ _ H D157104
   (tap_bit _ _ H _ _ _ W157103) (tap_bit _ _ H _ _ _ W157072))) as X157104. cbv [id] in X157104.
 assert (D157084:drives (L 157084 383 732) 1 (VExprCond (node 157114) (RV.lit 1 1) (node 249032))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157084) as W157084.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 _ ltac:(lia) D157084 (tap_bit _ _ H _ _ _ W157114)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ W249032)) as X157084. cbv [id] in X157084.
 assert (D157106:drives (L 157106 620 821) 1 (VExprCond (node 157072) (RV.lit 1 0) (node 157084))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157106) as W157106.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) D157106 (tap_bit _ _ H _ _ _ W157072)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ W157084)) as X157106. cbv [id] in X157106.
 assert (W129143:atwidth (L 129143 541 200) 6) by (vm_compute;repeat constructor;discriminate).
 assert (W249031:atwidth (L 249031 857 964) 6) by (vm_compute;repeat constructor;discriminate).
 assert (D157087:drives (L 157087 551 257) 6 (VExprCond (node 157114) (node 129143) (node 249031))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157087) as W157087.
 pose proof (ExLoadResponse.conditional _ _ H _ 6 _ _ _ _ _ _ ltac:(lia) D157087 (tap_bit _ _ H _ _ _ W157114)
  (PhysicalPc.get _ _ H _ _ _ _ W129143) (PhysicalPc.get _ _ H _ _ _ _ W249031)) as X157087. cbv [id] in X157087.
 assert (W157101:atwidth (L 157101 577 508) 1) by (vm_compute;repeat constructor;discriminate).
 assert (Inv157102:flag st 157102=negb (flag st 157101)).
 { apply ReadRoute.bit_value with (d:=d).
   assert (D:drives (L 157102 579 914) 1 (VExprUniOp VUniNot (node 157101))) by (vm_compute;reflexivity).
   apply (compute _ _ H _ _ _ _ _ _ D).
   pose proof (tap_bit _ _ H _ _ _ W157101) as T. cbv [id] in T.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. unfold PhysicalGuard.read in T.
   rewrite T. destruct (flag st 157101);reflexivity. }
 assert (Inv157089:flag st 157089=negb (flag st 157084)).
 { apply ReadRoute.bit_value with (d:=d).
   assert (D:drives (L 157089 384 198) 1 (VExprUniOp VUniNot (node 157084))) by (vm_compute;reflexivity).
   apply (compute _ _ H _ _ _ _ _ _ D).
   pose proof (tap_bit _ _ H _ _ _ W157084) as T. cbv [id] in T.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. unfold PhysicalGuard.read in T.
   rewrite T. destruct (flag st 157084);reflexivity. }
 assert (W236994:atwidth (L 236994 849 1022) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157097:atwidth (L 157097 565 56) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157099:atwidth (L 157099 568 514) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D157096:drives (L 157096 575 307) 1 (la (node 236994) (node 157095))) by (vm_compute;reflexivity).
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157096
   (tap_bit _ _ H _ _ _ W236994) (tap_bit _ _ H _ _ _ W157095))) as X157096. cbv [id] in X157096.
 pose proof (width_of _ _ _ D157096) as W157096.
 assert (D157100:drives (L 157100 570 631) 1 (VExprCond (node 157084) (node 157097) (node 157099))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157100) as W157100.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D157100 (tap_bit _ _ H _ _ _ W157084)
   (PhysicalPc.get _ _ H _ _ _ _ W157097) (PhysicalPc.get _ _ H _ _ _ _ W157099)) as X157100. cbv [id] in X157100.
 assert (D157101:drives (L 157101 577 508) 1 (la (node 157096) (node 157100))) by (vm_compute;reflexivity).
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157101
   (tap_bit _ _ H _ _ _ W157096) (tap_bit _ _ H _ _ _ W157100))) as X157101. cbv [id] in X157101.
 unfold flag in S0. rewrite X157106 in S0. destruct (flag st 157072) eqn:F;[discriminate S0|].
 change (flag st 157084=true) in S0.
 rewrite X157104,orb_false_r,X157103 in R. destruct (andb_prop _ _ R) as [V K].
 assert (U:flag st 89879=false).
 { unfold flag in V. rewrite X157095 in V. destruct (flag st 89879);[|reflexivity].
   change (flag st 157094=true) in V. rewrite X157094,X157092,X157090,Inv157089,S0,andb_false_r in V. discriminate V. }
 destruct (NpcDeepLdFlush.killed st q) eqn:G;[|reflexivity].
 destruct (PipelineLoadHeldMmDead.dead _ _ _ H Q B N G) as [X|[Y X]];[rewrite U in X;discriminate X|].
 pose proof (PipelineLoadHeldMmDead.tested _ _ H) as T. unfold idx in Eq. rewrite X157087,Eq,X in T.
 assert (Z:flag st 157100=true).
 { unfold flag. rewrite X157100,S0. exact T. }
 rewrite Inv157102,X157101,X157096,Y,V,Z in K. discriminate K.
Qed.
End PipelineLoadHeldMmSurvive.
