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
Module PipelineLoadHeldMmUnc.
Definition fires st:=flag st 157104=true /\ flag st 157106=true.
Lemma start d st (H:observed d st):flag st 194016=true -> flag st 157125=false -> fires st.
Proof.
 assert (W157104:atwidth (L 157104 620 820) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157124:atwidth (L 157124 621 1092) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194001:atwidth (L 194001 67 101) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W268371:atwidth (L 268371 871 1108) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D157122:drives (L 157122 621 1090) 1 (VExprBinOp VBinLAnd (op (L 268371 871 1108)) (op (L 157104 620 820)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157122) as W157122.
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157122
   (tap_bit _ _ H _ _ _ W268371) (tap_bit _ _ H _ _ _ W157104))) as X157122. cbv [id] in X157122.
 assert (D194012:drives (L 194012 624 291) 1 (VExprBinOp VBinLAnd (op (L 194001 67 101)) (op (L 157122 621 1090)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D194012) as W194012.
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D194012
   (tap_bit _ _ H _ _ _ W194001) (tap_bit _ _ H _ _ _ W157122))) as X194012. cbv [id] in X194012.
 assert (D157125:drives (L 157125 624 292) 1 (VExprBinOp VBinLAnd (op (L 157122 621 1090)) (op (L 157124 621 1092)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157125) as W157125.
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157125
   (tap_bit _ _ H _ _ _ W157122) (tap_bit _ _ H _ _ _ W157124))) as X157125. cbv [id] in X157125.
 intros Q Y. pose proof (proj1 (proj2 (PipelineLoadHeldMmGates.gates _ _ H)) Q) as A.
 rewrite X194012 in A. rewrite X157125,(proj2 (andb_prop _ _ A)) in Y.
 change (flag st 157124=false) in Y.
 assert (Inv:flag st 157124=negb (flag st 157106)).
 { apply ReadRoute.bit_value with (d:=d).
   assert (D:drives (L 157124 621 1092) 1 (VExprUniOp VUniNot (node 157106))) by (vm_compute;reflexivity).
   assert (W:atwidth (L 157106 620 821) 1) by (vm_compute;repeat constructor;discriminate).
   apply (compute _ _ H _ _ _ _ _ _ D).
   pose proof (tap_bit _ _ H _ _ _ W) as T. cbv [id] in T.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. unfold PhysicalGuard.read in T.
   rewrite T. destruct (flag st 157106);reflexivity. }
 rewrite Inv,negb_false_iff in Y. split;[|exact Y].
 rewrite X157122 in A. exact (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ A)))).
Qed.
Lemma prior d st (H:observed d st):fires st -> flag st 157114=false ->
 flag st 249033=true /\ flag st 249032=true.
Proof.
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
 intros [A B] N. unfold flag in B. rewrite X157106 in B.
 destruct (flag st 157072) eqn:S;[discriminate B|].
 rewrite X157084,N in B. split;[|exact B].
 rewrite X157104,orb_false_r,X157103 in A. apply andb_prop in A as [A _].
 unfold flag in A. rewrite X157095 in A.
 assert (T:flag st 157083=true).
 { destruct (flag st 89879);[|exact A].
   change (flag st 157094=true) in A. rewrite X157094,X157092,X157090 in A.
   exact (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ A)))))). }
 rewrite X157083,N,orb_false_r,X157082 in T. exact (proj1 (andb_prop _ _ T)).
Qed.
End PipelineLoadHeldMmUnc.
