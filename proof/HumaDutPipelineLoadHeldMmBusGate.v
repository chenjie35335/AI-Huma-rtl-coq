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
From Huma Require Import HumaDutPipelineLoadHeldMmGates HumaDutPipelineLoadHeldMmLatch
 HumaDutPipelineLoadHeldMmBusy HumaDutPipelineLoadHeldMmDone HumaDutPipelineLoadHeldMmClock HumaDutStore.
From Huma Require Import HumaDutPipelineLoadHeldMmHistory HumaDutCapture.
Import NativeStore NpcDeepLdIqS2Record.
Module PipelineLoadHeldMmBusGate.
Lemma wires d st (H:observed d st):
 (flag st 194023=true -> flag st 271549=false -> flag st 271542=true /\ flag st 268383=true) /\
 (flag st 194021=true -> flag st 271549=false -> flag st 268382=true) /\
 (flag st 271544=true -> flag st 271542=true -> flag st 271549=false -> flag st 194044=true) /\
 (flag st 199079=true -> flag st 268490=true) /\ flag st 199071=flag st 194619.
Proof.
 assert (W194005:atwidth (L 194005 16 157) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194022:atwidth (L 194022 16 161) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194023:drives (L 194023 67 106) 1 (VExprBinOp VBinLAnd (node 194005) (node 194022))) by (vm_compute;reflexivity).
 assert (X194023:flag st 194023=flag st 194005 && flag st 194022).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194023).
   pose proof (tap_bit _ _ H _ _ _ W194005) as T194005. cbv [id] in T194005. unfold PhysicalGuard.read in T194005.
   pose proof (tap_bit _ _ H _ _ _ W194022) as T194022. cbv [id] in T194022. unfold PhysicalGuard.read in T194022.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T194005,T194022. destruct (flag st 194005),(flag st 194022);reflexivity. }
 assert (W271544:atwidth (L 271544 874 292) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W271542:atwidth (L 271542 874 290) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194005:drives (L 194005 16 157) 1 (VExprBinOp VBinLAnd (node 271544) (node 271542))) by (vm_compute;reflexivity).
 assert (X194005:flag st 194005=flag st 271544 && flag st 271542).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194005).
   pose proof (tap_bit _ _ H _ _ _ W271544) as T271544. cbv [id] in T271544. unfold PhysicalGuard.read in T271544.
   pose proof (tap_bit _ _ H _ _ _ W271542) as T271542. cbv [id] in T271542. unfold PhysicalGuard.read in T271542.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T271544,T271542. destruct (flag st 271544),(flag st 271542);reflexivity. }
 assert (W271549:atwidth (L 271549 874 297) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W268387:atwidth (L 268387 871 1124) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W268383:atwidth (L 268383 871 1120) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194022:drives (L 194022 16 161) 1 (VExprCond (node 271549) (node 268387) (node 268383))) by (vm_compute;reflexivity).
 assert (X194022:flag st 194022=(if flag st 271549 then flag st 268387 else flag st 268383)).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194022).
   pose proof (tap_bit _ _ H _ _ _ W271549) as T271549. cbv [id] in T271549. unfold PhysicalGuard.read in T271549.
   pose proof (tap_bit _ _ H _ _ _ W268387) as T268387. cbv [id] in T268387. unfold PhysicalGuard.read in T268387.
   pose proof (tap_bit _ _ H _ _ _ W268383) as T268383. cbv [id] in T268383. unfold PhysicalGuard.read in T268383.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T271549,T268387,T268383. destruct (flag st 271549),(flag st 268387),(flag st 268383);reflexivity. }
 assert (W194003:atwidth (L 194003 67 103) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194020:atwidth (L 194020 16 160) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194021:drives (L 194021 102 491) 1 (VExprBinOp VBinLAnd (node 194003) (node 194020))) by (vm_compute;reflexivity).
 assert (X194021:flag st 194021=flag st 194003 && flag st 194020).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194021).
   pose proof (tap_bit _ _ H _ _ _ W194003) as T194003. cbv [id] in T194003. unfold PhysicalGuard.read in T194003.
   pose proof (tap_bit _ _ H _ _ _ W194020) as T194020. cbv [id] in T194020. unfold PhysicalGuard.read in T194020.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T194003,T194020. destruct (flag st 194003),(flag st 194020);reflexivity. }
 assert (W268386:atwidth (L 268386 871 1123) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W268382:atwidth (L 268382 871 1119) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194020:drives (L 194020 16 160) 1 (VExprCond (node 271549) (node 268386) (node 268382))) by (vm_compute;reflexivity).
 assert (X194020:flag st 194020=(if flag st 271549 then flag st 268386 else flag st 268382)).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194020).
   pose proof (tap_bit _ _ H _ _ _ W271549) as T271549. cbv [id] in T271549. unfold PhysicalGuard.read in T271549.
   pose proof (tap_bit _ _ H _ _ _ W268386) as T268386. cbv [id] in T268386. unfold PhysicalGuard.read in T268386.
   pose proof (tap_bit _ _ H _ _ _ W268382) as T268382. cbv [id] in T268382. unfold PhysicalGuard.read in T268382.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T271549,T268386,T268382. destruct (flag st 271549),(flag st 268386),(flag st 268382);reflexivity. }
 assert (W194008:atwidth (L 194008 67 105) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194044:drives (L 194044 102 493) 1 (VExprBinOp VBinBAnd (RV.lit 1 1) (node 194008))) by (vm_compute;reflexivity).
 assert (X194044:flag st 194044=flag st 194008).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194044).
   pose proof (tap_bit _ _ H _ _ _ W194008) as T194008. cbv [id] in T194008. unfold PhysicalGuard.read in T194008.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T194008. destruct (flag st 194008);reflexivity. }
 assert (W194007:atwidth (L 194007 16 158) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194008:drives (L 194008 67 105) 1 (VExprBinOp VBinLAnd (node 194005) (node 194007))) by (vm_compute;reflexivity).
 assert (X194008:flag st 194008=flag st 194005 && flag st 194007).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194008).
   pose proof (tap_bit _ _ H _ _ _ W194005) as T194005. cbv [id] in T194005. unfold PhysicalGuard.read in T194005.
   pose proof (tap_bit _ _ H _ _ _ W194007) as T194007. cbv [id] in T194007. unfold PhysicalGuard.read in T194007.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T194005,T194007. destruct (flag st 194005),(flag st 194007);reflexivity. }
 assert (D194007:drives (L 194007 16 158) 1 (VExprUniOp VUniNot (node 271549))) by (vm_compute;reflexivity).
 assert (X194007:flag st 194007=negb (flag st 271549)).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194007).
   pose proof (tap_bit _ _ H _ _ _ W271549) as T271549. cbv [id] in T271549. unfold PhysicalGuard.read in T271549.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T271549. destruct (flag st 271549);reflexivity. }
 assert (W268490:atwidth (L 268490 871 1227) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W199078:atwidth (L 199078 509 99) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D199079:drives (L 199079 511 139) 1 (VExprBinOp VBinLAnd (node 268490) (node 199078))) by (vm_compute;reflexivity).
 assert (X199079:flag st 199079=flag st 268490 && flag st 199078).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D199079).
   pose proof (tap_bit _ _ H _ _ _ W268490) as T268490. cbv [id] in T268490. unfold PhysicalGuard.read in T268490.
   pose proof (tap_bit _ _ H _ _ _ W199078) as T199078. cbv [id] in T199078. unfold PhysicalGuard.read in T199078.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T268490,T199078. destruct (flag st 268490),(flag st 199078);reflexivity. }
 assert (W194619:atwidth (L 194619 502 812) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W199070:atwidth (L 199070 503 702) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D199071:drives (L 199071 504 447) 1 (VExprCond (RV.lit 1 1) (node 194619) (node 199070))) by (vm_compute;reflexivity).
 assert (X199071:flag st 199071=flag st 194619).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D199071).
   pose proof (tap_bit _ _ H _ _ _ W194619) as T194619. cbv [id] in T194619. unfold PhysicalGuard.read in T194619.
   pose proof (tap_bit _ _ H _ _ _ W199070) as T199070. cbv [id] in T199070. unfold PhysicalGuard.read in T199070.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T194619,T199070. destruct (flag st 194619),(flag st 199070);reflexivity. }
 rewrite X194023,X194022,X194005,X194021,X194020,X194044,X194008,X194005,X194007,X199079,X199071.
 clear - st. split.
 - intros A B. rewrite B in A. apply andb_prop in A as [Y X]. exact (conj (proj2 (andb_prop _ _ Y)) X).
 - split.
   + intros A B. rewrite B in A. exact (proj2 (andb_prop _ _ A)).
   + split;[intros A B C;rewrite A,B,C;reflexivity|].
     split;[intros A;exact (proj1 (andb_prop _ _ A))|reflexivity].
Qed.
End PipelineLoadHeldMmBusGate.
