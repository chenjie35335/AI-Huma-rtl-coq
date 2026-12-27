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
Module PipelineLoadHeldMmGates.
Lemma gates d st (H:observed d st):
 (flag st 194023=true -> flag st 271544=true) /\
 (flag st 194016=true -> flag st 194012=true) /\
 (flag st 271544=true -> flag st 194012=false).
Proof.
 assert (A194023:atwidth (L 194005 16 157) 1) by (vm_compute;repeat constructor;discriminate).
 assert (B194023:atwidth (L 194022 16 161) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194023:drives (L 194023 67 106) 1 (la (node 194005) (node 194022))) by (vm_compute;reflexivity).
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D194023
   (tap_bit _ _ H _ _ _ A194023) (tap_bit _ _ H _ _ _ B194023))) as X194023. cbv [id] in X194023.
 assert (A194005:atwidth (L 271544 874 292) 1) by (vm_compute;repeat constructor;discriminate).
 assert (B194005:atwidth (L 271542 874 290) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194005:drives (L 194005 16 157) 1 (la (node 271544) (node 271542))) by (vm_compute;reflexivity).
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D194005
   (tap_bit _ _ H _ _ _ A194005) (tap_bit _ _ H _ _ _ B194005))) as X194005. cbv [id] in X194005.
 assert (A194016:atwidth (L 194012 624 291) 1) by (vm_compute;repeat constructor;discriminate).
 assert (B194016:atwidth (L 194015 16 159) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194016:drives (L 194016 640 211) 1 (la (node 194012) (node 194015))) by (vm_compute;reflexivity).
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D194016
   (tap_bit _ _ H _ _ _ A194016) (tap_bit _ _ H _ _ _ B194016))) as X194016. cbv [id] in X194016.
 assert (A194012:atwidth (L 194001 67 101) 1) by (vm_compute;repeat constructor;discriminate).
 assert (B194012:atwidth (L 157122 621 1090) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194012:drives (L 194012 624 291) 1 (la (node 194001) (node 157122))) by (vm_compute;reflexivity).
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D194012
   (tap_bit _ _ H _ _ _ A194012) (tap_bit _ _ H _ _ _ B194012))) as X194012. cbv [id] in X194012.
 assert (A194001:atwidth (L 193999 16 153) 1) by (vm_compute;repeat constructor;discriminate).
 assert (B194001:atwidth (L 194000 16 154) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194001:drives (L 194001 67 101) 1 (la (node 193999) (node 194000))) by (vm_compute;reflexivity).
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D194001
   (tap_bit _ _ H _ _ _ A194001) (tap_bit _ _ H _ _ _ B194001))) as X194001. cbv [id] in X194001.
 assert (Inv:flag st 193999=negb (flag st 271544)).
 { apply ReadRoute.bit_value with (d:=d).
   assert (D:drives (L 193999 16 153) 1 (VExprUniOp VUniNot (node 271544))) by (vm_compute;reflexivity).
   apply (compute _ _ H _ _ _ _ _ _ D).
   pose proof (tap_bit _ _ H _ _ _ A194005) as T. cbv [id] in T.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. unfold PhysicalGuard.read in T.
   rewrite T. destruct (flag st 271544);reflexivity. }
 split;[rewrite X194023,X194005;intros U;exact (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ U))))|].
 split;[rewrite X194016;intros U;exact (proj1 (andb_prop _ _ U))|].
 rewrite X194012,X194001,Inv. intro U. rewrite U. reflexivity.
Qed.
End PipelineLoadHeldMmGates.
