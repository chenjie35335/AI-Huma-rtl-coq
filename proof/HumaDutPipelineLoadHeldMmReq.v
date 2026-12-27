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
From Huma Require Import HumaDutPipelineLoadHeldMmGates.
Module PipelineLoadHeldMmReq.
Definition code st:=if flag st 157114 then bitSlice (word st 129149) 135 138 else word st 249030.
Lemma load d st (H:observed d st):flag st 194016=true -> flag st 157125=false -> flag st 157072=false.
Proof.
 assert (A194012:atwidth (L 194001 67 101) 1) by (vm_compute;repeat constructor;discriminate).
 assert (B194012:atwidth (L 157122 621 1090) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194012:drives (L 194012 624 291) 1 (la (node 194001) (node 157122))) by (vm_compute;reflexivity).
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D194012
   (tap_bit _ _ H _ _ _ A194012) (tap_bit _ _ H _ _ _ B194012))) as X194012. cbv [id] in X194012.
 assert (A157125:atwidth (L 157122 621 1090) 1) by (vm_compute;repeat constructor;discriminate).
 assert (B157125:atwidth (L 157124 621 1092) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D157125:drives (L 157125 624 292) 1 (la (node 157122) (node 157124))) by (vm_compute;reflexivity).
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157125
   (tap_bit _ _ H _ _ _ A157125) (tap_bit _ _ H _ _ _ B157125))) as X157125. cbv [id] in X157125.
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
 assert (D:drives (L 157106 620 821) 1 (VExprCond (node 157072) (RV.lit 1 0) (node 157084))) by (vm_compute;reflexivity).
 assert (C:atwidth (L 157072 619 337) 1) by (vm_compute;repeat constructor;discriminate).
 assert (R:atwidth (L 157084 383 732) 1) by (vm_compute;repeat constructor;discriminate).
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) D (tap_bit _ _ H _ _ _ C)
   ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ R)) as M. cbv [id] in M.
 rewrite Inv in Y. unfold flag in Y. rewrite M in Y. destruct (flag st 157072);[discriminate Y|reflexivity].
Qed.
Lemma actual d st (H:observed d st):flag st 194016=true -> flag st 157125=false -> word st 157109=code st.
Proof.
 intros I V. pose proof (load d st H I V) as F.
 assert (C:atwidth (L 157072 619 337) 1) by (vm_compute;repeat constructor;discriminate).
 assert (R:atwidth (L 157086 573 412) 3) by (vm_compute;repeat constructor;discriminate).
 assert (B:atwidth (L 157114 381 565) 1) by (vm_compute;repeat constructor;discriminate).
 assert (E:atwidth (L 249030 857 963) 3) by (vm_compute;repeat constructor;discriminate).
 assert (X:proper 3 (t (L 157078 104 997) 166 52)) by (vm_compute;repeat constructor;discriminate).
 assert (Y:proper 3 (t (L 129149 570 629) 185 135)) by (vm_compute;repeat constructor;discriminate).
 assert (D:drives (L 157109 620 824) 3 (VExprCond (node 157072) (tap_expr 3 (t (L 157078 104 997) 166 52)) (node 157086))) by (vm_compute;reflexivity).
 assert (G:drives (L 157086 573 412) 3 (VExprCond (node 157114) (tap_expr 3 (t (L 129149 570 629) 185 135)) (node 249030))) by (vm_compute;reflexivity).
 pose proof (ExLoadResponse.conditional _ _ H _ 3 _ _ _ _ _ _ ltac:(lia) D (tap_bit _ _ H _ _ _ C)
   (good_tap _ _ H 3 _ ltac:(lia) X) (PhysicalPc.get _ _ H _ _ _ _ R)) as M.
 pose proof (ExLoadResponse.conditional _ _ H _ 3 _ _ _ _ _ _ ltac:(lia) G (tap_bit _ _ H _ _ _ B)
   (good_tap _ _ H 3 _ ltac:(lia) Y) (PhysicalPc.get _ _ H _ _ _ _ E)) as N.
 cbv [id] in M,N. rewrite M,F,N. reflexivity.
Qed.
End PipelineLoadHeldMmReq.
