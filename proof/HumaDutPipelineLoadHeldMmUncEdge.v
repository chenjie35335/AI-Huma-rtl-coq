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
Module PipelineLoadHeldMmUncEdge.
Lemma step init env s p:DutTrace.legal init env s (S p) ->
 let st:=fst(s p) in let z:=fst(s(S p)) in
 flag z 249033=true -> flag z 249032=true ->
 (0<p)%nat /\ flag st 157104=true /\ flag st 157106=true /\ word z 249030=word st 157109.
Proof.
 intros L st z. pose proof (DutEdge.previous _ _ _ _ L) as M.
 destruct (DutInput.at_edge _ _ _ _ M) as [g [H [I J]]]. fold st in H,I.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [V E]].
 assert (Run:ev g st (node 2)=value 1 (Z.b2z (MatchDecodeBus.powered (env p)))).
 { destruct (J _ _ _ Retire.reset_row) as [v [B T]]. change (sfind 2 (env p)=value 1 v) in T.
   change (0<=v<2) in B. pose proof (eq_trans (I _ _ _ Retire.reset_row) T) as X.
   unfold MatchDecodeBus.powered,flag,word. rewrite T.
   assert (v=0 \/ v=1) as [->| ->] by lia;exact X. }
 assert (W157072:atwidth (ReadZero.L 157072 619 337) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157104:atwidth (ReadZero.L 157104 620 820) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157109:atwidth (ReadZero.L 157109 620 824) 3) by (vm_compute;repeat constructor;discriminate).
 assert (W157114:atwidth (ReadZero.L 157114 381 565) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W249030:atwidth (ReadZero.L 249030 857 963) 3) by (vm_compute;repeat constructor;discriminate).
 assert (W249032:atwidth (ReadZero.L 249032 857 965) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D157110:drives (ReadZero.L 157110 620 825) 1 (VExprBinOp VBinLOr (op (ReadZero.L 157114 381 565)) (op (ReadZero.L 157072 619 337)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157110) as W157110.
 pose proof (ReadRoute.bit_value _ _ _ _ (NpcDeepLdIqLsuSticky.logical_or _ _ _ _ _ _ _ H D157110
   (tap_bit _ _ H _ _ _ W157114) (tap_bit _ _ H _ _ _ W157072))) as X157110. cbv [id] in X157110.
 assert (D157084:drives (ReadZero.L 157084 383 732) 1 (VExprCond (node 157114) (RV.lit 1 1) (node 249032))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157084) as W157084.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 _ ltac:(lia) D157084 (tap_bit _ _ H _ _ _ W157114)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ W249032)) as X157084. cbv [id] in X157084.
 assert (D157106:drives (ReadZero.L 157106 620 821) 1 (VExprCond (node 157072) (RV.lit 1 0) (node 157084))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157106) as W157106.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) D157106 (tap_bit _ _ H _ _ _ W157072)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ W157084)) as X157106. cbv [id] in X157106.
 assert (D332331:drives (ReadZero.L 332331 621 1091) 1 (VExprCond (node 2) (node 157104) (RV.lit 1 0))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D332331) as W332331.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ (MatchDecodeBus.powered (env p)) _ 0 ltac:(lia) D332331 Run
  (PhysicalPc.get _ _ H _ _ _ _ W157104) ltac:(split;[lia|reflexivity])) as X332331. cbv [id] in X332331.
 assert (D332330:drives (ReadZero.L 332330 621 1096) 1 (VExprCond (node 157110) (node 157106) (node 249032))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D332330) as W332330.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D332330 (tap_bit _ _ H _ _ _ W157110)
  (PhysicalPc.get _ _ H _ _ _ _ W157106) (PhysicalPc.get _ _ H _ _ _ _ W249032)) as X332330. cbv [id] in X332330.
 assert (D332325:drives (ReadZero.L 332325 621 1093) 3 (VExprCond (node 157110) (node 157109) (node 249030))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D332325) as W332325.
 pose proof (ExLoadResponse.conditional _ _ H _ 3 _ _ _ _ _ _ ltac:(lia) D332325 (tap_bit _ _ H _ _ _ W157110)
  (PhysicalPc.get _ _ H _ _ _ _ W157109) (PhysicalPc.get _ _ H _ _ _ _ W249030)) as X332325. cbv [id] in X332325.
 assert (F249033:Capture.ff 1 (direct (ReadZero.L 249033 857 966) 1) (direct (ReadZero.L 332331 621 1091) 1)) by (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ V E _ _ _ F249033) as Y249033.
 change (word z 249033=word st 332331) in Y249033.
 assert (F249032:Capture.ff 1 (direct (ReadZero.L 249032 857 965) 1) (direct (ReadZero.L 332330 621 1096) 1)) by (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ V E _ _ _ F249032) as Y249032.
 change (word z 249032=word st 332330) in Y249032.
 assert (F249030:Capture.ff 3 (direct (ReadZero.L 249030 857 963) 3) (direct (ReadZero.L 332325 621 1093) 3)) by (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ V E _ _ _ F249030) as Y249030.
 change (word z 249030=word st 332325) in Y249030.
 unfold flag at 1 2. rewrite Y249033,Y249032,Y249030,X332331,X332330,X332325.
 destruct (MatchDecodeBus.powered (env p)) eqn:P;[|discriminate].
 intros R W. split;[exact (PipelineLoadHeldMmHistory.positive _ _ _ _ M P)|].
 split;[exact R|]. destruct (flag st 157110) eqn:D;[split;[exact W|reflexivity]|].
 symmetry in X157110. apply orb_false_iff in X157110 as [A B].
 split;[unfold flag;rewrite X157106,B,X157084,A;exact W|].
 assert (C:drives (ReadZero.L 157109 620 824) 3 (VExprCond (node 157072) (tap_expr 3 (t (ReadZero.L 157078 104 997) 166 52)) (node 157086))) by (vm_compute;reflexivity).
 assert (K:drives (ReadZero.L 157086 573 412) 3 (VExprCond (node 157114) (tap_expr 3 (t (ReadZero.L 129149 570 629) 185 135)) (node 249030))) by (vm_compute;reflexivity).
 assert (X:proper 3 (t (ReadZero.L 157078 104 997) 166 52)) by (vm_compute;repeat constructor;discriminate).
 assert (Y:proper 3 (t (ReadZero.L 129149 570 629) 185 135)) by (vm_compute;repeat constructor;discriminate).
 pose proof (ExLoadResponse.conditional _ _ H _ 3 _ _ _ _ _ _ ltac:(lia) C (tap_bit _ _ H _ _ _ W157072)
   (good_tap _ _ H 3 _ ltac:(lia) X) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ K))) as J0.
 pose proof (ExLoadResponse.conditional _ _ H _ 3 _ _ _ _ _ _ ltac:(lia) K (tap_bit _ _ H _ _ _ W157114)
   (good_tap _ _ H 3 _ ltac:(lia) Y) (PhysicalPc.get _ _ H _ _ _ _ W249030)) as J1.
 cbv [id] in J0,J1. rewrite J0,B,J1,A. reflexivity.
Qed.
End PipelineLoadHeldMmUncEdge.
