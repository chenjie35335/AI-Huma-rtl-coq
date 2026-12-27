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
Module PipelineLoadHeldMmEnv.
Import NativeStore.
Lemma pins init env s p:DutTrace.legal init env s p ->
 let st:=fst(s p) in
 flag st 194014=flag st 194012 && flag (env p) 9 /\
 flag st 194018=flag st 194014 && negb (flag st 157125).
Proof.
 intros M st. destruct (DutInput.at_edge _ _ _ _ M) as [d [H [I J]]]. fold st in H,I.
 assert (Row:row_at inputs 0 8=Some (RV.Eqn 9 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;reflexivity).
 assert (A:PhysicalGuard.read d st 9 (flag (env p) 9)).
 { destruct (J _ _ _ Row) as [v [B T]]. change (sfind 9 (env p)=value 1 v) in T.
   change (0<=v<2) in B. pose proof (eq_trans (I _ _ _ Row) T) as X.
   unfold flag,word. rewrite T. assert (v=0 \/ v=1) as [->| ->] by lia;exact X. }
 assert (D:drives (L 194014 640 210) 1 (la (node 194012) (node 9))) by (vm_compute;reflexivity).
 assert (W:atwidth (L 194012 624 291) 1) by (vm_compute;repeat constructor;discriminate).
 split;[exact (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D (tap_bit _ _ H _ _ _ W) A))|].
 assert (F:drives (L 194017 640 215) 1 (VExprUniOp VUniNot (node 157125))) by (vm_compute;reflexivity).
 assert (G:drives (L 194018 641 672) 1 (la (node 194014) (node 194017))) by (vm_compute;reflexivity).
 assert (B:PhysicalGuard.read d st 194017 (negb (flag st 157125))).
 { apply (compute _ _ H _ _ _ _ _ _ F).
   assert (K:atwidth (L 157125 624 292) 1) by (vm_compute;repeat constructor;discriminate).
   pose proof (tap_bit _ _ H _ _ _ K) as U. cbv [id] in U.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. unfold PhysicalGuard.read in U.
   rewrite U. destruct (flag st 157125);reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ G
   (tap_bit _ _ H _ _ _ (width_of _ _ _ D)) B)).
Qed.
End PipelineLoadHeldMmEnv.
