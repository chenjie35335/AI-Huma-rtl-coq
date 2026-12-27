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
From Huma Require Import HumaDutPipelineLoadHeldMmLlc HumaDutPipelineLoadHeldMmBusEnd
 HumaDutPipelineLoadHeldMmFlush HumaDutPipelineLoadHeldMmReduce HumaDutPipelineLoadHeldMmBusZero.
Module PipelineLoadHeldMmBusClosed.
Lemma ids init env s j (L:DutTrace.legal init env s j) : PipelineLoadHeldMmBusEnd.ids s j.
Proof.
 intros k K. exact (PipelineLoadHeldMmLlc.id_zero _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) (proj1 K)).
Qed.
Theorem held init env s p:DutTrace.legal init env s (S(S p)) ->
 flag (fst(s(S(S p)))) 268369=true -> flag (fst(s p)) 194014=false ->
 flag (fst(s p)) 271549=false -> word (fst(s p)) 268488=0.
Proof.
 intro L. apply (PipelineLoadHeldMmBusZero.held _ _ _ _ L).
 intros k T. apply (ids _ _ _ _ L k). lia.
Qed.
Theorem remaining init env s j (L:DutTrace.legal init env s (S j)):
 PipelineLoadHeldMmFlush.remaining env s j.
Proof.
 exact (PipelineLoadHeldMmBusEnd.remaining _ _ _ _ L (ids _ _ _ _ (DutEdge.previous _ _ _ _ L))).
Qed.
Theorem checks init env s j (L:DutTrace.legal init env s (S j)):
 PipelineLoadHeldMmReduce.checks env s j <-> PipelineLoadHeldMmBusEnd.local_checks env s j.
Proof.
 exact (PipelineLoadHeldMmBusEnd.checks _ _ _ _ L (ids _ _ _ _ (DutEdge.previous _ _ _ _ L))).
Qed.
End PipelineLoadHeldMmBusClosed.
