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
From Huma Require Import HumaDutPipelineLoadHeldMmUncFinal HumaDutPipelineLoadHeldMmUncRoute.
From Huma Require Import HumaDutPipelineLoadHeldMmGap HumaDutPipelineLoadPortFree
 HumaDutPipelineLoadBundle HumaDutPipelineLoadDeliveryExact HumaDutPipelineFiltered
 HumaDutPipelineStable HumaDutPipelineLoadLocal HumaDutPipelineLoadFlushPorts
 HumaDutChecker HumaDutCsrEvent HumaDutCsrIrq HumaDutIrqExact.
Module PipelineLoadHeldMmFault.
Import PipelineLoadHeldMmGap.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun a m T=>N0 a m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Lemma report:PipelineLoadPortFree.returned env s j <->
 ~PipelineLoadSplit.gap env s j /\ ~gap env s j /\ remaining env s j.
Proof.
 rewrite (PipelineLoadSplit.exact env s j),(PipelineLoadHeldMmExact.exact _ _ _ _ L),
   (PipelineLoadHeldMmReduce.exact _ _ _ _ L E N0 Tr K),
   (PipelineLoadHeldMmUncFinal.exact _ _ _ _ L E N0 Tr K),split_fields. reflexivity.
Qed.
Theorem data69 (A:CsrIrq.arbitration old st) (Addr:PipelineLoadField.address env s j):
 PhysicalEvent.passes st 69 <-> ~PipelineLoadSplit.gap env s j /\ ~gap env s j /\ remaining env s j.
Proof.
 pose proof (PipelineLoadLocal.kind _ _ _ _ L E N0 Tr
  (proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A)) K) as Y.
 rewrite <- report,<- (PipelineLoadPortFree.combined _ _ _ _ L E N0 Tr A K Addr).
 unfold st. rewrite (PipelineLoadFlushPorts.data _ _ _ _ L E N Tr A K Y).
 split;[exact (PipelineLoadDeliveryExact.necessary _ _ _ _ L E N0 Tr A K)|
 exact (PipelineLoadDeliveryExact.sufficient _ _ _ _ L E N0 Tr A K Addr)].
Qed.
Theorem failed:gap env s j -> ~PhysicalChecker.checked st.
Proof.
 intros G C.
 assert (P:PipelineLoadBundle.ports s j).
 { intros m B. exact (PipelineStable.checker_port _ m C ltac:(lia)). }
 destruct (proj1 (PipelineLoadBundle.exact _ _ _ _ L E N0 Tr K) P) as [A O].
 destruct (proj2 (PipelineFiltered.load _ _ _ _ L E N0 Tr A K) O) as [F V].
 pose proof (PipelineLoadDeliveryExact.necessary _ _ _ _ L E N0 Tr A K V) as D.
 pose proof (proj1 (PipelineLoadPortFree.combined _ _ _ _ L E N0 Tr A K (proj1 F)) D) as R.
 exact (proj1 (proj2 (proj1 report R)) G).
Qed.
End Report.
End PipelineLoadHeldMmFault.
