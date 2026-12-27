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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutGprPermit HumaDutGprOriginLink HumaDutGprOriginMatch.


From Huma Require Import HumaDutGrant HumaDutBankRead HumaDutCsrRead HumaDutLdEnable
 HumaDutModeNext HumaDutModeNextFlush HumaDutModeStep HumaDutTrapAgreement HumaDutTrapCases HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrSlots0 HumaDutCsr HumaDutModePolicy HumaDutCsrNormalMasks HumaDutCsrNormalFinal HumaDutCsrNormalInject HumaDutModeEvent HumaDutCsrAlias HumaDutBankRef HumaDutCsrReadonly HumaDutCsrSlots1 HumaDutCsrCommands HumaDutTransactions HumaDutCsrNormalMisaLink HumaDutCsrNormalPins HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4 HumaDutStoreRetirement HumaDutFenceNextEntry HumaDutFenceNextDenied HumaDutFence.
From Huma Require Import HumaDutParcels HumaDutWalkPorts HumaDutRefinement
 HumaDutPtwNextRefRecords HumaDutPtwNextIwalk HumaDutPtwNextLookupRecords HumaDutPtwNextItlb
 HumaDutPtwNextRetire HumaDutWalkNextIqRoute HumaDutWalkNextIqOrigin HumaDutWalkNextMode
 HumaDutWalkNextBareReply HumaDutPtwNextRecords.
From Huma Require Import HumaDutNormalBank HumaDutTrapNextSeip HumaDutCsrNormalAlias
 HumaDutSeip HumaDutCsrPrecise HumaDutCsrWrite HumaDutIrqCapture HumaDutIrqBits.
From Huma Require Import HumaDutCsrPathTerminal HumaDutCsrPathOrdinary HumaDutCsrPathCommand HumaDutRobDoneSpan
 HumaDutTrapNextEpc HumaDutTrapNextVector HumaDutTrapNextIrq HumaDutTrapNextAdmits.
Module CsrPathExact.
Import Sequential NormalBank PhysicalEvent CsrRoute.
Include CsrPathTerminal.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Theorem bridge : (terminal st i=true -> CsrNormalMasks.changed (env j) old=false) <-> required env s j i.
Proof.
 unfold required. fold old. pose proof (terminal_iff _ _ _ _ L E) as K. pose proof (previous_iff _ _ _ _ L E) as P. fold st i old in K. fold old in P. rewrite K,<-CsrPathOrdinary.stable,P. reflexivity.
Qed.
Import TrapNextIrq.
Theorem interrupt : CsrIrq.taken old=true ->
 (TrapNextAdmits.discipline s j \/ TrapNextAdmits.routes old (fst (replay s j)) (snd (replay s j))) ->
 (TrapNextAdmits.distinct (fst (replay s j)) \/ TrapNextAdmits.no_tie old) -> TrapNextVector.configured s j ->
 (PhysicalChecker.checked st <-> TrapNextEpc.aligned st /\ stable env s j).
Proof.
 intros T D N V. pose proof (previous_iff _ _ _ _ L E) as P. fold old in P. rewrite <-P.
 exact (TrapNextEpc.all_ports_iff _ _ _ _ L (StoreRetirement.active _ _ _ _ L E) T D N V).
Qed.
Hypothesis C:common old st i (fetch env s j i).
Lemma masks :
 (passes st 37 <-> required env s j i) /\ (passes st 51 <-> required env s j i).
Proof.
 rewrite <-bridge,<-CsrPathOrdinary.stable.
 exact (CsrPathOrdinary.masks _ _ _ _ L E C).
Qed.
Theorem all_ports :
 (forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> passes st n) ->
 Refinement.translation env s j i ->
 (PhysicalChecker.checked st <-> required env s j i).
Proof.
 intros Main Walk. rewrite <-bridge,<-CsrPathOrdinary.stable.
 exact (CsrPathOrdinary.all_ports _ _ _ _ L E C Main Walk).
Qed.
End Trace.
End CsrPathExact.

