From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExMulProducer HumaDutExMulRetire
 HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExAluGpr HumaDutExMulPermit
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath3 HumaDutExAluExecute3.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2 HumaDutExAluDispatch3
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul HumaDutStqFastTypeQBHeldPins HumaDutStqFastTypeQBHeldSlice HumaDutStqFastTypeQBHeldBridge HumaDutStqFastTypeQBHeldChain0 HumaDutStqFastTypeQBHeldChain1 HumaDutStqFastTypeQBHeldChain2 HumaDutStqFastTypeQBHeldChain3.
Module StqFastTypeQBHeldWidePins.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.

Import StqFastTypeQBHeldPins.

Section Lane0.
Import ExAluDispatch0.
Lemma stable0 st after : PrfEdge.timing st after -> flag st 52756=false ->
 StqFastTypeQBHeldBridge.latched st after StqFastTypeQBHeldChain0.leaves.
Proof.
 intros T N.
 destruct (retain0 _ _ T N) as (_&A&B&C&D&E&F&G&H&_).
 pose proof (StqFastTypeQBHeldSlice.latched _ _ path old fresh (ExAluEnable.fire port) T captured chosen N) as U.
 pose proof (U (ReadZero.L 236571 849 599) 63 32 ltac:(vm_compute;repeat constructor;discriminate)) as I.
 pose proof (U (ReadZero.L 236576 849 604) 225 32 ltac:(vm_compute;repeat constructor;discriminate)) as J.
 intros k K. cbn [StqFastTypeQBHeldChain0.leaves In] in K.
 repeat destruct K as [<-|K];try contradiction;first [exact A|exact B|exact C|exact D|exact E|exact F|exact G|exact H|exact I|exact J].
Qed.
End Lane0.

Section Lane1.
Import ExAluDispatch1.
Lemma stable1 st after : PrfEdge.timing st after -> flag st 52813=false ->
 StqFastTypeQBHeldBridge.latched st after StqFastTypeQBHeldChain1.leaves.
Proof.
 intros T N.
 destruct (retain1 _ _ T N) as (_&A&B&C&D&E&F&G&H&_).
 pose proof (StqFastTypeQBHeldSlice.latched _ _ path old fresh (ExAluEnable.fire port) T captured chosen N) as U.
 pose proof (U (ReadZero.L 236745 849 773) 63 32 ltac:(vm_compute;repeat constructor;discriminate)) as I.
 pose proof (U (ReadZero.L 236750 849 778) 225 32 ltac:(vm_compute;repeat constructor;discriminate)) as J.
 intros k K. cbn [StqFastTypeQBHeldChain1.leaves In] in K.
 repeat destruct K as [<-|K];try contradiction;first [exact A|exact B|exact C|exact D|exact E|exact F|exact G|exact H|exact I|exact J].
Qed.
End Lane1.

Section Lane2.
Import ExAluDispatch2.
Lemma stable2 st after : PrfEdge.timing st after -> flag st 52849=false ->
 StqFastTypeQBHeldBridge.latched st after StqFastTypeQBHeldChain2.leaves.
Proof.
 intros T N.
 destruct (retain2 _ _ T N) as (_&A&B&C&D&E&F&G&H&_).
 pose proof (StqFastTypeQBHeldSlice.latched _ _ path old fresh (ExAluEnable.fire port) T captured chosen N) as U.
 pose proof (U (ReadZero.L 236803 849 831) 63 32 ltac:(vm_compute;repeat constructor;discriminate)) as I.
 pose proof (U (ReadZero.L 236808 849 836) 225 32 ltac:(vm_compute;repeat constructor;discriminate)) as J.
 intros k K. cbn [StqFastTypeQBHeldChain2.leaves In] in K.
 repeat destruct K as [<-|K];try contradiction;first [exact A|exact B|exact C|exact D|exact E|exact F|exact G|exact H|exact I|exact J].
Qed.
End Lane2.

Section Lane3.
Import ExAluDispatch3.
Lemma stable3 st after : PrfEdge.timing st after -> flag st 52886=false ->
 StqFastTypeQBHeldBridge.latched st after StqFastTypeQBHeldChain3.leaves.
Proof.
 intros T N.
 destruct (retain3 _ _ T N) as (_&A&B&C&D&E&F&G&H&_).
 pose proof (StqFastTypeQBHeldSlice.latched _ _ path old fresh (ExAluEnable.fire port) T captured chosen N) as U.
 pose proof (U (ReadZero.L 236861 849 889) 63 32 ltac:(vm_compute;repeat constructor;discriminate)) as I.
 pose proof (U (ReadZero.L 236866 849 894) 225 32 ltac:(vm_compute;repeat constructor;discriminate)) as J.
 intros k K. cbn [StqFastTypeQBHeldChain3.leaves In] in K.
 repeat destruct K as [<-|K];try contradiction;first [exact A|exact B|exact C|exact D|exact E|exact F|exact G|exact H|exact I|exact J].
Qed.
End Lane3.

End StqFastTypeQBHeldWidePins.
