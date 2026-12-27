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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataPrf HumaDutStqDataSelect HumaDutReadZero
  HumaDutArb HumaDutArbGate HumaDutArbMerge HumaDutArbMarks HumaDutArbEnable.
Import ReadZero Arb StqDataSelect.
From Huma Require Import HumaDutStqDataPath HumaDutReadRoute.
Import StqDataPath ArbMarks.
From Huma Require Import HumaDutStqDataStage HumaDutStqDataSource HumaDutStqDataForward HumaDutStqDataMerge HumaDutStqDataIssue
 HumaDutStqDataLive HumaDutStqDataProducer HumaDutStqDataResolve HumaDutArbReplay.
Import StqDataMerge StqDataForward.
From Huma Require Import HumaDutArbHistory HumaDutPrf HumaDutPrfBank HumaDutStqDataWitness.
From Huma Require Import HumaDutArbInteger HumaDutArbResults HumaDutArbExec HumaDutArbIssue
  HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobExclusive HumaDutWbRobReply
  HumaDutStqDataTag HumaDutStqDataMatchTag HumaDutStqDataVersion.
Import LoadLogic.
From Huma Require Import HumaDutStqFastGate HumaDutStqFastDiv HumaDutExMulResult
 HumaDutExAluPath0 HumaDutExAluPath1 HumaDutExAluPath2 HumaDutExAluPath3 HumaDutExAluPath4 HumaDutExAluPath5.
From Huma Require Import HumaDutStqFastPath HumaDutStqFastTypeQBFwdRoute HumaDutStqFastTypeQBFwdSafe HumaDutStqFastTypeQBFwdM HumaDutStqFastTypeQBFwdIssued HumaDutStateNextProducer.
Module StqFastTypeQBFwdFree.
Import StqFastGate.

Import StqFastTypeQBFwdRoute StqFastTypeQBFwdM.
Definition selected st a := forall i, (4<=i<27)%nat ->
 StqDataMerge.hit st a (feed i)=true -> priority st i.
Theorem reduce d st a :
 observed d st -> flag st 89879=false -> selected st a -> eligible st a.
Proof.
 intros H F P. apply (StqFastTypeQBFwdSafe.trim _ _ _ H).
 intros i N T. split;[exact (P _ N T)|]. intros S R.
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { exact (div1 _ _ H F R (grant19 _ _ _ H T)). }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { exact (mul2 _ _ H F R (grant21 _ _ _ H T)). }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { exact (div0 _ _ H F R (grant23 _ _ _ H T)). }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { exact (mul0 _ _ H F R (grant26 _ _ _ H T)). }
 lia.
Qed.
Theorem issued d st a c :
 observed d st -> flag st PhysicalGuard.running=true -> flag st 89879=false ->
 selected st a -> In c live_producers -> StqDataMerge.hit st a c=true ->
 exists n, StateNextProducer.int_result st n a (StqDataMerge.read st 32 (x c)).
Proof.
 intros H R F P. exact (StqFastTypeQBFwdIssued.issued _ _ _ _ H R F (reduce _ _ _ H F P)).
Qed.
End StqFastTypeQBFwdFree.
