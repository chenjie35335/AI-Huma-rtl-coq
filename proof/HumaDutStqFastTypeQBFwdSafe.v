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
From Huma Require Import HumaDutStqFastPath HumaDutStqFastTypeQBFwdRoute HumaDutStqFastTypeQBFwdAlu HumaDutStqFastTypeQBFwdReady HumaDutStatusBits.
From Huma Require Import HumaDutStqFastCsr.
Module StqFastTypeQBFwdSafe.
Import StqFastGate.

Import StqFastTypeQBFwdRoute StqFastTypeQBFwdAlu StqFastTypeQBFwdReady StatusBits.
Definition slow i :=
 match i with 19%nat|21%nat|23%nat|26%nat=>True | _=>False end.
Definition active st a := forall i, (4<=i<27)%nat ->
 StqDataMerge.hit st a (feed i)=true -> priority st i /\ (slow i -> kept st i).
Lemma trim d st a : observed d st -> active st a -> eligible st a.
Proof.
 intros H A i N T. destruct (A i N T) as [P K]. split;[exact P|].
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
 { pose proof (grant16 _ _ _ H T) as G. pose proof (clear5 _ _ H G) as C.
   intro R. rewrite R in C. cbn [andb] in C. rewrite negb_involutive,Z.eqb_eq in C.
   change (Z.land (field (word st 53237) 113 32) (word st 165934)=0).
   rewrite (mask5 _ _ H G). exact C. }
 destruct i as [|i].
 { pose proof (grant17 _ _ _ H T) as G. pose proof (clear4 _ _ H G) as C.
   intro R. rewrite R in C. cbn [andb] in C. rewrite negb_involutive,Z.eqb_eq in C.
   change (Z.land (field (word st 53232) 113 32) (word st 165934)=0).
   rewrite (mask4 _ _ H G). exact C. }
 destruct i as [|i].
 { pose proof (grant18 _ _ _ H T) as G. pose proof (clear3 _ _ H G) as C.
   intro R. rewrite R in C. cbn [andb] in C. rewrite negb_involutive,Z.eqb_eq in C.
   change (Z.land (field (word st 53226) 113 32) (word st 165934)=0).
   rewrite (mask3 _ _ H G P). exact C. }
 destruct i as [|i].
 { exact (K I). }
 destruct i as [|i].
 { pose proof (grant20 _ _ _ H T) as G. pose proof (clear2 _ _ H G) as C.
   intro R. rewrite R in C. cbn [andb] in C. rewrite negb_involutive,Z.eqb_eq in C.
   change (Z.land (field (word st 53218) 113 32) (word st 165934)=0).
   rewrite (mask2 _ _ H G P). exact C. }
 destruct i as [|i].
 { exact (K I). }
 destruct i as [|i].
 { pose proof (grant22 _ _ _ H T) as G. pose proof (clear1 _ _ H G) as C.
   intro R. rewrite R in C. cbn [andb] in C. rewrite negb_involutive,Z.eqb_eq in C.
   change (Z.land (field (word st 53210) 113 32) (word st 165934)=0).
   rewrite (mask1 _ _ H G P). exact C. }
 destruct i as [|i].
 { exact (K I). }
 destruct i as [|i].
 { exact (proj2 (proj2 (StqFastCsr.hit _ _ _ H P T))). }
 destruct i as [|i].
 { pose proof (grant25 _ _ _ H T) as G. pose proof (clear0 _ _ H G) as C.
   intro R. rewrite R in C. cbn [andb] in C. rewrite negb_involutive,Z.eqb_eq in C.
   change (Z.land (field (word st 53201) 113 32) (word st 165934)=0).
   rewrite (mask0 _ _ H G P). exact C. }
 destruct i as [|i].
 { exact (K I). }
 lia.
Qed.
End StqFastTypeQBFwdSafe.
