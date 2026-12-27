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

From Huma Require Import HumaDutStqFastTypeQBFwdSend HumaDutStqFastTypeQBFwdM HumaDutStqFastTypeQBFwdSafe.
From Huma Require Import HumaDutStqFastCsr.
Module StqFastTypeQBHeldGrant.
Import StqFastGate StqFastTypeQBFwdRoute StqFastTypeQBFwdAlu StqFastTypeQBFwdReady StatusBits StqFastTypeQBFwdSend.
Lemma clear d st i a :
 observed d st -> flag st 89879=false -> (i<27)%nat -> priority st i ->
 StqDataMerge.hit st a (feed i)=true -> kept st i.
Proof.
 intros H F N P T.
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
 { intro R. exact (StqFastTypeQBFwdM.div1 _ _ H F R (grant19 _ _ _ H T)). }
 destruct i as [|i].
 { pose proof (grant20 _ _ _ H T) as G. pose proof (clear2 _ _ H G) as C.
   intro R. rewrite R in C. cbn [andb] in C. rewrite negb_involutive,Z.eqb_eq in C.
   change (Z.land (field (word st 53218) 113 32) (word st 165934)=0).
   rewrite (mask2 _ _ H G P). exact C. }
 destruct i as [|i].
 { intro R. exact (StqFastTypeQBFwdM.mul2 _ _ H F R (grant21 _ _ _ H T)). }
 destruct i as [|i].
 { pose proof (grant22 _ _ _ H T) as G. pose proof (clear1 _ _ H G) as C.
   intro R. rewrite R in C. cbn [andb] in C. rewrite negb_involutive,Z.eqb_eq in C.
   change (Z.land (field (word st 53210) 113 32) (word st 165934)=0).
   rewrite (mask1 _ _ H G P). exact C. }
 destruct i as [|i].
 { intro R. exact (StqFastTypeQBFwdM.div0 _ _ H F R (grant23 _ _ _ H T)). }
 destruct i as [|i].
 { exact (proj2 (proj2 (StqFastCsr.hit _ _ _ H P T))). }
 destruct i as [|i].
 { pose proof (grant25 _ _ _ H T) as G. pose proof (clear0 _ _ H G) as C.
   intro R. rewrite R in C. cbn [andb] in C. rewrite negb_involutive,Z.eqb_eq in C.
   change (Z.land (field (word st 53201) 113 32) (word st 165934)=0).
   rewrite (mask0 _ _ H G P). exact C. }
 destruct i as [|i].
 { intro R. exact (StqFastTypeQBFwdM.mul0 _ _ H F R (grant26 _ _ _ H T)). }

 lia.
Qed.
Lemma arrive d st i a :
 observed d st -> flag st PhysicalGuard.running=true -> flag st 89879=false ->
 (i<27)%nat -> priority st i -> StqDataMerge.hit st a (feed i)=true ->
 grant st (feed i).
Proof.
 intros H R F N C G. pose proof (clear _ _ _ _ H F N C G) as D.
 destruct (wires _ _ _ _ H N G C) as [(l&r&M&Y) V].
 exists (win (port i)),l,r. split;[exact M|]. split;[exact Y|].
 refine (transmit _ _ _ _ _ H M _ V).
 unfold WbRobPacket.allowed. rewrite R,F. unfold kept in D.
 destruct (flag st 236994);[rewrite (D eq_refl),Z.eqb_refl|];reflexivity.
Qed.
End StqFastTypeQBHeldGrant.
