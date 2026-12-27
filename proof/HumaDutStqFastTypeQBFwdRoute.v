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
From Huma Require Import HumaDutStqFastPath HumaDutStqFastTypeQBFwdSend.
From Huma Require Import HumaDutStqFastCsr.
Module StqFastTypeQBFwdRoute.
Import StqFastGate.

Import StqFastTypeQBFwdSend.
Definition port i:nat :=
 match i with
 |16%nat=>0%nat |17%nat=>1%nat |18%nat|19%nat=>2%nat
 |20%nat|21%nat=>3%nat |22%nat|23%nat=>4%nat | _=>5%nat end.
Definition priority st i:Prop :=
 match i with
 |18%nat=>flag st 56890=false |20%nat=>flag st 56756=false
 |22%nat=>flag st 56811=false |24%nat=>StqFastCsr.chosen st=false |25%nat=>flag st 56672=false
 |16%nat|17%nat|19%nat|21%nat|23%nat|26%nat=>True
 | _=>False end.
Definition kept st i :=
 flag st 236994=true -> Z.land (pick st 32 (WbRob.slot (win (port i)) 113)) (word st 165934)=0.
Definition eligible st a := forall i, (4<=i<27)%nat ->
 StqDataMerge.hit st a (feed i)=true -> priority st i /\ kept st i.
Definition grant st c :=
 exists w l r, In (w,(l,r)) WbRob.mapping /\
 StqFastPath.connects st c (ReadZero.id (WbRob.packet w)) (ReadZero.id (ArbExec.result r)) /\
 WbRobPacket.sent st w=true.
Definition link st i :=
 exists l r, In (win (port i),(l,r)) WbRob.mapping /\
 StqFastPath.connects st (feed i) (ReadZero.id (WbRob.packet (win (port i)))) (ReadZero.id (ArbExec.result r)).
Lemma wires d st a i :
 observed d st -> (i<27)%nat -> StqDataMerge.hit st a (feed i)=true ->
 priority st i -> link st i /\ valid st (win (port i)).
Proof.
 intros H N G C.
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
 { split;[|exact (valid16 _ _ _ H G)].
   unfold link. eexists _,_. split;[apply (nth_error_In _ 0);reflexivity|exact (StqFastPath.Alu5 st)]. }
 destruct i as [|i].
 { split;[|exact (valid17 _ _ _ H G)].
   unfold link. eexists _,_. split;[apply (nth_error_In _ 1);reflexivity|exact (StqFastPath.Alu4 st)]. }
 destruct i as [|i].
 { split;[|exact (valid18 _ _ _ H G C)].
   unfold link. eexists _,_. split;[apply (nth_error_In _ 2);reflexivity|exact (StqFastPath.Alu3 st C)]. }
 destruct i as [|i].
 { split;[|exact (valid19 _ _ _ H G)].
   unfold link. eexists _,_. split;[apply (nth_error_In _ 2);reflexivity|exact (StqFastPath.Div1 st)]. }
 destruct i as [|i].
 { split;[|exact (valid20 _ _ _ H G C)].
   unfold link. eexists _,_. split;[apply (nth_error_In _ 3);reflexivity|exact (StqFastPath.Alu2 st C)]. }
 destruct i as [|i].
 { split;[|exact (valid21 _ _ _ H G)].
   unfold link. eexists _,_. split;[apply (nth_error_In _ 3);reflexivity|exact (StqFastPath.Mul2 st)]. }
 destruct i as [|i].
 { split;[|exact (valid22 _ _ _ H G C)].
   unfold link. eexists _,_. split;[apply (nth_error_In _ 4);reflexivity|exact (StqFastPath.Alu1 st C)]. }
 destruct i as [|i].
 { split;[|exact (valid23 _ _ _ H G)].
   unfold link. eexists _,_. split;[apply (nth_error_In _ 4);reflexivity|exact (StqFastPath.Div0 st)]. }
 destruct i as [|i].
 { split;[|exact (proj1 (proj2 (StqFastCsr.hit _ _ _ H C G)))].
   unfold link. eexists _,_. split;[apply (nth_error_In _ 5);reflexivity|exact (StqFastPath.Csr st C)]. }
 destruct i as [|i].
 { split;[|exact (valid25 _ _ _ H G C)].
   unfold link. eexists _,_. split;[apply (nth_error_In _ 5);reflexivity|exact (StqFastPath.Alu0 st C)]. }
 destruct i as [|i].
 { split;[|exact (valid26 _ _ _ H G)].
   unfold link. eexists _,_. split;[apply (nth_error_In _ 5);reflexivity|exact (StqFastPath.Mul0 st)]. }

 lia.
Qed.
Lemma route d st a c :
 observed d st -> flag st PhysicalGuard.running=true -> flag st 89879=false ->
 eligible st a -> In c live_producers -> StqDataMerge.hit st a c=true -> grant st c.
Proof.
 intros H R F E M G.
 apply In_nth with (d:=Producer None (Tap 0 1 None 0 0) None) in M as [i [N T]].
 change (feed i=c) in T. subst c. change (i<27)%nat in N.
 assert (B:(4<=i)%nat).
 { do 4 (destruct i as [|i];[discriminate G|]). lia. }
 destruct (E i ltac:(lia) G) as [C D].
 destruct (wires _ _ _ _ H N G C) as [(l&r&M&Y) V].
 exists (win (port i)),l,r. split;[exact M|]. split;[exact Y|].
 refine (transmit _ _ _ _ _ H M _ V).
 unfold WbRobPacket.allowed. rewrite R,F. unfold kept in D.
 destruct (flag st 236994);[rewrite (D eq_refl),Z.eqb_refl|];reflexivity.
Qed.
End StqFastTypeQBFwdRoute.
