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
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul HumaDutStqFastTypeQBHeldWidePins HumaDutStqFastTypeQBHeldPins HumaDutStqFastTypeQBHeldData HumaDutStqFastTypeQBHeldBusy HumaDutStqFastTypeQBHeldEnable HumaDutStqFastTypeQBHeldChain0 HumaDutStqFastTypeQBHeldChain1 HumaDutStqFastTypeQBHeldChain2 HumaDutStqFastTypeQBHeldChain3.
From Huma Require Import HumaDutStqFastGate HumaDutStqFastTypeQBFwdGate HumaDutStqDataMerge HumaDutStqDataLive HumaDutStqDataPath HumaDutStqDataForward HumaDutStqDataSelect HumaDutStqDataStage.
Module StqFastTypeQBHeldWideData.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.
Import StqFastTypeQBHeldData.


Import StqFastTypeQBHeldPins StqFastTypeQBHeldBusy StqFastTypeQBHeldEnable StqFastGate StqFastTypeQBFwdGate.
Section Lane0.
Import ExAluDispatch0.
Lemma retry0 st after a :
 PrfEdge.timing st after -> forall d,observed d after -> Bus.routed d after ->
 flag st 52756=false -> permitted after port ->
 flag st 56672=true -> StqDataMerge.hit st a (feed 25)=true ->
 same st after 25 a.
Proof.
 intros T d J I N U V G. pose proof (retain0 _ _ T N) as K.
 pose proof T as TT. destruct T as (e&H&Q&O&R&B&W).

 rename TT into T.
 destruct (grant25 _ _ _ Q G) as [S Z].
 pose proof (held _ _ _ T connection (blocked0 _ _ Q S V) N) as P.
 pose proof (enabled _ _ _ J connection P U) as A.
 split.
 - destruct K as (K&_&_&_&_&_&_&_&_&E).
   change (word st 236560=1) in Z. change (word after 236561=word st 236561) in K.
   change (word after 236560=word st 236560) in E.
   pose proof (tap_bit _ _ J 52753 296 93 ltac:(vm_compute;auto)) as L.
   change (flag after 52753=true) in A. rewrite A in L.
   pose proof (tap_bit _ _ J 236560 849 588 ltac:(vm_compute;auto)) as M.
   unfold flag in M. rewrite E,Z in M.
   pose proof (ReadRoute.bit_value _ _ _ true (CsrIrq.land _ _ J 34852 296 932
     52753 236560 true true ltac:(vm_compute;reflexivity) L M)) as E0.
   change (flag after 34852 && (word after 236561=?a)=true).
   unfold StqDataMerge.hit in G. apply andb_true_iff in G as [_ G]. rewrite E0,K. exact G.
 - exact (StqFastTypeQBHeldChain0.stable _ _ _ _ Q J O I
    (StqFastTypeQBHeldWidePins.stable0 _ _ T N)).
Qed.
End Lane0.
Section Lane1.
Import ExAluDispatch1.
Lemma retry1 st after a :
 PrfEdge.timing st after -> forall d,observed d after -> Bus.routed d after ->
 flag st 52813=false -> permitted after port ->
 flag st 56811=true -> StqDataMerge.hit st a (feed 22)=true ->
 same st after 22 a.
Proof.
 intros T d J I N U V G. pose proof (retain1 _ _ T N) as K.
 pose proof T as TT. destruct T as (e&H&Q&O&R&B&W).

 rename TT into T.
 destruct (grant22 _ _ _ Q G) as [S Z].
 pose proof (held _ _ _ T connection (blocked1 _ _ Q S V) N) as P.
 pose proof (enabled _ _ _ J connection P U) as A.
 split.
 - destruct K as (K&_&_&_&_&_&_&_&_&E).
   change (word st 236734=1) in Z. change (word after 236735=word st 236735) in K.
   change (word after 236734=word st 236734) in E.
   pose proof (tap_bit _ _ J 52804 296 96 ltac:(vm_compute;auto)) as L.
   change (flag after 52804=true) in A. rewrite A in L.
   pose proof (tap_bit _ _ J 236734 849 762 ltac:(vm_compute;auto)) as M.
   unfold flag in M. rewrite E,Z in M.
   pose proof (ReadRoute.bit_value _ _ _ true (CsrIrq.land _ _ J 34856 296 940
     52804 236734 true true ltac:(vm_compute;reflexivity) L M)) as E0.
   change (flag after 34856 && (word after 236735=?a)=true).
   unfold StqDataMerge.hit in G. apply andb_true_iff in G as [_ G]. rewrite E0,K. exact G.
 - exact (StqFastTypeQBHeldChain1.stable _ _ _ _ Q J O I
    (StqFastTypeQBHeldWidePins.stable1 _ _ T N)).
Qed.
End Lane1.
Section Lane2.
Import ExAluDispatch2.
Lemma retry2 st after a :
 PrfEdge.timing st after -> forall d,observed d after -> Bus.routed d after ->
 flag st 52849=false -> permitted after port ->
 flag st 56756=true -> StqDataMerge.hit st a (feed 20)=true ->
 same st after 20 a.
Proof.
 intros T d J I N U V G. pose proof (retain2 _ _ T N) as K.
 pose proof T as TT. destruct T as (e&H&Q&O&R&B&W).

 rename TT into T.
 destruct (grant20 _ _ _ Q G) as [S Z].
 pose proof (held _ _ _ T connection (blocked2 _ _ Q S V) N) as P.
 pose proof (enabled _ _ _ J connection P U) as A.
 split.
 - destruct K as (K&_&_&_&_&_&_&_&_&E).
   change (word st 236792=1) in Z. change (word after 236793=word st 236793) in K.
   change (word after 236792=word st 236792) in E.
   pose proof (tap_bit _ _ J 52840 296 98 ltac:(vm_compute;auto)) as L.
   change (flag after 52840=true) in A. rewrite A in L.
   pose proof (tap_bit _ _ J 236792 849 820 ltac:(vm_compute;auto)) as M.
   unfold flag in M. rewrite E,Z in M.
   pose proof (ReadRoute.bit_value _ _ _ true (CsrIrq.land _ _ J 34858 296 943
     52840 236792 true true ltac:(vm_compute;reflexivity) L M)) as E0.
   change (flag after 34858 && (word after 236793=?a)=true).
   unfold StqDataMerge.hit in G. apply andb_true_iff in G as [_ G]. rewrite E0,K. exact G.
 - exact (StqFastTypeQBHeldChain2.stable _ _ _ _ Q J O I
    (StqFastTypeQBHeldWidePins.stable2 _ _ T N)).
Qed.
End Lane2.
Section Lane3.
Import ExAluDispatch3.
Lemma retry3 st after a :
 PrfEdge.timing st after -> forall d,observed d after -> Bus.routed d after ->
 flag st 52886=false -> permitted after port ->
 flag st 56890=true -> StqDataMerge.hit st a (feed 18)=true ->
 same st after 18 a.
Proof.
 intros T d J I N U V G. pose proof (retain3 _ _ T N) as K.
 pose proof T as TT. destruct T as (e&H&Q&O&R&B&W).

 rename TT into T.
 destruct (grant18 _ _ _ Q G) as [S Z].
 pose proof (held _ _ _ T connection (blocked3 _ _ Q S V) N) as P.
 pose proof (enabled _ _ _ J connection P U) as A.
 split.
 - destruct K as (K&_&_&_&_&_&_&_&_&E).
   change (word st 236850=1) in Z. change (word after 236851=word st 236851) in K.
   change (word after 236850=word st 236850) in E.
   pose proof (tap_bit _ _ J 52877 296 100 ltac:(vm_compute;auto)) as L.
   change (flag after 52877=true) in A. rewrite A in L.
   pose proof (tap_bit _ _ J 236850 849 878 ltac:(vm_compute;auto)) as M.
   unfold flag in M. rewrite E,Z in M.
   pose proof (ReadRoute.bit_value _ _ _ true (CsrIrq.land _ _ J 34860 296 946
     52877 236850 true true ltac:(vm_compute;reflexivity) L M)) as E0.
   change (flag after 34860 && (word after 236851=?a)=true).
   unfold StqDataMerge.hit in G. apply andb_true_iff in G as [_ G]. rewrite E0,K. exact G.
 - exact (StqFastTypeQBHeldChain3.stable _ _ _ _ Q J O I
    (StqFastTypeQBHeldWidePins.stable3 _ _ T N)).
Qed.
End Lane3.

End StqFastTypeQBHeldWideData.
