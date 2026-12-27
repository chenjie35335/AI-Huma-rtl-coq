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
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul HumaDutStqFastTypeQBHeldPins HumaDutStqFastTypeQBHeldBusy HumaDutStqFastTypeQBHeldEnable HumaDutStqFastGate HumaDutStqFastTypeQBFwdGate HumaDutStqDataMerge HumaDutStqDataLive HumaDutStqDataPath HumaDutStqDataForward HumaDutStqDataSelect HumaDutStqDataStage HumaDutExAluUnit0 HumaDutExAluDecoder0 HumaDutExAluUnit1 HumaDutExAluDecoder1 HumaDutExAluUnit2 HumaDutExAluDecoder2 HumaDutExAluUnit3 HumaDutExAluDecoder3.
Module StqFastTypeQBHeldData.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.

Import StqFastTypeQBHeldPins StqFastTypeQBHeldBusy StqFastTypeQBHeldEnable StqFastGate StqFastTypeQBFwdGate.
Definition mode st x c :=
 word st (x+9)=ExAlu.code c /\ word st (x+10)=ExAlu.funct7 c /\
 word st (x+15)=1 /\ word st (x+13)=0 /\ word st (x+22)=0 /\ flag st (x+20)=false.
Lemma fixed st after x c : registered st after x -> mode st x c ->
 mode after x c /\ word after (x+21)=word st (x+21) /\ word after (x+23)=word st (x+23).
Proof.
 intros (_&P&Q&F&U&O&V&I&B&_). unfold mode,flag. rewrite F,V,O,U,I,B. auto.
Qed.
Definition same st after i a :=
 StqDataMerge.hit after a (feed i)=true /\
 StqDataMerge.read after 32 (StqDataPath.x (feed i))=
 StqDataMerge.read st 32 (StqDataPath.x (feed i)).
Section Lane0.
Import ExAluDispatch0.
Lemma retry0 st after a c :
 PrfEdge.timing st after -> forall d,observed d after -> Bus.routed d after ->
 flag st 52756=false -> permitted after port ->
 flag st 56672=true -> mode st 236560 c -> StqDataMerge.hit st a (feed 25)=true ->
 mode after 236560 c /\ same st after 25 a.
Proof.
 intros T d J I N U V C G. pose proof (retain0 _ _ T N) as K.
 destruct (fixed _ _ _ _ K C) as (D&X&Y).
 pose proof T as TT. destruct T as (e&H&Q&O&R&B&W).

 rename TT into T.
 destruct (grant25 _ _ _ Q G) as [S Z].
 pose proof (held _ _ _ T connection (blocked0 _ _ Q S V) N) as P.
 pose proof (enabled _ _ _ J connection P U) as A.
 split;[exact D|]. split.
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
 - destruct C as (F&Y0&C&Iw&Im&Pc). destruct D as (F'&Y0'&C'&Iw'&Im'&Pc').
   pose proof (output0 _ _ c Q O (ExAluDecoder0.decoded _ _ c Q
      (conj (conj F (conj Y0 (conj C (conj Iw Im)))) Pc))) as M.
   pose proof (output0 _ _ c J I (ExAluDecoder0.decoded _ _ c J
      (conj (conj F' (conj Y0' (conj C' (conj Iw' Im')))) Pc'))) as M'.
   change (word after 236581=word st 236581) in X. change (word after 236583=word st 236583) in Y.
   change (word after 54070=word st 54070). rewrite M,M',X,Y. reflexivity.
Qed.
End Lane0.
Section Lane1.
Import ExAluDispatch1.
Lemma retry1 st after a c :
 PrfEdge.timing st after -> forall d,observed d after -> Bus.routed d after ->
 flag st 52813=false -> permitted after port ->
 flag st 56811=true -> mode st 236734 c -> StqDataMerge.hit st a (feed 22)=true ->
 mode after 236734 c /\ same st after 22 a.
Proof.
 intros T d J I N U V C G. pose proof (retain1 _ _ T N) as K.
 destruct (fixed _ _ _ _ K C) as (D&X&Y).
 pose proof T as TT. destruct T as (e&H&Q&O&R&B&W).

 rename TT into T.
 destruct (grant22 _ _ _ Q G) as [S Z].
 pose proof (held _ _ _ T connection (blocked1 _ _ Q S V) N) as P.
 pose proof (enabled _ _ _ J connection P U) as A.
 split;[exact D|]. split.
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
 - destruct C as (F&Y0&C&Iw&Im&Pc). destruct D as (F'&Y0'&C'&Iw'&Im'&Pc').
   pose proof (output1 _ _ c Q O (ExAluDecoder1.decoded _ _ c Q
      (conj (conj F (conj Y0 (conj C (conj Iw Im)))) Pc))) as M.
   pose proof (output1 _ _ c J I (ExAluDecoder1.decoded _ _ c J
      (conj (conj F' (conj Y0' (conj C' (conj Iw' Im')))) Pc'))) as M'.
   change (word after 236755=word st 236755) in X. change (word after 236757=word st 236757) in Y.
   change (word after 54558=word st 54558). rewrite M,M',X,Y. reflexivity.
Qed.
End Lane1.
Section Lane2.
Import ExAluDispatch2.
Lemma retry2 st after a c :
 PrfEdge.timing st after -> forall d,observed d after -> Bus.routed d after ->
 flag st 52849=false -> permitted after port ->
 flag st 56756=true -> mode st 236792 c -> StqDataMerge.hit st a (feed 20)=true ->
 mode after 236792 c /\ same st after 20 a.
Proof.
 intros T d J I N U V C G. pose proof (retain2 _ _ T N) as K.
 destruct (fixed _ _ _ _ K C) as (D&X&Y).
 pose proof T as TT. destruct T as (e&H&Q&O&R&B&W).

 rename TT into T.
 destruct (grant20 _ _ _ Q G) as [S Z].
 pose proof (held _ _ _ T connection (blocked2 _ _ Q S V) N) as P.
 pose proof (enabled _ _ _ J connection P U) as A.
 split;[exact D|]. split.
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
 - destruct C as (F&Y0&C&Iw&Im&Pc). destruct D as (F'&Y0'&C'&Iw'&Im'&Pc').
   pose proof (output2 _ _ c Q O (ExAluDecoder2.decoded _ _ c Q
      (conj (conj F (conj Y0 (conj C (conj Iw Im)))) Pc))) as M.
   pose proof (output2 _ _ c J I (ExAluDecoder2.decoded _ _ c J
      (conj (conj F' (conj Y0' (conj C' (conj Iw' Im')))) Pc'))) as M'.
   change (word after 236813=word st 236813) in X. change (word after 236815=word st 236815) in Y.
   change (word after 55059=word st 55059). rewrite M,M',X,Y. reflexivity.
Qed.
End Lane2.
Section Lane3.
Import ExAluDispatch3.
Lemma retry3 st after a c :
 PrfEdge.timing st after -> forall d,observed d after -> Bus.routed d after ->
 flag st 52886=false -> permitted after port ->
 flag st 56890=true -> mode st 236850 c -> StqDataMerge.hit st a (feed 18)=true ->
 mode after 236850 c /\ same st after 18 a.
Proof.
 intros T d J I N U V C G. pose proof (retain3 _ _ T N) as K.
 destruct (fixed _ _ _ _ K C) as (D&X&Y).
 pose proof T as TT. destruct T as (e&H&Q&O&R&B&W).

 rename TT into T.
 destruct (grant18 _ _ _ Q G) as [S Z].
 pose proof (held _ _ _ T connection (blocked3 _ _ Q S V) N) as P.
 pose proof (enabled _ _ _ J connection P U) as A.
 split;[exact D|]. split.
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
 - destruct C as (F&Y0&C&Iw&Im&Pc). destruct D as (F'&Y0'&C'&Iw'&Im'&Pc').
   pose proof (output3 _ _ c Q O (ExAluDecoder3.decoded _ _ c Q
      (conj (conj F (conj Y0 (conj C (conj Iw Im)))) Pc))) as M.
   pose proof (output3 _ _ c J I (ExAluDecoder3.decoded _ _ c J
      (conj (conj F' (conj Y0' (conj C' (conj Iw' Im')))) Pc'))) as M'.
   change (word after 236871=word st 236871) in X. change (word after 236873=word st 236873) in Y.
   change (word after 55547=word st 55547). rewrite M,M',X,Y. reflexivity.
Qed.
End Lane3.
End StqFastTypeQBHeldData.
