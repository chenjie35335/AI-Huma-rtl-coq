From Huma Require Import HumaDutStqFastTypeQBHeldPacketRoute0 HumaDutStqFastTypeQBHeldPacketRoute1 HumaDutStqFastTypeQBHeldPacketRoute2.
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
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul .
From Huma Require Import HumaDutExAluDispatch4 HumaDutExAluDispatch5 HumaDutStqFastTypeQBHeldFeedback HumaDutStqFastTypeQBHeldFirst HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldSlice HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch HumaDutGprIqLayout HumaDutStqDataReg HumaDutStqFastTypeQBHeldDest HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQBHeldLaunch HumaDutStqFastTypeQBHeldRegister HumaDutExAluArb HumaDutExAluWinner HumaDutExAluPath0 HumaDutExAluPath1 HumaDutExAluPath2 HumaDutExAluPath3 HumaDutExAluPath4 HumaDutExAluPath5.

Module StqFastTypeQBHeldPacketRoute.
Import ExMulMask StatusBits ExAluWinner StqFastTypeQBHeldLaunch.

Lemma wired0:circuit 0 ExAluDispatch0.port ExAluDispatch0.path ExAluDispatch0.fresh ExAluDispatch0.old (L 236578 849 606) (L 52757 355 258).
Proof. exact StqFastTypeQBHeldPacketRoute0.wired0. Qed.
Lemma packet0 d st : observed d st -> flag st 52753=true -> flag st 56672=false ->
  field (word st 53201) 101 7=word st 236578 /\ field (word st 53201) 146 7=word st 236561.
Proof. exact (StqFastTypeQBHeldPacketRoute0.packet0 d st). Qed.

Lemma wired1:circuit 1 ExAluDispatch1.port ExAluDispatch1.path ExAluDispatch1.fresh ExAluDispatch1.old (L 236752 849 780) (L 52814 339 155).
Proof. exact StqFastTypeQBHeldPacketRoute1.wired1. Qed.
Lemma packet1 d st : observed d st -> flag st 52804=true -> flag st 56811=false ->
  field (word st 53210) 101 7=word st 236752 /\ field (word st 53210) 146 7=word st 236735.
Proof. exact (StqFastTypeQBHeldPacketRoute1.packet1 d st). Qed.

Lemma wired2:circuit 2 ExAluDispatch2.port ExAluDispatch2.path ExAluDispatch2.fresh ExAluDispatch2.old (L 236810 849 838) (L 52850 355 263).
Proof. exact StqFastTypeQBHeldPacketRoute2.wired2. Qed.
Lemma packet2 d st : observed d st -> flag st 52840=true -> flag st 56756=false ->
  field (word st 53218) 101 7=word st 236810 /\ field (word st 53218) 146 7=word st 236793.
Proof. exact (StqFastTypeQBHeldPacketRoute2.packet2 d st). Qed.

Lemma wired3:circuit 3 ExAluDispatch3.port ExAluDispatch3.path ExAluDispatch3.fresh ExAluDispatch3.old (L 236868 849 896) (L 52887 339 160).
Proof. exact StqFastTypeQBHeldPacketRoute1.wired3. Qed.
Lemma packet3 d st : observed d st -> flag st 52877=true -> flag st 56890=false ->
  field (word st 53226) 101 7=word st 236868 /\ field (word st 53226) 146 7=word st 236851.
Proof. exact (StqFastTypeQBHeldPacketRoute1.packet3 d st). Qed.

Lemma wired4:circuit 4 ExAluDispatch4.port ExAluDispatch4.path ExAluDispatch4.fresh ExAluDispatch4.old (L 236897 849 925) (L 52908 312 153).
Proof. exact StqFastTypeQBHeldPacketRoute0.wired4. Qed.
Lemma packet4 d st : observed d st -> flag st 52898=true ->
  field (word st 53232) 101 7=word st 236897 /\ field (word st 53232) 146 7=word st 236880.
Proof. exact (StqFastTypeQBHeldPacketRoute0.packet4 d st). Qed.

Lemma wired5:circuit 5 ExAluDispatch5.port ExAluDispatch5.path ExAluDispatch5.fresh ExAluDispatch5.old (L 236288 849 316) (L 52929 312 155).
Proof. exact StqFastTypeQBHeldPacketRoute2.wired5. Qed.
Lemma packet5 d st : observed d st -> flag st 52919=true ->
  field (word st 53237) 101 7=word st 236288 /\ field (word st 53237) 146 7=word st 236271.
Proof. exact (StqFastTypeQBHeldPacketRoute2.packet5 d st). Qed.
End StqFastTypeQBHeldPacketRoute.
