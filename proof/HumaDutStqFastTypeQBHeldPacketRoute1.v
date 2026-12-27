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

Module StqFastTypeQBHeldPacketRoute1.
Import ExMulMask StatusBits ExAluWinner StqFastTypeQBHeldLaunch.

Lemma wired1:circuit 1 ExAluDispatch1.port ExAluDispatch1.path ExAluDispatch1.fresh ExAluDispatch1.old (L 236752 849 780) (L 52814 339 155).
Proof.
 refine (conj ExAluDispatch1.connection (conj _ (conj eq_refl (conj ExAluDispatch1.captured (conj ExAluDispatch1.chosen _))))).
 all: vm_compute; repeat constructor; discriminate.
Qed.
Lemma packet1 d st : observed d st -> flag st 52804=true -> flag st 56811=false ->
  field (word st 53210) 101 7=word st 236752 /\ field (word st 53210) 146 7=word st 236735.
Proof.
  intros H M N.
  destruct (ExAluArb.grant _ _ H (L 52804 296 96) (L 56811 315 301) (L 53204 322 698) (L 53205 325 124) (L 53206 329 394) (L 53207 322 699)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor)
    ltac:(vm_compute;reflexivity) M N) as [P B].
  assert (S:flag st 53439=false) by (rewrite (ArbInteger.exact_select _ _ H);reflexivity).
  pose proof (ExAluArb.winner _ _ H 53206 2 (L 53210 379 185) _ _ _ _ ltac:(auto)
     peer1 main1 ltac:(vm_compute;reflexivity) P) as J.
  pose proof (ExMulWinner.read_word _ _ H (L 53210 379 185) 193 _ ltac:(vm_compute;auto) J) as X.
  change (word st 53210=data st candidate1) in X.

  rewrite X. split; [|exact (proj1 (proj2 (projection1 _ _ H)))].
  exact (proj2 (proj2 (proj2 (StqFastTypeQBHeldSlice.project _ _ candidate1 101 7 236752 H
     ltac:(vm_compute; repeat constructor;discriminate) ltac:(vm_compute;auto))))).
Qed.

Lemma wired3:circuit 3 ExAluDispatch3.port ExAluDispatch3.path ExAluDispatch3.fresh ExAluDispatch3.old (L 236868 849 896) (L 52887 339 160).
Proof.
 refine (conj ExAluDispatch3.connection (conj _ (conj eq_refl (conj ExAluDispatch3.captured (conj ExAluDispatch3.chosen _))))).
 all: vm_compute; repeat constructor; discriminate.
Qed.
Lemma packet3 d st : observed d st -> flag st 52877=true -> flag st 56890=false ->
  field (word st 53226) 101 7=word st 236868 /\ field (word st 53226) 146 7=word st 236851.
Proof.
  intros H M N.
  destruct (ExAluArb.grant _ _ H (L 52877 296 100) (L 56890 315 304) (L 53219 322 702) (L 53220 325 147) (L 53222 329 415) (L 53223 322 703)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor)
    ltac:(vm_compute;reflexivity) M N) as [P B].
  assert (S:flag st 53446=false) by (rewrite (ArbInteger.exact_select _ _ H);reflexivity).
  pose proof (ExAluArb.winner _ _ H 53222 2 (L 53226 379 187) _ _ _ _ ltac:(auto)
     peer3 main3 ltac:(vm_compute;reflexivity) P) as J.
  pose proof (ExMulWinner.read_word _ _ H (L 53226 379 187) 193 _ ltac:(vm_compute;auto) J) as X.
  change (word st 53226=data st candidate3) in X.

  rewrite X. split; [|exact (proj1 (proj2 (projection3 _ _ H)))].
  exact (proj2 (proj2 (proj2 (StqFastTypeQBHeldSlice.project _ _ candidate3 101 7 236868 H
     ltac:(vm_compute; repeat constructor;discriminate) ltac:(vm_compute;auto))))).
Qed.
End StqFastTypeQBHeldPacketRoute1.
