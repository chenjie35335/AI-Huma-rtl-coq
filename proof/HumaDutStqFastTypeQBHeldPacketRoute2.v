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

Module StqFastTypeQBHeldPacketRoute2.
Import ExMulMask StatusBits ExAluWinner StqFastTypeQBHeldLaunch.

Lemma wired2:circuit 2 ExAluDispatch2.port ExAluDispatch2.path ExAluDispatch2.fresh ExAluDispatch2.old (L 236810 849 838) (L 52850 355 263).
Proof.
 refine (conj ExAluDispatch2.connection (conj _ (conj eq_refl (conj ExAluDispatch2.captured (conj ExAluDispatch2.chosen _))))).
 all: vm_compute; repeat constructor; discriminate.
Qed.
Lemma packet2 d st : observed d st -> flag st 52840=true -> flag st 56756=false ->
  field (word st 53218) 101 7=word st 236810 /\ field (word st 53218) 146 7=word st 236793.
Proof.
  intros H M N.
  destruct (ExAluArb.grant _ _ H (L 52840 296 98) (L 56756 339 154) (L 53211 343 4) (L 53213 346 53) (L 53214 348 232) (L 53215 343 5)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor)
    ltac:(vm_compute;reflexivity) M N) as [P B].
  assert (S:flag st 53443=false) by (rewrite (ArbInteger.exact_select _ _ H);reflexivity).
  pose proof (ExAluArb.winner _ _ H 53214 2 (L 53218 379 186) _ _ _ _ ltac:(auto)
     ExMulWinner.row53216 ExMulWinner.row53217 ltac:(vm_compute;reflexivity) P) as J.
  pose proof (ExMulWinner.read_word _ _ H (L 53218 379 186) 193 _ ltac:(vm_compute;auto) J) as X.
  change (word st 53218=data st candidate2) in X.

  rewrite X. split; [|exact (proj1 (proj2 (projection2 _ _ H)))].
  exact (proj2 (proj2 (proj2 (StqFastTypeQBHeldSlice.project _ _ candidate2 101 7 236810 H
     ltac:(vm_compute; repeat constructor;discriminate) ltac:(vm_compute;auto))))).
Qed.

Lemma wired5:circuit 5 ExAluDispatch5.port ExAluDispatch5.path ExAluDispatch5.fresh ExAluDispatch5.old (L 236288 849 316) (L 52929 312 155).
Proof.
 refine (conj ExAluDispatch5.connection (conj _ (conj eq_refl (conj ExAluDispatch5.captured (conj ExAluDispatch5.chosen _))))).
 all: vm_compute; repeat constructor; discriminate.
Qed.
Lemma packet5 d st : observed d st -> flag st 52919=true ->
  field (word st 53237) 101 7=word st 236288 /\ field (word st 53237) 146 7=word st 236271.
Proof.
  intros H M.
  pose proof (winner _ _ H (L 52919 296 102) (L 53233 296 953) (L 53234 301 243) (L 53235 304 362) (L 53237 378 16) candidate5
    ltac:(vm_compute;repeat constructor) ltac:(vm_compute;auto)
    ltac:(vm_compute;repeat constructor;discriminate) M) as X.
  change (word st 53237=data st candidate5) in X.

  rewrite X. split; [|exact (proj1 (proj2 (projection5 _ _ H)))].
  exact (proj2 (proj2 (proj2 (StqFastTypeQBHeldSlice.project _ _ candidate5 101 7 236288 H
     ltac:(vm_compute; repeat constructor;discriminate) ltac:(vm_compute;auto))))).
Qed.
End StqFastTypeQBHeldPacketRoute2.
