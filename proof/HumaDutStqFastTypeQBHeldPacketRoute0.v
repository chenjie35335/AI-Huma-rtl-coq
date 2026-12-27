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

Module StqFastTypeQBHeldPacketRoute0.
Import ExMulMask StatusBits ExAluWinner StqFastTypeQBHeldLaunch.

Lemma wired0:circuit 0 ExAluDispatch0.port ExAluDispatch0.path ExAluDispatch0.fresh ExAluDispatch0.old (L 236578 849 606) (L 52757 355 258).
Proof.
 refine (conj ExAluDispatch0.connection (conj _ (conj eq_refl (conj ExAluDispatch0.captured (conj ExAluDispatch0.chosen _))))).
 all: vm_compute; repeat constructor; discriminate.
Qed.
Lemma packet0 d st : observed d st -> flag st 52753=true -> flag st 56672=false ->
  field (word st 53201) 101 7=word st 236578 /\ field (word st 53201) 146 7=word st 236561.
Proof.
  intros H M N.
  destruct (ExAluArb.grant0 _ _ H M N) as (P & B & S).
  pose proof (ExAluArb.winner _ _ H 53194 3 (L 53199 379 184) _ _ _ _ ltac:(auto)
     ExMulWinner.row53197 ExMulWinner.row53198 ltac:(vm_compute;reflexivity) P) as J.
  assert (F:ev d st (ExMulMask.gate 53194 2)=value 1 0).
  { unfold ev,ExMulMask.gate,node. cbn [evalExpr]. unfold rd in P. rewrite P. reflexivity. }
  pose proof (ExMulMask.masked _ _ H 193 _ _ _ _ false ltac:(lia) (expand193 d st) ExMulWinner.row53200 F) as Q.
  pose proof (merge _ _ H 193 (L 53201 380 774) (L 53199 379 184) (L 53200 352 179)
    _ ltac:(lia) ltac:(vm_compute;reflexivity) J Q) as R.
  pose proof (ExMulWinner.read_word _ _ H (L 53201 380 774) 193 _ ltac:(vm_compute;auto) R) as X.
  change (word st 53201=data st candidate0) in X.

  rewrite X. split; [|exact (proj1 (proj2 (projection0 _ _ H)))].
  exact (proj2 (proj2 (proj2 (StqFastTypeQBHeldSlice.project _ _ candidate0 101 7 236578 H
     ltac:(vm_compute; repeat constructor;discriminate) ltac:(vm_compute;auto))))).
Qed.

Lemma wired4:circuit 4 ExAluDispatch4.port ExAluDispatch4.path ExAluDispatch4.fresh ExAluDispatch4.old (L 236897 849 925) (L 52908 312 153).
Proof.
 refine (conj ExAluDispatch4.connection (conj _ (conj eq_refl (conj ExAluDispatch4.captured (conj ExAluDispatch4.chosen _))))).
 all: vm_compute; repeat constructor; discriminate.
Qed.
Lemma packet4 d st : observed d st -> flag st 52898=true ->
  field (word st 53232) 101 7=word st 236897 /\ field (word st 53232) 146 7=word st 236880.
Proof.
  intros H M.
  pose proof (winner _ _ H (L 52898 296 101) (L 53228 296 949) (L 53229 301 234) (L 53230 304 361) (L 53232 378 5) candidate4
    ltac:(vm_compute;repeat constructor) ltac:(vm_compute;auto)
    ltac:(vm_compute;repeat constructor;discriminate) M) as X.
  change (word st 53232=data st candidate4) in X.

  rewrite X. split; [|exact (proj1 (proj2 (projection4 _ _ H)))].
  exact (proj2 (proj2 (proj2 (StqFastTypeQBHeldSlice.project _ _ candidate4 101 7 236897 H
     ltac:(vm_compute; repeat constructor;discriminate) ltac:(vm_compute;auto))))).
Qed.
End StqFastTypeQBHeldPacketRoute0.
