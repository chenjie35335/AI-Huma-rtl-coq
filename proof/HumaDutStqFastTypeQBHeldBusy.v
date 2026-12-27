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
Module StqFastTypeQBHeldBusy.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.

Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma blocked0 : flag st 52753=true -> flag st 56672=true ->
 flag st 52758=true.
Proof.
 intros G M. pose proof (ExMul.p0 _ _ H M) as P.
 pose proof (tap_bit _ _ H 52753 296 93 ltac:(vm_compute;auto)) as A. rewrite G in A.
 pose proof (ArbKill.invert _ _ H 53293 296 933 52753 true ltac:(vm_compute;reflexivity) A) as E.
 assert (O:PhysicalGuard.read d st 53292 false).
 { apply (Frame.compute _ _ H 53292 1 352 181
   (VExprBinOp VBinLOr (node 53293) (ExMulMask.gate 53194 1)) 0 ltac:(vm_compute;reflexivity)).
   unfold ev,ExMulMask.gate,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in E.
   cbn [id] in P. unfold rd in P. rewrite E,P. reflexivity. }
 pose proof (ArbKill.invert _ _ H 52757 355 258 _ _ ltac:(vm_compute;reflexivity) O) as T.
 exact (ReadRoute.bit_value _ _ _ true (CsrIrq.land _ _ H 52758 356 149 _ _ true true ltac:(vm_compute;reflexivity) A T)).
Qed.
Lemma blocked1 : flag st 52804=true -> flag st 56811=true ->
 flag st 52815=true.
Proof.
 intros G M. pose proof (proj2 (PhysicalPc.get _ _ H 53206 2 329 394 ltac:(vm_compute;auto))) as P.
 pose proof (proj1 (ExDivWin.selected _ _ H _ _ ExDivWin.checked0 M)) as D. change (word st 53206=1) in D. rewrite D in P.
 pose proof (tap_bit _ _ H 52804 296 96 ltac:(vm_compute;auto)) as A. rewrite G in A.
 pose proof (ArbKill.invert _ _ H 53305 296 941 52804 true ltac:(vm_compute;reflexivity) A) as E.
 assert (O:PhysicalGuard.read d st 53304 false).
 { apply (Frame.compute _ _ H 53304 1 333 395
   (VExprBinOp VBinLOr (node 53305) (ExMulMask.gate 53206 1)) 0 ltac:(vm_compute;reflexivity)).
   unfold ev,ExMulMask.gate,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in E.
   cbn [id] in P. unfold rd in P. rewrite E,P. reflexivity. }
 pose proof (ArbKill.invert _ _ H 52814 339 155 _ _ ltac:(vm_compute;reflexivity) O) as T.
 exact (ReadRoute.bit_value _ _ _ true (CsrIrq.land _ _ H 52815 343 6 _ _ true true ltac:(vm_compute;reflexivity) A T)).
Qed.
Lemma blocked2 : flag st 52840=true -> flag st 56756=true ->
 flag st 52851=true.
Proof.
 intros G M. pose proof (ExMul.p2 _ _ H M) as P.
 pose proof (tap_bit _ _ H 52840 296 98 ltac:(vm_compute;auto)) as A. rewrite G in A.
 pose proof (ArbKill.invert _ _ H 53312 296 944 52840 true ltac:(vm_compute;reflexivity) A) as E.
 assert (O:PhysicalGuard.read d st 53311 false).
 { apply (Frame.compute _ _ H 53311 1 352 185
   (VExprBinOp VBinLOr (node 53312) (ExMulMask.gate 53214 1)) 0 ltac:(vm_compute;reflexivity)).
   unfold ev,ExMulMask.gate,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in E.
   cbn [id] in P. unfold rd in P. rewrite E,P. reflexivity. }
 pose proof (ArbKill.invert _ _ H 52850 355 263 _ _ ltac:(vm_compute;reflexivity) O) as T.
 exact (ReadRoute.bit_value _ _ _ true (CsrIrq.land _ _ H 52851 356 154 _ _ true true ltac:(vm_compute;reflexivity) A T)).
Qed.
Lemma blocked3 : flag st 52877=true -> flag st 56890=true ->
 flag st 52888=true.
Proof.
 intros G M. pose proof (proj2 (PhysicalPc.get _ _ H 53222 2 329 415 ltac:(vm_compute;auto))) as P.
 pose proof (proj1 (ExDivWin.selected _ _ H _ _ ExDivWin.checked1 M)) as D. change (word st 53222=1) in D. rewrite D in P.
 pose proof (tap_bit _ _ H 52877 296 100 ltac:(vm_compute;auto)) as A. rewrite G in A.
 pose proof (ArbKill.invert _ _ H 53320 296 947 52877 true ltac:(vm_compute;reflexivity) A) as E.
 assert (O:PhysicalGuard.read d st 53319 false).
 { apply (Frame.compute _ _ H 53319 1 334 1
   (VExprBinOp VBinLOr (node 53320) (ExMulMask.gate 53222 1)) 0 ltac:(vm_compute;reflexivity)).
   unfold ev,ExMulMask.gate,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in E.
   cbn [id] in P. unfold rd in P. rewrite E,P. reflexivity. }
 pose proof (ArbKill.invert _ _ H 52887 339 160 _ _ ltac:(vm_compute;reflexivity) O) as T.
 exact (ReadRoute.bit_value _ _ _ true (CsrIrq.land _ _ H 52888 343 11 _ _ true true ltac:(vm_compute;reflexivity) A T)).
Qed.
End Run.
End StqFastTypeQBHeldBusy.
